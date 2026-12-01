module

public import CaseStudies.AlloyRlp.Proofs.HeapStringPlaced
public import CaseStudies.AlloyRlp.Proofs.HeapModel
public import ProofLib.MallocngBridge

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

structure HeapStrCallMemory where
  buf : BitVec 64
  cursor : BitVec 64
  out : BitVec 64
  sp : BitVec 64

/-- Internal Rust Result ABI on the error path. Only its discriminant is
initialized; the wrapper never reads the other two words in this case. -/
def heapDecodeStrErrorSpec (bytes : List UInt8) (discr : Nat) :
    Spec HeapStrCallMemory where
  pre := fun m s =>
    ⌜s.readReg64 .x0 = m.out ∧ s.readReg64 .x1 = m.cursor ∧ s.sp = m.sp ∧
      bytes.length < 2^64 ∧ 4096 ≤ m.sp.toNat⌝ ∗
    inputBytes m.buf bytes ∗ (m.cursor ↦₆₄ m.buf) ∗
    ((m.cursor + 8#64) ↦₆₄ BitVec.ofNat 64 bytes.length) ∗
    memRegion m.out 24 ∗ memRegion (m.sp - 4096#64) 4096
  post := fun m s0 sf =>
    ⌜MallocngProcPreserved s0 sf⌝ ∗ inputBytes m.buf bytes ∗ memRegion m.cursor 16 ∗
    (m.out ↦₆₄ BitVec.ofNat 64 discr) ∗ memRegion (m.out + 8#64) 16 ∗
    memRegion (m.sp - 4096#64) 4096

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Actual method entry through its empty-input error and RET. No allocator
or decoder premise is used. -/
theorem heapDecodeStr_empty [RlpHeapPlaced] :
    let prog := heapPC6.rebase heapPl6.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "<alloy_rlp::header::Header>::decode_str")
      (heapDecodeStrErrorSpec [] 2) := by
  dsimp only
  wp_entry
  simp only [inputBytes, List.map_nil, pointsToBytesRO_nil, emp_sepConj]
  wp_conv_pre =>
    rw [memRegion_split_sub a.sp 4096 4032 64,
      memRegion_split_sub a.sp 64 32 32,
      memRegion_split_sub a.sp 32 8 24,
      memRegion_split_sub a.sp 24 8 16,
      memRegion_split_sub a.sp 16 8 8,
      memRegion_split a.out 8 16 (by decide), memRegion_eight]
  simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  repeat' (apply SepWP.exists_elim; intro)
  wp_steps
  repeat' (wp_step; wp_steps)
  rw [memRegion_split a.cursor 8 8 (by decide), memRegion_eight]
  simp only [sepExists_sepConj_right]
  rw [memRegion_split_sub a.sp 4096 4032 64,
    memRegion_split_sub a.sp 64 32 32,
    memRegion_split_sub a.sp 32 8 24,
    memRegion_split_sub a.sp 24 8 16,
    memRegion_split_sub a.sp 16 8 8]
  unfold MallocngProcPreserved
  wp_done

/-- The real one-byte explicit-string truncation path returns InputTooShort. -/
theorem heapDecodeStr_81_empty [RlpHeapPlaced] :
    let prog := heapPC6.rebase heapPl6.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "<alloy_rlp::header::Header>::decode_str")
      (heapDecodeStrErrorSpec [129] 2) := by
  dsimp only
  wp_entry
  simp only [inputBytes, List.map_cons, pointsToBytesRO_cons, List.map_nil,
    pointsToBytesRO_nil, sepConj_emp]
  wp_conv_pre =>
    rw [memRegion_split_sub a.sp 4096 4032 64,
      memRegion_split_sub a.sp 64 32 32,
      memRegion_split_sub a.sp 32 8 24,
      memRegion_split_sub a.sp 24 8 16,
      memRegion_split_sub a.sp 16 8 8,
      memRegion_split a.out 8 16 (by decide), memRegion_eight]
  simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  repeat' (apply SepWP.exists_elim; intro)
  wp_steps
  repeat' (wp_step; wp_steps)
  rw [memRegion_split a.cursor 8 8 (by decide), memRegion_eight]
  simp only [sepExists_sepConj_right]
  rw [memRegion_split_sub a.sp 4096 4032 64,
    memRegion_split_sub a.sp 64 32 32,
    memRegion_split_sub a.sp 32 8 24,
    memRegion_split_sub a.sp 24 8 16,
    memRegion_split_sub a.sp 16 8 8]
  unfold MallocngProcPreserved
  wp_done

/- Recheck the instruction proof with the no-syscall supervisor. The caller
can then lift the whole nonallocating path and recover process preservation. -/
open Lean Meta Elab Command in
run_cmd do
  let ns := `CaseStudies.AlloyRlp.Proofs
  let translate := fun (e : Expr) => e.replace fun
    | .const n us =>
      if n == ``heapPC6 then some (.const ``heapPurePC6 us)
      else if n == ``Syscall.standard then some (.const ``noSyscalls us)
      else if n.getPrefix == ns && n.getString!.startsWith "heapPC6_rebase_fetch_" then
        some (.const (ns ++ Name.mkSimple (n.getString!.replace "heapPC6_" "heapPurePC6_")) us)
      else none
    | _ => none
  for (source, target) in [(`heapDecodeStr_empty, `heapDecodeStr_pure_empty),
      (`heapDecodeStr_81_empty, `heapDecodeStr_pure_81_empty)] do
    let .thmInfo ci ← getConstInfo (ns ++ source) | throwError "expected checked proof"
    liftTermElabM do
      addDecl (.thmDecl {
        name := ns ++ target
        levelParams := ci.levelParams
        type := translate ci.type
        value := translate ci.value })

/- The same empty-input instruction proof is valid for any supervisor;
it executes no SVC. This permits a cross-block call in any caller program. -/
open Lean Meta Elab Command in
run_cmd do
  let ns := `CaseStudies.AlloyRlp.Proofs
  for (source, target) in [(`heapDecodeStr_empty, `heapDecodeStr_svc_empty),
      (`heapDecodeStr_81_empty, `heapDecodeStr_svc_81_empty)] do
    let .thmInfo ci ← getConstInfo (ns ++ source) | throwError "expected checked proof"
    liftTermElabM do
      withLocalDeclD `svc (← mkArrow (mkConst ``Arm64.State) (mkConst ``Arm64.State)) fun svc => do
        let translate := fun (e : Expr) => e.replace fun
          | .const n us =>
            if n == ``heapPC6 then some (mkApp (.const ``heapSvcPC6 us) svc)
            else if n == ``Syscall.standard then some svc
            else if n.getPrefix == ns && n.getString!.startsWith "heapPC6_rebase_fetch_" then
              some (mkApp (.const (ns ++ Name.mkSimple
                (n.getString!.replace "heapPC6_" "heapSvcPC6_")) us) svc)
            else none
          | _ => none
        let type ← mkForallFVars #[svc] (translate ci.type)
        let value ← mkLambdaFVars #[svc] (translate ci.value)
        addDecl (.thmDecl {
          name := ns ++ target
          levelParams := ci.levelParams
          type := type
          value := value })

/-- Transport a proved method error path into any unhooked caller. The
method proof is discharged by the concrete parser lemmas, never postulated. -/
theorem heapDecodeStr_error_cross [RlpHeapPlaced] (P : Program)
    (hno : ∀ pc, P.externAt? pc = none) (bytes : List UInt8) (discr : Nat)
    (hbody : subroutine_ok ((heapSvcPC6 P.svc).rebase heapPl6.base (fun _ => none))
      heapPl6.base (heapDecodeStrErrorSpec bytes discr)) :
    subroutine_ok P heapPl6.base
      (alloyRlpHeapMultiLib.withCodeLoaded heapMpl (heapDecodeStrErrorSpec bytes discr)) := by
  apply subroutine_ok_of_steps_outcome
  intro x R s0 hpc hrun hpre hsp _
  have hm : s0.mem ⊨ ⌜alloyRlpHeapMultiLib.CodeLoaded heapMpl s0.mem⌝ ∗
      ((heapDecodeStrErrorSpec bytes discr).pre x s0 ∗ R) := by
    simpa only [MultiPlacedLib.withCodeLoaded,
      sepConj_comm ((heapDecodeStrErrorSpec bytes discr).pre x s0) ⌜alloyRlpHeapMultiLib.CodeLoaded heapMpl s0.mem⌝,
      sepConj_assoc] using hpre
  rw [satisfies_pure_sepConj] at hm
  have hcl : ((heapSvcPC6 P.svc).rebase heapPl6.base (fun _ => none)).CodeLoaded s0.mem :=
    (hm.1 6 (by decide)).of_base_code rfl rfl
  obtain ⟨sf, hs, hout⟩ := subroutine_ok_elim_steps_outcome hbody x R s0 hpc hrun hm.2 hsp hcl
  exact ⟨sf, Steps.of_sameHooks (P := P) (Q := (heapSvcPC6 P.svc).rebase heapPl6.base (fun _ => none))
    (by intro pc; rw [hno]; exact PlacedLib.externAt?_program_rebase_none _ _ _ _) rfl hs, hout⟩

/-- Cross-block execution of the proved empty-input method. -/
theorem heapDecodeStr_empty_cross [RlpHeapPlaced] (P : Program)
    (hno : ∀ pc, P.externAt? pc = none) :
    subroutine_ok P heapPl6.base
      (alloyRlpHeapMultiLib.withCodeLoaded heapMpl (heapDecodeStrErrorSpec [] 2)) := by
  apply heapDecodeStr_error_cross P hno [] 2
  have ht := heapDecodeStr_svc_empty P.svc
  have hf : (heapSvcPC6 P.svc).fnOff "<alloy_rlp::header::Header>::decode_str" = 0 := heapPC6_fnOff_0x0
  simpa only [Program.fnAddr_rebase, hf, BitVec.add_zero] using ht

end CaseStudies.AlloyRlp.Proofs
