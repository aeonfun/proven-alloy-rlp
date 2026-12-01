module

public import CaseStudies.AlloyRlp.Proofs.DecodeAppendAllocatorGrow
public import CaseStudies.AlloyRlp.Proofs.DecodeAppendChildError
public import CaseStudies.AlloyRlp.Proofs.DecodeAppendOwnedChild

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

@[simp, arm64_norm, wp_norm] theorem appendGrowOne_address [RlpTierCHeapPlaced] (i : Nat) :
    (alloyRlpTierCHeapMultiLib.blockPlacement tchMpl i).ρ
      "<alloc::raw_vec::RawVec<u64>>::grow_one" = tchPl7.base := by
  have hl : lookupBlockSym "<alloc::raw_vec::RawVec<u64>>::grow_one"
      alloyRlpTierCHeapMultiLib.blocks = some (7, 0) := by decide
  simp [MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, hl, tchPl7]

@[simp, arm64_norm, wp_norm] theorem appendGrowOne_call [RlpTierCHeapPlaced] :
    tchPl0.base + 512#64 +
      (tchPl0.ρ "<alloc::raw_vec::RawVec<u64>>::grow_one" -
        tchPl0.base - 512#64) = tchPl7.base := by
  have ha := appendGrowOne_address 0
  change tchPl0.ρ _ = _ at ha
  rw [ha]
  bv_arith

/-- The real core call setup saves the output pointer before the BL. -/
theorem appendCore_grow_call_pure [RlpTierCHeapPlaced] (s0 : State) (vec : BitVec 64)
    (hpc : s0.pc = tchPl0.base + 504#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx2 : s0.readReg64 .x2 = vec) :
    SepWP (tchPurePC0.rebase tchPl0.base (fun _ => none)) tchPl7.base s0 emp
      (sepPost (fun sf => sf.sp = s0.sp ∧ sf.readReg64 .x0 = vec ∧
        sf.readReg64 .lr = tchPl0.base + 516#64 ∧
        sf.readReg64 .x19 = s0.readReg64 .x19 ∧ sf.readReg64 .x20 = s0.readReg64 .x20 ∧
        sf.readReg64 .x21 = s0.readReg64 .x21 ∧ sf.readReg64 .x22 = s0.readReg64 .x22 ∧
        sf.readReg64 .x23 = s0.readReg64 .x0 ∧
        sf.readReg64 .x24 = s0.readReg64 .x24 ∧ sf.readReg64 .x25 = s0.readReg64 .x25 ∧
        sf.readReg64 .x26 = s0.readReg64 .x26 ∧ sf.readReg64 .x27 = s0.readReg64 .x27 ∧
        sf.readReg64 .x28 = s0.readReg64 .x28 ∧
        calleeSavedVRegs sf = calleeSavedVRegs s0 ∧ MallocngProcPreserved s0 sf) emp) := by
  simp only [Reg.x2] at hx2
  unfold MallocngProcPreserved
  wp_steps 3
  wp_done

/-- The actual post-call continuation restores the vector and output arguments.
The pending value and length are preserved by the ordinary calling convention. -/
theorem appendCore_grow_resume_pure [RlpTierCHeapPlaced] (s0 : State) (out vec : BitVec 64)
    (hpc : s0.pc = tchPl0.base + 516#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx21 : s0.readReg64 .x21 = vec)
    (hx23 : s0.readReg64 .x23 = out) :
    SepWP (tchPurePC0.rebase tchPl0.base (fun _ => none)) (tchPl0.base + 524#64) s0 emp
      (sepPost (fun sf => sf.sp = s0.sp ∧ sf.readReg64 .x0 = out ∧ sf.readReg64 .x2 = vec ∧
        CalleeSavedPreserved s0 sf ∧ MallocngProcPreserved s0 sf) emp) := by
  simp only [Reg.x21, Reg.x23] at hx21 hx23
  unfold CalleeSavedPreserved MallocngProcPreserved
  wp_steps 2
  wp_done

/-- Complete calling-convention preservation also preserves every core register
needed by the pending-value push and the outer epilogues. -/
theorem appendCore_grow_stable [RlpTierCHeapPlaced] {s0 sc sr sf : State} (out vec : BitVec 64)
    (h0 : out = s0.readReg64 .x0) (h21 : s0.readReg64 .x21 = vec)
    (hp : sc.sp = s0.sp ∧ sc.readReg64 .x0 = vec ∧
      sc.readReg64 .lr = tchPl0.base + 516#64 ∧
      sc.readReg64 .x19 = s0.readReg64 .x19 ∧ sc.readReg64 .x20 = s0.readReg64 .x20 ∧
      sc.readReg64 .x21 = s0.readReg64 .x21 ∧ sc.readReg64 .x22 = s0.readReg64 .x22 ∧
      sc.readReg64 .x23 = s0.readReg64 .x0 ∧
      sc.readReg64 .x24 = s0.readReg64 .x24 ∧ sc.readReg64 .x25 = s0.readReg64 .x25 ∧
      sc.readReg64 .x26 = s0.readReg64 .x26 ∧ sc.readReg64 .x27 = s0.readReg64 .x27 ∧
      sc.readReg64 .x28 = s0.readReg64 .x28 ∧
      calleeSavedVRegs sc = calleeSavedVRegs s0 ∧ MallocngProcPreserved s0 sc)
    (hs : sr.sp = sc.sp) (hcs : CalleeSavedPreserved sc sr)
    (hproc : MallocngProcPreserved sc sr)
    (ht : sf.sp = sr.sp ∧ sf.readReg64 .x0 = out ∧ sf.readReg64 .x2 = vec ∧
      CalleeSavedPreserved sr sf ∧ MallocngProcPreserved sr sf) :
    appendChildReturnStable s0 sf ∧ sf.readReg64 .x2 = vec ∧
      sf.readReg64 .x19 = s0.readReg64 .x19 ∧ sf.readReg64 .x20 = s0.readReg64 .x20 ∧
      sf.readReg64 .x21 = vec ∧ sf.readReg64 .x22 = s0.readReg64 .x22 := by
  unfold appendChildReturnStable CalleeSavedPreserved MallocngProcPreserved at *
  simp_all

theorem appendCore0_noHooks [RlpTierCHeapPlaced] :
    ∀ pc, (tchPC0.rebase tchPl0.base (fun _ => none)).externAt? pc = none :=
  fun _ => PlacedLib.externAt?_program_rebase_none _ _ _ _

open Lean Meta Elab Command in
run_cmd do
  let ns := `CaseStudies.AlloyRlp.Proofs
  for name in ["appendCore_grow_call", "appendCore_grow_resume"] do
    let source := ns ++ Name.mkSimple (name ++ "_pure")
    let target := ns ++ Name.mkSimple (name ++ "_preserved")
    liftTermElabM do
      let ci ← getConstInfo source
      forallTelescope ci.type fun xs _ => do
        let hno := mkApp (mkConst ``appendCore0_noHooks) xs[0]!
        let hsvc ← mkEqRefl (mkConst ``Syscall.standard)
        let hpure := mkAppN (mkConst source) xs
        let prf ← mkAppM ``append_segment_preserved #[hno, hsvc, hpure]
        let value ← mkLambdaFVars xs prf
        let type ← inferType value
        addDecl (.thmDecl { name := target, levelParams := ci.levelParams, type, value })

/-- After growth the pending integer store reissues complete typed ownership. -/
theorem appendCore_owned_grown_push_pure [RlpTierCHeapPlaced] (h : HeapContext) (s0 : State)
    (payload : List UInt8) (vec data cursor : BitVec 64) (capacity length remaining value : Nat)
    (hroom : length < capacity) (hb : remaining < 2^64)
    (hpc : s0.pc = tchPl0.base + 524#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx2 : s0.readReg64 .x2 = vec)
    (hx21 : s0.readReg64 .x21 = vec) (hx22 : s0.readReg64 .x22 = BitVec.ofNat 64 length)
    (hx20 : s0.readReg64 .x20 = BitVec.ofNat 64 value) :
    SepWP (tchPurePC0.rebase tchPl0.base (fun _ => none))
      (tchPl0.base + (if remaining = 0 then 708#64 else 340#64)) s0
      (tierCOwnedVec h data 8 8 length capacity payload ∗ appendRawVec vec data capacity length ∗
        ((s0.sp + 8#64) ↦₆₄ cursor) ∗ ((s0.sp + 16#64) ↦₆₄ BitVec.ofNat 64 remaining))
      (sepPost (fun sf => sf.readReg64 .x8 = BitVec.ofNat 64 remaining ∧ appendItemStable s0 sf)
        (tierCOwnedVec h data 8 8 (length + 1) capacity (payload ++ wordLE value) ∗
          appendRawVec vec data capacity (length + 1) ∗
          ((s0.sp + 8#64) ↦₆₄ cursor) ∗ ((s0.sp + 16#64) ↦₆₄ BitVec.ofNat 64 remaining))) := by
  wp_conv_pre => unfold tierCOwnedVec
  wp_conv_pre => rw [sepConj_assoc]
  apply SepWP.pure_elim
  intro hshape
  wp_conv_pre => rw [append_storage_split_slot h data capacity length payload hshape.1 hroom (by omega)]
  refine SepWP.done_sepPost
    (appendCore_push_pure true s0 vec data cursor capacity length remaining value hpc hrun hsp hb
      hx2 (by intro; exact hx21) hx22 hx20)
    (F := h.iface.Block h.γ data (8 * capacity) ∗
      pointsToBytes data (payload.map UInt8.toBitVec) ∗
      memRegion (data + BitVec.ofNat 64 (8 * (length + 1))) (8 * (capacity - (length + 1))))
    (by sep_frame) ?_ ?_
  · intro sf _ _ hf; exact hf
  · let G := appendRawVec vec data capacity (length + 1) ∗
      ((s0.sp + 8#64) ↦₆₄ cursor) ∗ ((s0.sp + 16#64) ↦₆₄ BitVec.ofNat 64 remaining)
    refine Entails.trans (Q :=
      (h.iface.Block h.γ data (8 * capacity) ∗ pointsToBytes data (payload.map UInt8.toBitVec) ∗
        ((data + BitVec.ofNat 64 (8 * length)) ↦₆₄ BitVec.ofNat 64 value) ∗
        memRegion (data + BitVec.ofNat 64 (8 * (length + 1))) (8 * (capacity - (length + 1)))) ∗ G)
      ?_ ?_
    · dsimp only [G]; sep_entail
    · exact sepConj_mono_left (append_owned_after_store h data capacity length value payload hshape hroom)

open Lean Meta Elab Command in
run_cmd do
  let ns := `CaseStudies.AlloyRlp.Proofs
  for name in ["appendCore_owned_grown_push"] do
    let source := ns ++ Name.mkSimple (name ++ "_pure")
    let target := ns ++ Name.mkSimple (name ++ "_preserved")
    liftTermElabM do
      let ci ← getConstInfo source
      forallTelescope ci.type fun xs _ => do
        let hno := mkApp (mkConst ``appendCore0_noHooks) xs[0]!
        let hsvc ← mkEqRefl (mkConst ``Syscall.standard)
        let hpure := mkAppN (mkConst source) xs
        let prf ← mkAppM ``append_segment_preserved #[hno, hsvc, hpure]
        let value ← mkLambdaFVars xs prf
        let type ← inferType value
        addDecl (.thmDecl { name := target, levelParams := ci.levelParams, type, value })

end CaseStudies.AlloyRlp.Proofs
