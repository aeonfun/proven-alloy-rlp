module

public import CaseStudies.AlloyRlp.Proofs.HeapStringValidate

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Canonical one-byte long lengths, validated over the actual block-64 call. -/
theorem heapDecodeStr_long_one [RlpHeapPlaced]
    (second : UInt8) (tail : List UInt8) (hs : 56 ≤ second.toNat)
    (hfit : second.toNat ≤ tail.length) :
    let prog := heapPC6.rebase heapPl6.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "<alloy_rlp::header::Header>::decode_str")
      (alloyRlpHeapMultiLib.withCodeLoaded heapMpl (heapDecodeStrParsedSpec heapMpl (184 :: second :: tail : List UInt8) 2 second.toNat)) := by
  dsimp only
  wp_entry
  have hlen : (184 :: second :: tail : List UInt8).length < 2^64 := by assumption
  have hne : BitVec.ofNat 64 (184 :: second :: tail : List UInt8).length ≠ 0#64 := by
    have hpos : 0 < (184 :: second :: tail : List UInt8).length := by simp
    bv_arith
  have hwidth : BitVec.zeroExtend 64
      (BitVec.zeroExtend 32 (UInt8.toBitVec 184) - 4294967223#32) &&& 255#64 = 1#64 := by decide
  have hfield : (BitVec.ofNat 64 (184 :: second :: tail : List UInt8).length - 1#64).ult 1#64 = false := by
    have hlen' : (184 :: second :: tail : List UInt8).length = tail.length + 2 := rfl
    bv_arith
  have hu : second.toNat < 256 := second.toBitVec.isLt
  have hv : second.toBitVec.toNat = second.toNat := rfl
  have hsecondnz : BitVec.zeroExtend 64 second.toBitVec ≠ 0#64 := by bv_arith
  have hsmall : (56#64).ule (BitVec.zeroExtend 64 second.toBitVec) = true := by bv_arith
  have hbody : (BitVec.ofNat 64 (184 :: second :: tail : List UInt8).length - 2#64).ult
      (BitVec.zeroExtend 64 second.toBitVec) = false := by
    have hlen' : (184 :: second :: tail : List UInt8).length = tail.length + 2 := rfl
    bv_arith
  wp_conv_pre =>
    rw [memRegion_split_sub a.sp 4096 4032 64,
      memRegion_split_sub a.sp 64 32 32,
      memRegion_split_sub a.sp 32 8 24,
      memRegion_split_sub a.sp 24 8 16,
      memRegion_split_sub a.sp 16 8 8,
      memRegion_split a.out 8 16 (by decide),
      memRegion_split (a.out + 8#64) 8 8 (by decide), memRegion_eight,
      heapDecodeStr_sret]
  simp only [memRegion_eight, sepExists_sepConj_left, sepExists_sepConj_right]
  repeat' (apply SepWP.exists_elim; intro)
  have hcl : alloyRlpHeapMultiLib.CodeLoaded heapMpl s0.mem := by assumption
  apply MultiPlacedLib.seq_codeLoaded (mid := HeapUtf8.fuPl1.base) hcl
  simp only [inputBytes, List.map_cons, pointsToBytesRO_cons]
  wp_steps
  apply SepWP.done
  · simp only [arm64_norm]; bv_lin
  · wp_norm_lhs
  intro hcl_m
  have hutf8 := HeapUtf8.coreFromUtf8RO_process_ok RlpHeapPlaced.placeable
    (P := heapPC6.rebase heapPl6.base (fun _ => none))
    (by intro k hk; exact PlacedLib.externAt?_program_rebase_none _ _ _ _)
  let payload := tail.take second.toNat
  have hpaylen : (payload.map UInt8.toBitVec).length = second.toNat := by
    simp only [payload, List.length_map, List.length_take]; omega
  have hpaybound : (payload.map UInt8.toBitVec).length < 2^64 := by omega
  have hslice := pointsToBytesRO_split3 (a.buf + 2#64) (tail.map UInt8.toBitVec) 0
    second.toNat (by simp only [List.length_map]; omega)
  wp_conv_pre =>
    rw [show a.buf + 1#64 + 1#64 = a.buf + 2#64 by bv_lin, hslice]
    simp only [List.take_zero, pointsToBytesRO_nil, emp_sepConj, List.drop_zero,
      BitVec.add_zero, ← List.map_take, ← List.map_drop]
  wp_call hutf8 (a.buf + 2#64, a.sp - 56#64, payload.map UInt8.toBitVec, _, _)
  cases hutf : VerifiedLibraries.RustStd.runUtf8Validation (payload.map UInt8.toBitVec) with
  | ok value =>
    cases value
    have hv : Utf8Valid payload := (utf8_model payload 0).mp hutf
    wp_conv_pre => simp only [hutf, VerifiedLibraries.RustStd.fromUtf8SretPost]
    wp_steps
    repeat' (wp_step; wp_steps)
    simp only [List.drop_succ_cons, List.drop_zero, show Utf8Valid (tail.take second.toNat) from hv, ite_true]
    rw [memRegion_split_sub a.sp 4096 4032 64,
      memRegion_split_sub a.sp 64 8 56,
      memRegion_split_sub a.sp 56 8 48,
      memRegion_split_sub a.sp 48 8 40,
      memRegion_split_sub a.sp 40 8 32,
      memRegion_split_sub a.sp 32 8 24,
      memRegion_split_sub a.sp 24 8 16,
      memRegion_split_sub a.sp 16 8 8]
    unfold MallocngProcPreserved at *
    have hslice' := congrArg (fun P => (a.buf ↦₈ᵣ UInt8.toBitVec (184 : UInt8)) ∗ ((a.buf + 1#64) ↦₈ᵣ second.toBitVec) ∗ P) hslice
    simp only [List.take_zero, pointsToBytesRO_nil, emp_sepConj, List.drop_zero,
      BitVec.add_zero, ← List.map_take, ← List.map_drop] at hslice'
    rw [show a.buf + 1#64 + 1#64 = a.buf + 2#64 by bv_lin, hslice']
    wp_done
  | error error =>
    have hv : ¬Utf8Valid payload := by
      intro hv
      have hh := (utf8_model payload 0).mpr hv
      change VerifiedLibraries.RustStd.runUtf8Validation (payload.map UInt8.toBitVec) = .ok () at hh
      rw [hutf] at hh
      contradiction
    refine SepWP.weaken_pre (sepConj_mono_right (sepConj_mono_right
      (sepConj_mono_left (heapDecodeStr_error_sret _ _ _ _ _ _)))) ?_
    wp_conv_pre => rw [memRegion_eight]
    simp only [sepExists_sepConj_left, sepExists_sepConj_right]
    apply SepWP.exists_elim; intro errword
    wp_steps
    repeat' (wp_step; wp_steps)
    simp only [List.drop_succ_cons, List.drop_zero, show ¬Utf8Valid (tail.take second.toNat) from hv, ite_false]
    rw [memRegion_split_sub a.sp 4096 4032 64,
      memRegion_split_sub a.sp 64 8 56,
      memRegion_split_sub a.sp 56 8 48,
      memRegion_split_sub a.sp 48 8 40,
      memRegion_split_sub a.sp 40 8 32,
      memRegion_split_sub a.sp 32 8 24,
      memRegion_split_sub a.sp 24 8 16,
      memRegion_split_sub a.sp 16 8 8,
      memRegion_split (a.out + 8#64) 8 8 (by decide)]
    unfold MallocngProcPreserved at *
    have hslice' := congrArg (fun P => (a.buf ↦₈ᵣ UInt8.toBitVec (184 : UInt8)) ∗ ((a.buf + 1#64) ↦₈ᵣ second.toBitVec) ∗ P) hslice
    simp only [List.take_zero, pointsToBytesRO_nil, emp_sepConj, List.drop_zero,
      BitVec.add_zero, ← List.map_take, ← List.map_drop] at hslice'
    rw [show a.buf + 1#64 + 1#64 = a.buf + 2#64 by bv_lin, hslice']
    wp_done


/- Recheck the nonallocating method bodies for every caller supervisor. The
actual validator contract is itself supervisor-parametric. -/
open Lean Meta Elab Command in
run_cmd do
  let ns := `CaseStudies.AlloyRlp.Proofs
  for (source, target) in [(`heapDecodeStr_long_one, `heapDecodeStr_svc_long_one)] do
    let ci ← getConstInfo (ns ++ source)
    let body ← match ci with
      | .thmInfo v => pure v.value
      | .defnInfo v => pure v.value
      | .opaqueInfo v => pure v.value
      | _ => throwError "expected checked body for {source}"
    liftTermElabM do
      withLocalDeclD `svc (← mkArrow (mkConst ``Arm64.State) (mkConst ``Arm64.State)) fun svc => do
        let translate := fun (e : Expr) => e.replace fun
          | .const n us =>
            if n == ``heapPC6 then some (mkApp (.const ``heapSvcPC6 us) svc)
            else if n == ``Syscall.standard then some svc
            else if n == ``heapPC6_pairStep_0x58 then
              some (mkApp (.const (ns ++ `heapSvcPC6_pairStep_0x58) us) svc)
            else if n.getPrefix == ns && n.getString!.startsWith "heapPC6_rebase_fetch_" then
              some (mkApp (.const (ns ++ Name.mkSimple
                (n.getString!.replace "heapPC6_" "heapSvcPC6_")) us) svc)
            else none
          | _ => none
        let type ← mkForallFVars #[svc] (translate ci.type)
        let value ← mkLambdaFVars #[svc] (translate body)
        addDecl (.thmDecl {
          name := ns ++ target
          levelParams := ci.levelParams
          type := type
          value := value })


end CaseStudies.AlloyRlp.Proofs
