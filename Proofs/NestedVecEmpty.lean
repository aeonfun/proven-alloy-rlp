module

public import CaseStudies.AlloyRlp.Proofs.NestedVecHeader

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

theorem nestedVec_emptyList_model (tail : List UInt8) :
    decodeVecVecU8Result (192 :: tail) = { consumed := 1 } := by
  simp [decodeVecVecU8Result, decodeVecVecU8, decodeBytesList,
    decodeBytes, decodeHeader, explicitHeader, Except.mapError, Except.bind, Bind.bind,
    decodeVecU8Items]

/-- Empty outer lists transfer the typed dangling pointer and no child or
outer allocation, retaining every unrelated heap block and budget peak. -/
theorem nestedVec_emptyList [RlpTierCHeapPlaced] (h : HeapContext)
    (tail initial : List UInt8) :
    let prog := nestedPC13.rebase nestedPl13.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "rlp_decode_vec_vec_u8")
      (alloyRlpTierCHeapMultiLib.withCodeLoaded nestedMpl
        (nestedHeapSpec nestedMpl h (192 :: tail) initial
          (decodeVecVecU8Result (192 :: tail)))) := by
  dsimp only
  rw [nestedVec_emptyList_model]
  wp_entry
  have hborrow := (show tierCBorrowDomain a.input _ 1 from by assumption)
  have hbytesBound := hborrow.2.2.1
  have hargs : ∀ rv ∈ decoderArgs (192 :: tail) a, s0.readReg64 rv.1 = rv.2 := by assumption
  have hx0 := hargs (.x0, a.input) (by simp [decoderArgs])
  have hx1 := hargs (.x1, BitVec.ofNat 64 (192 :: tail).length) (by simp [decoderArgs])
  have hx2 := hargs (.x2, a.output) (by simp [decoderArgs])
  have hb : (192 :: tail).length < 2^64 := by omega
  have hnz : BitVec.ofNat 64 (192 :: tail).length ≠ 0#64 := by
    simp only [List.length_cons] at *; bv_arith
  have hge : (0#64).ule (BitVec.ofNat 64 (192 :: tail).length - 1#64) = true := by bv_arith
  change SepWP _ _ _ _ (fun sf Q =>
    (sf.mem ⊨ Q ∗ R →
      sf.mem ⊨ (nestedHeapSpec nestedMpl h (192 :: tail) initial
        { consumed := 1 }).post a s0 sf ∗ R) ∧
      sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf)
  refine nested_pure_empty_lift h nestedMpl a (192 :: tail) initial 1
    (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _) ?_
  change SepWP (nestedPurePC13.rebase nestedPl13.base (fun _ => none)) _ _ _ _
  nested_noalloc_memory
  simp only [List.map_cons, pointsToBytesRO_cons]
  wp_steps
  repeat' (wp_step; wp_steps)
  wp_conv_pre =>
    simp only [show BitVec.zeroExtend 64 (BitVec.zeroExtend 32 (UInt8.toBitVec 192) + 64#32) &&&
      255#64 = 0#64 from by decide, BitVec.sub_zero,
      show ∀ n : BitVec 64, n - (n - 1#64) = 1#64 from by intro n; bv_arith]
  unfold nestedPureEmptyPost nestedEmptyFrame MallocngProcPreserved
  rw [heap_record_empty, nested_data]
  simp only [inputBytes, List.map_cons, pointsToBytesRO_cons,
    List.map_nil, pointsToBytesRO_nil, emp_sepConj]
  rw [memRegion_split_sub a.sp 8192 8032 160,
    memRegion_split_sub a.sp 160 8 152, memRegion_split_sub a.sp 152 8 144,
    memRegion_split_sub a.sp 144 8 136, memRegion_split_sub a.sp 136 8 128,
    memRegion_split_sub a.sp 128 8 120, memRegion_split_sub a.sp 120 8 112,
    memRegion_split_sub a.sp 112 32 80, memRegion_split_sub a.sp 80 8 72,
    memRegion_split_sub a.sp 72 8 64, memRegion_split_sub a.sp 64 8 56,
    memRegion_split_sub a.sp 56 8 48, memRegion_split_sub a.sp 48 8 40,
    memRegion_split_sub a.sp 40 8 32, memRegion_split_sub a.sp 32 8 24,
    memRegion_split_sub a.sp 24 8 16, memRegion_split_sub a.sp 16 8 8]
  wp_done

end CaseStudies.AlloyRlp.Proofs
