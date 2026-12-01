module

public import CaseStudies.AlloyRlp.Proofs.HeapStringValidate
public import CaseStudies.AlloyRlp.Proofs.HeapVecU8Cleanup

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

/-- Library data other than the wrapper error table and validator width table. -/
def heapStringErrorDataFrame (mpl : MultiPlacement) : SepProp :=
  sepAll (((alloyRlpHeapMultiLib.data.filter fun d =>
    !heapAllocatorSymbols.contains d.sym).filter fun d =>
    d.sym != heapErrorTableSym && d.sym != "core:.rodata..Lanon.208").map fun d =>
    if d.readOnly then pointsToBytesRO (mpl.ρ d.sym) (alloyRlpHeapMultiLib.patchedData mpl d)
    else pointsToBytes (mpl.ρ d.sym) (alloyRlpHeapMultiLib.patchedData mpl d))

theorem heapString_error_data (mpl : MultiPlacement) :
    heapDataFrame mpl =
      pointsToBytesRO (mpl.ρ "core:.rodata..Lanon.208") VerifiedLibraries.RustStd.corePlacedData1 ∗
        heapStringErrorDataFrame mpl := by
  rw [← heapString_utf8_table_eq]
  simp [heapDataFrame, heapDataRest, heapStringErrorDataFrame, heapAllocatorSymbols,
    heapErrorTableSym, alloyRlpHeapMultiLib, alloyRlpHeapData, sepAll]
  ac_rfl

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- The UTF-8 error outcome composes with the real wrapper table branch,
retaining both library tables and the complete reviewed error postcondition. -/
theorem heapString_parsed_invalid [RlpHeapPlaced] (h : HeapContext) (bytes initial : List UInt8)
    (off size : Nat) (hv : ¬Utf8Valid ((bytes.drop off).take size))
    (hmodel : decodeStringResult bytes = { error := 11 })
    (hbody : ∀ svc, let prog := (heapSvcPC6 svc).rebase heapPl6.base (fun _ => none)
      subroutine_ok prog (prog.fnAddr "<alloy_rlp::header::Header>::decode_str")
        (alloyRlpHeapMultiLib.withCodeLoaded heapMpl (heapDecodeStrParsedSpec heapMpl bytes off size))) :
    let prog := heapPC10.rebase heapPl10.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "rlp_decode_string")
      (alloyRlpHeapMultiLib.withCodeLoaded heapMpl
        (heapCallSpec heapMpl h (decoderArgs bytes) bytes initial 1 (decodeStringResult bytes))) := by
  dsimp only
  rw [hmodel]
  wp_entry
  have hargs : ∀ rv ∈ decoderArgs bytes a, s0.readReg64 rv.1 = rv.2 := by assumption
  have hx0 := hargs (.x0, a.input) (by simp [decoderArgs])
  have hx1 := hargs (.x1, BitVec.ofNat 64 bytes.length) (by simp [decoderArgs])
  have hx2 := hargs (.x2, a.output) (by simp [decoderArgs])
  have hlen : initial.length = 40 := by assumption
  refine SepWP.mono (oom := fun _ => ⌜False⌝) ?_ (fun _ _ _ _ hp => hp)
  change SepWP _ _ _ _ (fun sf Q =>
    (sf.mem ⊨ Q ∗ R →
      sf.mem ⊨ (heapCallSpec heapMpl h (decoderArgs bytes) bytes initial 1
        { error := 11 }).post a s0 sf ∗ R) ∧
      sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf)
  refine heap_pure_error_lift h heapMpl a bytes initial 1 11 (by decide)
    (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _) ?_
  change SepWP (heapPurePC10.rebase heapPl10.base (fun _ => none)) _ _ _ _
  have hmem : pointsToBytes a.output (initial.map UInt8.toBitVec) ⊢ memRegion a.output 40 := by
    simpa only [List.length_map, hlen] using
      pointsToBytes_entails_memRegion a.output (initial.map UInt8.toBitVec)
  refine SepWP.weaken_pre (sepConj_mono_right (sepConj_mono_left hmem)) ?_
  simp only [heapScratchBytes, inputBytes]
  apply MultiPlacedLib.seq_codeLoaded (mid := heapPl6.base) h_1
  wp_conv_pre =>
    rw [heap_data, heapString_error_data,
      memRegion_split_sub a.sp 8192 3984 4208,
      memRegion_split_sub a.sp 4208 4096 112,
      memRegion_split_sub a.sp 112 8 104,
      memRegion_split_sub a.sp 104 8 96,
      memRegion_split_sub a.sp 96 8 88,
      memRegion_split_sub a.sp 88 24 64,
      memRegion_split_sub a.sp 64 8 56,
      memRegion_split_sub a.sp 56 8 48,
      memRegion_split_sub a.sp 48 8 40,
      memRegion_split_sub a.sp 40 8 32,
      memRegion_split_sub a.sp 32 8 24,
      memRegion_split_sub a.sp 24 8 16,
      memRegion_split_sub a.sp 16 8 8]
  simp only [memRegion_eight, sepExists_sepConj_left, sepExists_sepConj_right]
  repeat' (apply SepWP.exists_elim; intro)
  have hcall := heapDecodeStr_parsed_cross
    (heapPurePC10.rebase heapPl10.base (fun _ => none))
    (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _) bytes off size (by
      have ht := hbody (heapPurePC10.rebase heapPl10.base (fun _ => none)).svc
      refine subroutine_ok_mono_entails ht ?_ ?_
      · intro m s
        simp only [MultiPlacedLib.withCodeLoaded, heapDecodeStrParsedSpec, Reg.x0, Reg.x1]
        rw [sepConj_right_comm, ← sepConj_assoc, pure_sepConj_pure, sepConj_assoc]
        exact Entails.refl _
      · intro m s sf
        exact Entails.refl _)
  simp only [heapDecodeStrParsedSpec, inputBytes] at hcall
  wp_steps
  apply SepWP.done
  · simp only [arm64_norm]; bv_lin
  · wp_norm_lhs
  intro hcl_m
  have hstack : 4096 ≤ (a.sp - 112#64).toNat := by
    have hs : 8192 ≤ a.sp.toNat := by assumption
    bv_omega
  wp_call hcall ({ buf := a.input, cursor := a.sp - 104#64, out := a.sp - 88#64, sp := a.sp - 112#64 } : HeapStrCallMemory)
  wp_conv_pre => simp only [hv, ite_false]
  simp only [MallocngProcPreserved] at *
  have ht := heap_table_length
  wp_conv_pre =>
    rw [memRegion_split a.output 8 32 (by decide),
      memRegion_split (a.output + 8#64) 8 24 (by decide),
      memRegion_split (a.output + 8#64 + 8#64) 8 16 (by decide),
      memRegion_split (a.output + 8#64 + 8#64 + 8#64) 8 8 (by decide)]
  simp only [memRegion_eight, sepExists_sepConj_left, sepExists_sepConj_right]
  repeat' (apply SepWP.exists_elim; intro)
  wp_steps
  repeat' (wp_step; wp_steps)
  unfold heapPureErrorPost heapErrorFrame MallocngProcPreserved
  rw [heap_record_error _ _ (by decide), heap_data, heapString_error_data]
  simp only [inputBytes]
  rw [memRegion_split_sub a.sp 8192 3984 4208,
    memRegion_split_sub a.sp 4208 4096 112,
    memRegion_split_sub a.sp 112 8 104,
    memRegion_split_sub a.sp 104 16 88,
    memRegion_split_sub a.sp 88 8 80,
    memRegion_split_sub a.sp 80 16 64,
    memRegion_split_sub a.sp 64 8 56,
    memRegion_split_sub a.sp 56 8 48,
    memRegion_split_sub a.sp 48 8 40,
    memRegion_split_sub a.sp 40 8 32,
    memRegion_split_sub a.sp 32 8 24,
    memRegion_split_sub a.sp 24 8 16,
    memRegion_split_sub a.sp 16 8 8]
  wp_done

end CaseStudies.AlloyRlp.Proofs
