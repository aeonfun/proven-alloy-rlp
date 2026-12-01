module

public import CaseStudies.AlloyRlp.Proofs.HeapStringHeader

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Empty-input String wrapper, including the actual decode_str call, error
mapping table, output stores, restored frame and RET. -/
theorem heapString_empty [RlpHeapPlaced] (h : HeapContext) (initial : List UInt8) :
    let prog := heapPC10.rebase heapPl10.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "rlp_decode_string")
      (alloyRlpHeapMultiLib.withCodeLoaded heapMpl
        (heapCallSpec heapMpl h (decoderArgs []) [] initial 1 (decodeStringResult []))) := by
  dsimp only
  have hmodel : decodeStringResult [] = { error := 1 } := by decide
  rw [hmodel]
  wp_entry
  have hargs : ∀ rv ∈ decoderArgs [] a, s0.readReg64 rv.1 = rv.2 := by assumption
  have hx0 := hargs (.x0, a.input) (by simp [decoderArgs])
  have hx1 := hargs (.x1, 0#64) (by simp [decoderArgs])
  have hx2 := hargs (.x2, a.output) (by simp [decoderArgs])
  have hlen : initial.length = 40 := by assumption
  refine SepWP.mono (oom := fun _ => ⌜False⌝) ?_ (fun _ _ _ _ hp => hp)
  change SepWP _ _ _ _ (fun sf Q =>
    (sf.mem ⊨ Q ∗ R →
      sf.mem ⊨ (heapCallSpec heapMpl h (decoderArgs []) [] initial 1
        { error := 1 }).post a s0 sf ∗ R) ∧
      sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf)
  refine heap_pure_error_lift h heapMpl a [] initial 1 1 (by decide)
    (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _) ?_
  change SepWP (heapPurePC10.rebase heapPl10.base (fun _ => none)) _ _ _ _
  have hmem : pointsToBytes a.output (initial.map UInt8.toBitVec) ⊢ memRegion a.output 40 := by
    simpa only [List.length_map, hlen] using
      pointsToBytes_entails_memRegion a.output (initial.map UInt8.toBitVec)
  refine SepWP.weaken_pre (sepConj_mono_right (sepConj_mono_left hmem)) ?_
  simp only [heapScratchBytes, inputBytes, List.map_nil, pointsToBytesRO_nil, emp_sepConj]
  apply MultiPlacedLib.seq_codeLoaded (mid := heapPl6.base) h_1
  wp_conv_pre =>
    rw [heap_data,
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
  have hcall := heapDecodeStr_empty_cross
    (heapPurePC10.rebase heapPl10.base (fun _ => none))
    (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _)
  simp only [heapDecodeStrErrorSpec, inputBytes, List.map_nil, pointsToBytesRO_nil,
    emp_sepConj] at hcall
  wp_steps
  apply SepWP.done
  · simp only [arm64_norm]; bv_lin
  · wp_norm_lhs
  intro hcl_m
  have hstack : 4096 ≤ (a.sp - 112#64).toNat := by
    have hs : 8192 ≤ a.sp.toNat := by assumption
    bv_omega
  wp_call hcall ({ buf := a.input, cursor := a.sp - 104#64, out := a.sp - 88#64, sp := a.sp - 112#64 } : HeapStrCallMemory)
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
  rw [heap_record_error _ 1 (by decide), heap_data]
  simp only [inputBytes, List.map_nil, pointsToBytesRO_nil, emp_sepConj]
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

/-- Placement-generic checkpoint for the empty input, with the exact reviewed
heap contract. The all-input String theorem is still to be assembled. -/
theorem heapString_empty_export (h : HeapContext) (initial : List UInt8) :
    alloyRlpHeapMultiLib.subroutineOk "rlp_decode_string"
      (fun mpl => heapCallSpec mpl h (decoderArgs []) [] initial 1 (decodeStringResult [])) := by
  refine ⟨by decide, 10, 0, by decide, fun mpl hpl => ?_⟩
  letI : RlpHeapPlaced := ⟨mpl, hpl⟩
  have ht := heapString_empty h initial
  have hl : lookupBlockSym "rlp_decode_string" alloyRlpHeapMultiLib.blocks = some (10, 0) := by decide
  have hf : alloyRlpHeapMultiLib.fnAddr mpl "rlp_decode_string" = heapPl10.base := by
    simp only [MultiPlacedLib.fnAddr, hl, heapPl10, MultiPlacedLib.blockPlacement,
      BitVec.add_zero]
    rfl
  rw [hf]
  change subroutine_ok (heapPC10.rebase heapPl10.base (fun _ => none)) heapPl10.base
    (alloyRlpHeapMultiLib.withCodeLoaded heapMpl
      (heapCallSpec heapMpl h (decoderArgs []) [] initial 1 (decodeStringResult [])))
  simpa only [Program.fnAddr_rebase, heapPC10_fnOff_0x0, BitVec.add_zero] using ht

end CaseStudies.AlloyRlp.Proofs
