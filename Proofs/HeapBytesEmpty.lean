module

public import CaseStudies.AlloyRlp.Proofs.HeapBytesErrors
public import CaseStudies.AlloyRlp.Proofs.HeapBytesData
public import CaseStudies.AlloyRlp.Proofs.HeapBytesEmptyConvert

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

@[simp, arm64_norm, wp_norm] theorem heapBytes_fromVec_address [RlpHeapPlaced] :
    heapPl9.ρ "<bytes::bytes::Bytes as core::convert::From<alloc::vec::Vec<u8>>>::from" = heapPl38.base := by
  have h : lookupBlockSym "<bytes::bytes::Bytes as core::convert::From<alloc::vec::Vec<u8>>>::from"
      alloyRlpHeapMultiLib.blocks = some (38, 0) := by decide
  simp [heapPl9, heapPl38, MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, h]

@[simp, arm64_norm, wp_norm] theorem heapBytes_intoVec_address [RlpHeapPlaced] :
    heapPl9.ρ "<alloc::vec::Vec<u8> as core::convert::From<bytes::bytes::Bytes>>::from" = heapPl39.base := by
  have h : lookupBlockSym "<alloc::vec::Vec<u8> as core::convert::From<bytes::bytes::Bytes>>::from"
      alloyRlpHeapMultiLib.blocks = some (39, 0) := by decide
  simp [heapPl9, heapPl39, MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, h]

@[simp, arm64_norm, wp_norm] theorem heapBytes_fromVec_call [RlpHeapPlaced] :
    heapPl9.base + 104#64 + (heapPl38.base - heapPl9.base - 104#64) = heapPl38.base := by bv_lin

@[simp, arm64_norm, wp_norm] theorem heapBytes_intoVec_call [RlpHeapPlaced] :
    heapPl9.base + 132#64 + (heapPl39.base - heapPl9.base - 132#64) = heapPl39.base := by bv_lin

theorem heapBytes_emptyString_model (tail : List UInt8) :
    decodeBytesResult (128 :: tail) = { consumed := 1 } := by
  simp [decodeBytesResult, decodeOwnedBytes, decodeBytesString, decodeBytes,
    decodeHeader, explicitHeader, heapByteResult,
    Except.mapError, Except.bind, Bind.bind]

/-- An empty RLP string takes the complete real Vec→Bytes→Vec conversion
chain, including its indirect static vtable dispatch, before the ABI stores. -/
theorem heapBytes_emptyString [RlpHeapPlaced] (h : HeapContext)
    (tail initial : List UInt8) :
    let prog := heapPC9.rebase heapPl9.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "rlp_decode_bytes")
      (alloyRlpHeapMultiLib.withCodeLoaded heapMpl
        (heapCallSpec heapMpl h (decoderArgs (128 :: tail)) (128 :: tail) initial 1
          (decodeBytesResult (128 :: tail)))) := by
  dsimp only
  rw [heapBytes_emptyString_model]
  wp_entry
  have hargs : ∀ rv ∈ decoderArgs (128 :: tail) a, s0.readReg64 rv.1 = rv.2 := by assumption
  have hx0 := hargs (.x0, a.input) (by simp [decoderArgs])
  have hx1 := hargs (.x1, BitVec.ofNat 64 (128 :: tail).length) (by simp [decoderArgs])
  have hx2 := hargs (.x2, a.output) (by simp [decoderArgs])
  have hb : (128 :: tail).length < 2^64 := by omega
  have hnz : BitVec.ofNat 64 (128 :: tail).length ≠ 0#64 := by
    simp only [List.length_cons] at *; bv_arith
  have hrest : (0#64).ule (BitVec.ofNat 64 (tail.length + 1) - 1#64) = true := by bv_arith
  refine SepWP.mono (oom := fun _ => ⌜False⌝) ?_ (fun _ _ _ _ hp => hp)
  change SepWP _ _ _ _ (fun sf Q =>
    (sf.mem ⊨ Q ∗ R →
      sf.mem ⊨ (heapCallSpec heapMpl h (decoderArgs (128 :: tail)) (128 :: tail) initial 1
        { consumed := 1 }).post a s0 sf ∗ R) ∧
      sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf)
  refine heap_pure_empty_lift h heapMpl a (128 :: tail) initial 1 1 (by decide)
    (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _) ?_
  change SepWP (heapPurePC9.rebase heapPl9.base (fun _ => none)) _ _ _ _
  have hlen : initial.length = 40 := by assumption
  have hmem : pointsToBytes a.output (initial.map UInt8.toBitVec) ⊢ memRegion a.output 40 := by
    simpa only [List.length_map, hlen] using
      pointsToBytes_entails_memRegion a.output (initial.map UInt8.toBitVec)
  refine SepWP.weaken_pre (sepConj_mono_right (sepConj_mono_left hmem)) ?_
  simp only [heapScratchBytes, inputBytes, List.map_cons, pointsToBytesRO_cons]
  wp_conv_pre =>
    rw [heapBytes_data]
    unfold heapBytesVtable
    rw [memRegion_split_sub a.sp 8192 8016 176,
      memRegion_split_sub a.sp 176 48 128,
      memRegion_split_sub a.sp 128 8 120,
      memRegion_split_sub a.sp 120 32 88,
      memRegion_split_sub a.sp 88 8 80,
      memRegion_split_sub a.sp 80 8 72,
      memRegion_split_sub a.sp 72 8 64,
      memRegion_split a.output 8 32 (by decide),
      memRegion_split (a.output + 8#64) 8 24 (by decide),
      memRegion_split (a.output + 8#64 + 8#64) 8 16 (by decide),
      memRegion_split (a.output + 8#64 + 8#64 + 8#64) 8 8 (by decide)]
  simp only [memRegion_eight, sepExists_sepConj_left, sepExists_sepConj_right]
  repeat' (apply SepWP.exists_elim; intro)
  apply MultiPlacedLib.seq_codeLoaded (mid := heapPl39.base) ‹alloyRlpHeapMultiLib.CodeLoaded heapMpl s0.mem›
  wp_cut_codeLoaded
  wp_steps
  repeat' (wp_step; wp_steps)
  apply SepWP.done
  · wp_norm_lhs
  · wp_norm_lhs
  intro hcl_m
  have hcross38 := MultiPlacedLib.subroutine_ok_of_block_hooks (j := 38) (by decide)
    (heapBytes_fromEmptyVec (a.sp - 88#64) (a.sp - 120#64))
    (P := heapPurePC9.rebase heapPl9.base (fun _ => none))
    (by
      intro pc
      rw [MultiPlacedLib.externAt?_blockProgram_none]
      change none = ((heapPC9.rebase heapPl9.base (fun _ => none)).withSvc noSyscalls).externAt? pc
      rw [externAt?_withSvc]
      exact (PlacedLib.externAt?_program_rebase_none _ _ _ _).symm)
  wp_call hcross38 ()
  simp only [MallocngProcPreserved, wp_norm] at hpost
  rcases hpost with ⟨hfs, htrace, htp, hbrkStart, horacle, hsym, hsig⟩
  wp_steps
  repeat' (wp_step; wp_steps)
  apply SepWP.done
  · wp_norm_lhs
  · wp_norm_lhs
  intro hcl_m2
  have hcross39 := MultiPlacedLib.subroutine_ok_of_block_hooks (j := 39) (by decide)
    (heapBytes_intoEmptyVec (a.sp - 120#64) (a.sp - 88#64) (heapMpl.ρ heapBytesStaticTableSym))
    (P := heapPurePC9.rebase heapPl9.base (fun _ => none))
    (by
      intro pc
      rw [MultiPlacedLib.externAt?_blockProgram_none]
      change none = ((heapPC9.rebase heapPl9.base (fun _ => none)).withSvc noSyscalls).externAt? pc
      rw [externAt?_withSvc]
      exact (PlacedLib.externAt?_program_rebase_none _ _ _ _).symm)
  wp_call hcross39 ()
  simp only [MallocngProcPreserved, wp_norm] at hpost
  rcases hpost with ⟨hfs2, htrace2, htp2, hbrkStart2, horacle2, hsym2, hsig2⟩
  wp_steps
  repeat' (wp_step; wp_steps)
  unfold heapPureEmptyPost heapEmptyFrame MallocngProcPreserved
  rw [heap_record_empty, heapBytes_data]
  unfold heapBytesVtable
  simp only [inputBytes, List.map_cons, pointsToBytesRO_cons]
  rw [memRegion_split_sub a.sp 8192 8016 176,
    memRegion_split_sub a.sp 176 48 128,
    memRegion_split_sub a.sp 128 8 120,
    memRegion_split_sub a.sp 120 8 112,
    memRegion_split_sub a.sp 112 8 104,
    memRegion_split_sub a.sp 104 8 96,
    memRegion_split_sub a.sp 96 8 88,
    memRegion_split_sub a.sp 88 8 80,
    memRegion_split_sub a.sp 80 8 72,
    memRegion_split_sub a.sp 72 8 64,
    memRegion_split_sub a.sp 64 8 56,
    memRegion_split_sub a.sp 56 8 48,
    memRegion_split_sub a.sp 48 8 40,
    memRegion_split_sub a.sp 40 8 32,
    memRegion_split_sub a.sp 32 8 24,
    memRegion_split_sub a.sp 24 8 16,
    memRegion_split_sub a.sp 16 8 8]
  apply SepWP.done
  · wp_norm_lhs
  · wp_norm_lhs
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  all_goals simp_all only [wp_norm, arm64_norm, CalleeSavedPreserved,
    show BitVec.zeroExtend 64 (UInt8.toBitVec 128) &&& 127#64 = 0#64 by decide,
    BitVec.sub_zero, List.length_cons,
    show ∀ n : BitVec 64, n - (n - 1#64) = 1#64 by intro n; bv_lin]
  all_goals sep_entail

end CaseStudies.AlloyRlp.Proofs
