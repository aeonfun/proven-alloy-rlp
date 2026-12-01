module

public import CaseStudies.AlloyRlp.Proofs.HeapBytesPlaced
public import CaseStudies.AlloyRlp.Proofs.HeapModel

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

set_option hygiene false in
macro "heap_bytes_memory" : tactic =>
  `(tactic| (
    have hlen : initial.length = 40 := by assumption
    have hmem : pointsToBytes a.output (initial.map UInt8.toBitVec) ⊢ memRegion a.output 40 := by
      simpa only [List.length_map, hlen] using
        pointsToBytes_entails_memRegion a.output (initial.map UInt8.toBitVec)
    refine SepWP.weaken_pre (sepConj_mono_right (sepConj_mono_left hmem)) ?_
    simp only [heapScratchBytes, inputBytes, List.map_nil, pointsToBytesRO_nil, emp_sepConj]
    wp_conv_pre => rw [heap_data]
    have ht := heap_table_length
    wp_conv_pre =>
      rw [memRegion_split a.output 8 32 (by decide),
        memRegion_split (a.output + 8#64) 8 24 (by decide),
        memRegion_split (a.output + 8#64 + 8#64) 8 16 (by decide),
        memRegion_split (a.output + 8#64 + 8#64 + 8#64) 8 8 (by decide)]
    simp only [memRegion_eight, sepExists_sepConj_left, sepExists_sepConj_right]
    repeat' (apply SepWP.exists_elim; intro)))

set_option hygiene false in
macro "heap_bytes_error_start " bytes:term "," code:term : tactic =>
  `(tactic| (
    have hargs : ∀ rv ∈ decoderArgs $bytes a, s0.readReg64 rv.1 = rv.2 := by assumption
    have hx0 := hargs (.x0, a.input) (by simp [decoderArgs])
    have hx1 := hargs (.x1, BitVec.ofNat 64 (List.length $bytes)) (by simp [decoderArgs])
    have hx2 := hargs (.x2, a.output) (by simp [decoderArgs])
    refine SepWP.mono (oom := fun _ => ⌜False⌝) ?_ (fun _ _ _ _ hp => hp)
    change SepWP _ _ _ _ (fun sf Q =>
      (sf.mem ⊨ Q ∗ R →
        sf.mem ⊨ (heapCallSpec heapMpl h (decoderArgs $bytes) $bytes initial 1
          { error := $code }).post a s0 sf ∗ R) ∧
        sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf)
    refine heap_pure_error_lift h heapMpl a $bytes initial 1 $code (by decide)
      (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _) ?_
    change SepWP (heapPurePC9.rebase heapPl9.base (fun _ => none)) _ _ _ _
    heap_bytes_memory))

set_option hygiene false in
macro "heap_bytes_stack_finish" : tactic =>
  `(tactic| (
    rw [memRegion_split_sub a.sp 8192 8064 128,
      memRegion_split_sub a.sp 128 64 64, memRegion_split_sub a.sp 64 8 56,
      memRegion_split_sub a.sp 56 8 48, memRegion_split_sub a.sp 48 8 40,
      memRegion_split_sub a.sp 40 8 32, memRegion_split_sub a.sp 32 8 24,
      memRegion_split_sub a.sp 24 8 16, memRegion_split_sub a.sp 16 8 8]
    wp_done))

set_option hygiene false in
macro "heap_bytes_error_finish " code:term : tactic =>
  `(tactic| (
    unfold heapPureErrorPost heapErrorFrame MallocngProcPreserved
    rw [heap_record_error _ $code (by decide), heap_data]
    simp only [inputBytes, List.map_cons, pointsToBytesRO_cons,
      List.map_nil, pointsToBytesRO_nil, emp_sepConj]
    heap_bytes_stack_finish))

/-- Empty input reaches the real error stores and RET without calling an allocator. -/
theorem heapBytes_empty [RlpHeapPlaced] (h : HeapContext) (initial : List UInt8) :
    let prog := heapPC9.rebase heapPl9.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "rlp_decode_bytes")
      (alloyRlpHeapMultiLib.withCodeLoaded heapMpl
        (heapCallSpec heapMpl h (decoderArgs []) [] initial 1 (decodeBytesResult []))) := by
  dsimp only
  change subroutine_ok _ _ (alloyRlpHeapMultiLib.withCodeLoaded heapMpl
    (heapCallSpec heapMpl h (decoderArgs []) [] initial 1 { error := 1 }))
  wp_entry
  heap_bytes_error_start ([] : List UInt8), 1
  wp_steps
  repeat' (wp_step; wp_steps)
  heap_bytes_error_finish 1

set_option hygiene false in
macro "heap_bytes_short_facts " first:ident tail:ident : tactic =>
  `(tactic| (
    have hu : ($first).toNat < 256 := ($first).toBitVec.isLt
    have hv : ($first).toBitVec.toNat = ($first).toNat := rfl
    have hsign : (BitVec.signExtend 32 ($first).toBitVec).getLsbD 31 = true := by bv_bits
    have hlenpos : 0 < ($first :: $tail).length := by simp
    have hbound : ($first :: $tail).length < 2^64 := by omega
    have hnz : BitVec.ofNat 64 ($first :: $tail).length ≠ 0#64 := by bv_arith
    have hmask : BitVec.zeroExtend 64 (BitVec.signExtend 32 ($first).toBitVec) &&& 255#64 =
        BitVec.ofNat 64 ($first).toNat := by bv_bits))

/-- Complete short-list envelopes are rejected as lists; truncated ones fail
before the type check, as required by the reviewed RLP specification. -/
theorem heapBytes_shortList_model (first : UInt8) (tail : List UInt8)
    (hp : 192 ≤ first.toNat ∧ first.toNat ≤ 247) :
    decodeBytesResult (first :: tail) =
      { error := if first.toNat - 192 ≤ tail.length then 9 else 1 } := by
  have hfull : (1 + (first.toNat - 192) ≤ tail.length + 1) ↔
      first.toNat - 192 ≤ tail.length := by omega
  by_cases hf : first.toNat - 192 ≤ tail.length
  all_goals simp [decodeBytesResult, decodeOwnedBytes, decodeBytesString,
    decodeBytes, decodeHeader, show ¬first.toNat < 128 by omega,
    show ¬first.toNat ≤ 183 by omega, hp, explicitHeader, hfull, hf,
    Except.mapError, Except.bind, Bind.bind, heapByteResult, DecodeError.code, RlpError.code]

theorem heapBytes_shortList [RlpHeapPlaced] (h : HeapContext)
    (first : UInt8) (tail initial : List UInt8)
    (hp : 192 ≤ first.toNat ∧ first.toNat ≤ 247) :
    let prog := heapPC9.rebase heapPl9.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "rlp_decode_bytes")
      (alloyRlpHeapMultiLib.withCodeLoaded heapMpl
        (heapCallSpec heapMpl h (decoderArgs (first :: tail)) (first :: tail) initial 1
          (decodeBytesResult (first :: tail)))) := by
  dsimp only
  rw [heapBytes_shortList_model first tail hp]
  by_cases hf : first.toNat - 192 ≤ tail.length
  · simp only [hf, ↓reduceIte]
    wp_entry
    heap_bytes_short_facts first tail
    have hclass : (BitVec.truncate 32 (BitVec.ofNat 64 first.toNat)).ule 183#32 = false := by bv_arith
    have hrange : (200#32).ule
        (BitVec.truncate 32 (BitVec.ofNat 64 first.toNat) + 8#32 &&& 255#32) = true := by bv_bits
    have hfull : (BitVec.zeroExtend 64 (first.toBitVec + 64#8)).ule
        (BitVec.ofNat 64 (tail.length + 1) - 1#64) = true := by
      simp only [List.length_cons] at *; bv_bits
    heap_bytes_error_start (first :: tail), 9
    simp only [List.map_cons, pointsToBytesRO_cons]
    wp_steps
    repeat' (wp_step; wp_steps)
    heap_bytes_error_finish 9
  · simp only [hf, ↓reduceIte]
    wp_entry
    heap_bytes_short_facts first tail
    have hclass : (BitVec.truncate 32 (BitVec.ofNat 64 first.toNat)).ule 183#32 = false := by bv_arith
    have hrange : (200#32).ule
        (BitVec.truncate 32 (BitVec.ofNat 64 first.toNat) + 8#32 &&& 255#32) = true := by bv_bits
    have hfull : (BitVec.zeroExtend 64 (first.toBitVec + 64#8)).ule
        (BitVec.ofNat 64 (tail.length + 1) - 1#64) = false := by
      simp only [List.length_cons] at *; bv_bits
    heap_bytes_error_start (first :: tail), 1
    simp only [List.map_cons, pointsToBytesRO_cons]
    wp_steps
    repeat' (wp_step; wp_steps)
    heap_bytes_error_finish 1

/-- A short string whose declared payload is missing returns input-too-short. -/
theorem heapBytes_shortTruncated_model (first : UInt8) (tail : List UInt8)
    (hp : 128 ≤ first.toNat ∧ first.toNat ≤ 183)
    (hf : tail.length < first.toNat - 128) :
    decodeBytesResult (first :: tail) = { error := 1 } := by
  have hn : ¬1 + (first.toNat - 128) ≤ tail.length + 1 := by omega
  by_cases he : first.toNat - 128 = 1
  · have ht : tail = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst tail
    simp [decodeBytesResult, decodeOwnedBytes, decodeBytesString, decodeBytes,
      decodeHeader, show ¬first.toNat < 128 by omega, hp.2, he, explicitHeader, heapByteResult,
      Except.mapError, Except.bind, Bind.bind, DecodeError.code, RlpError.code]
  · simp [decodeBytesResult, decodeOwnedBytes, decodeBytesString, decodeBytes,
      decodeHeader, show ¬first.toNat < 128 by omega, hp.2, he, explicitHeader, hn,
      heapByteResult, Except.mapError, Except.bind, Bind.bind, DecodeError.code, RlpError.code]

theorem heapBytes_shortTruncated [RlpHeapPlaced] (h : HeapContext)
    (first : UInt8) (tail initial : List UInt8)
    (hp : 128 ≤ first.toNat ∧ first.toNat ≤ 183)
    (hf : tail.length < first.toNat - 128) :
    let prog := heapPC9.rebase heapPl9.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "rlp_decode_bytes")
      (alloyRlpHeapMultiLib.withCodeLoaded heapMpl
        (heapCallSpec heapMpl h (decoderArgs (first :: tail)) (first :: tail) initial 1
          (decodeBytesResult (first :: tail)))) := by
  dsimp only
  rw [heapBytes_shortTruncated_model first tail hp hf]
  by_cases he : first.toNat = 129
  · have ht : tail = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst tail
    have hpfirst : first = 129 := by
      apply UInt8.eq_iff_toBitVec_eq.mpr
      exact BitVec.eq_of_toNat_eq he
    subst first
    wp_entry
    have hnz : BitVec.ofNat 64 ([129] : List UInt8).length ≠ 0#64 := by decide
    heap_bytes_error_start [129], 1
    simp only [List.map_cons, pointsToBytesRO_cons, List.map_nil, pointsToBytesRO_nil, sepConj_emp]
    wp_steps
    repeat' (wp_step; wp_steps)
    heap_bytes_error_finish 1
  · wp_entry
    heap_bytes_short_facts first tail
    have hclass : (BitVec.truncate 32 (BitVec.ofNat 64 first.toNat)).ule 183#32 = true := by bv_arith
    have hsize : BitVec.ofNat 64 first.toNat &&& 127#64 = BitVec.ofNat 64 (first.toNat - 128) := by bv_bits
    have hne : (BitVec.truncate 32 (BitVec.ofNat 64 (first.toNat - 128))) ≠ 1#32 := by bv_arith
    have hfull : (BitVec.ofNat 64 (first.toNat - 128)).ule
        (BitVec.ofNat 64 (first :: tail).length - 1#64) = false := by
      simp only [List.length_cons] at *; bv_arith
    heap_bytes_error_start (first :: tail), 1
    simp only [List.map_cons, pointsToBytesRO_cons]
    wp_steps
    repeat' (wp_step; wp_steps)
    heap_bytes_error_finish 1

/-- The Besu single-byte canonicality case is rejected even with an arbitrary suffix. -/
theorem heapBytes_noncanonicalSingle_model (second : UInt8) (tail : List UInt8)
    (hp : second.toNat < 128) :
    decodeBytesResult (129 :: second :: tail) = { error := 2 } := by
  simp [decodeBytesResult, decodeOwnedBytes, decodeBytesString, decodeBytes,
    decodeHeader, hp, Except.mapError, Except.bind, Bind.bind,
    heapByteResult, DecodeError.code, RlpError.code]

theorem heapBytes_noncanonicalSingle [RlpHeapPlaced] (h : HeapContext)
    (second : UInt8) (tail initial : List UInt8) (hp : second.toNat < 128) :
    let prog := heapPC9.rebase heapPl9.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "rlp_decode_bytes")
      (alloyRlpHeapMultiLib.withCodeLoaded heapMpl
        (heapCallSpec heapMpl h (decoderArgs (129 :: second :: tail))
          (129 :: second :: tail) initial 1 (decodeBytesResult (129 :: second :: tail)))) := by
  dsimp only
  rw [heapBytes_noncanonicalSingle_model second tail hp]
  wp_entry
  have hu : second.toBitVec.toNat < 128 := hp
  have hsign : (BitVec.signExtend 32 second.toBitVec).getLsbD 31 = false := by bv_bits
  have hb : (129 :: second :: tail).length < 2^64 := by omega
  have hnz : BitVec.ofNat 64 (129 :: second :: tail).length ≠ 0#64 := by
    simp only [List.length_cons] at *; bv_arith
  have hrest : BitVec.ofNat 64 (129 :: second :: tail).length - 1#64 ≠ 0#64 := by
    simp only [List.length_cons] at *; bv_arith
  heap_bytes_error_start (129 :: second :: tail), 2
  simp only [List.map_cons, pointsToBytesRO_cons]
  wp_steps
  repeat' (wp_step; wp_steps)
  heap_bytes_error_finish 2

end CaseStudies.AlloyRlp.Proofs
