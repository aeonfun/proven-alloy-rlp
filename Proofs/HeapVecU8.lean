module

public import CaseStudies.AlloyRlp.Proofs.HeapPlaced
public import CaseStudies.AlloyRlp.Proofs.HeapModel
public import CaseStudies.AlloyRlp.Proofs.HeapU8Slow

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

set_option hygiene false in
macro "heap_noalloc_memory" : tactic =>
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
macro "heap_error_start " bytes:term "," code:term : tactic =>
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
    change SepWP (heapPurePC12.rebase heapPl12.base (fun _ => none)) _ _ _ _
    heap_noalloc_memory))

set_option hygiene false in
macro "heap_empty_start " bytes:term "," consumed:term : tactic =>
  `(tactic| (
    have hargs : ∀ rv ∈ decoderArgs $bytes a, s0.readReg64 rv.1 = rv.2 := by assumption
    have hx0 := hargs (.x0, a.input) (by simp [decoderArgs])
    have hx1 := hargs (.x1, BitVec.ofNat 64 (List.length $bytes)) (by simp [decoderArgs])
    have hx2 := hargs (.x2, a.output) (by simp [decoderArgs])
    refine SepWP.mono (oom := fun _ => ⌜False⌝) ?_ (fun _ _ _ _ hp => hp)
    change SepWP _ _ _ _ (fun sf Q =>
      (sf.mem ⊨ Q ∗ R →
        sf.mem ⊨ (heapCallSpec heapMpl h (decoderArgs $bytes) $bytes initial 1
          { consumed := $consumed }).post a s0 sf ∗ R) ∧
        sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf)
    refine heap_pure_empty_lift h heapMpl a $bytes initial 1 $consumed (by decide)
      (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _) ?_
    change SepWP (heapPurePC12.rebase heapPl12.base (fun _ => none)) _ _ _ _
    heap_noalloc_memory))

set_option hygiene false in
macro "heap_stack_finish" : tactic =>
  `(tactic| (
    rw [memRegion_split_sub a.sp 8192 8064 128,
      memRegion_split_sub a.sp 128 8 120, memRegion_split_sub a.sp 120 8 112,
      memRegion_split_sub a.sp 112 8 104, memRegion_split_sub a.sp 104 40 64,
      memRegion_split_sub a.sp 64 8 56, memRegion_split_sub a.sp 56 8 48,
      memRegion_split_sub a.sp 48 8 40, memRegion_split_sub a.sp 40 8 32,
      memRegion_split_sub a.sp 32 8 24, memRegion_split_sub a.sp 24 8 16,
      memRegion_split_sub a.sp 16 8 8]
    wp_done))

set_option hygiene false in
macro "heap_error_finish " code:term : tactic =>
  `(tactic| (
    unfold heapPureErrorPost heapErrorFrame MallocngProcPreserved
    rw [heap_record_error _ $code (by decide), heap_data]
    simp only [inputBytes, List.map_cons, pointsToBytesRO_cons,
      List.map_nil, pointsToBytesRO_nil, emp_sepConj]
    heap_stack_finish))

set_option hygiene false in
macro "heap_empty_finish" : tactic =>
  `(tactic| (
    unfold heapPureEmptyPost heapEmptyFrame MallocngProcPreserved
    rw [heap_record_empty, heap_data]
    simp only [inputBytes, List.map_cons, pointsToBytesRO_cons,
      List.map_nil, pointsToBytesRO_nil, emp_sepConj]
    heap_stack_finish))

theorem heapVecU8_empty [RlpHeapPlaced] (h : HeapContext) (initial : List UInt8) :
    let prog := heapPC12.rebase heapPl12.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "rlp_decode_vec_u8")
      (alloyRlpHeapMultiLib.withCodeLoaded heapMpl
        (heapCallSpec heapMpl h (decoderArgs []) [] initial 1 (decodeVecU8Result []))) := by
  dsimp only
  wp_entry
  have hargs : ∀ rv ∈ decoderArgs [] a, s0.readReg64 rv.1 = rv.2 := by assumption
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
  change SepWP (heapPurePC12.rebase heapPl12.base (fun _ => none)) _ _ _ _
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
  repeat' (apply SepWP.exists_elim; intro)
  wp_steps
  repeat' (wp_step; wp_steps)
  unfold heapPureErrorPost heapErrorFrame MallocngProcPreserved
  rw [heap_record_error _ 1 (by decide), heap_data]
  simp only [inputBytes, List.map_nil, pointsToBytesRO_nil, emp_sepConj]
  rw [memRegion_split_sub a.sp 8192 8064 128,
    memRegion_split_sub a.sp 128 8 120, memRegion_split_sub a.sp 120 8 112,
    memRegion_split_sub a.sp 112 8 104, memRegion_split_sub a.sp 104 40 64,
    memRegion_split_sub a.sp 64 8 56, memRegion_split_sub a.sp 56 8 48,
    memRegion_split_sub a.sp 48 8 40, memRegion_split_sub a.sp 40 8 32,
    memRegion_split_sub a.sp 32 8 24, memRegion_split_sub a.sp 24 8 16,
    memRegion_split_sub a.sp 16 8 8]
  wp_done

theorem heapVecU8_literal_model (first : UInt8) (tail : List UInt8)
    (hp : first.toNat < 128) :
    decodeVecU8Result (first :: tail) = { error := 8 } := by
  simp [decodeVecU8Result, decodeVecU8, decodeUIntList, decodeBytesList,
    decodeBytes, decodeHeader, hp, Except.mapError, Except.bind, Bind.bind,
    Except.map, heapByteResult, DecodeError.code]

theorem heapVecU8_literal [RlpHeapPlaced] (h : HeapContext)
    (first : UInt8) (tail initial : List UInt8) (hp : first.toNat < 128) :
    let prog := heapPC12.rebase heapPl12.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "rlp_decode_vec_u8")
      (alloyRlpHeapMultiLib.withCodeLoaded heapMpl
        (heapCallSpec heapMpl h (decoderArgs (first :: tail)) (first :: tail) initial 1
          (decodeVecU8Result (first :: tail)))) := by
  dsimp only
  rw [heapVecU8_literal_model first tail hp]
  wp_entry
  have hu : first.toBitVec.toNat < 128 := hp
  have hsign : (BitVec.signExtend 32 first.toBitVec).getLsbD 31 = false := by bv_bits
  have hlenpos : 0 < (first :: tail).length := by simp
  have hbound : (first :: tail).length < 2^64 := by omega
  have hnz : BitVec.ofNat 64 (first :: tail).length ≠ 0#64 := by bv_arith
  heap_error_start (first :: tail), 8
  simp only [List.map_cons, pointsToBytesRO_cons]
  wp_steps
  repeat' (wp_step; wp_steps)
  heap_error_finish 8

theorem heapVecU8_shortString_model (first : UInt8) (tail : List UInt8)
    (hp : 128 ≤ first.toNat ∧ first.toNat ≤ 183) (hne : first.toNat ≠ 129) :
    decodeVecU8Result (first :: tail) =
      { error := if first.toNat - 128 ≤ tail.length then 8 else 1 } := by
  have hsize : first.toNat - 128 ≠ 1 := by omega
  by_cases hf : first.toNat - 128 ≤ tail.length
  all_goals simp [decodeVecU8Result, decodeVecU8, decodeUIntList, decodeBytesList,
    decodeBytes, decodeHeader, show ¬first.toNat < 128 by omega, hp.2, hsize,
    explicitHeader, show (1 + (first.toNat - 128) ≤ tail.length + 1) ↔
      first.toNat - 128 ≤ tail.length by omega,
    hf, Except.mapError, Except.bind, Bind.bind, Except.map, heapByteResult,
    DecodeError.code, RlpError.code]

set_option hygiene false in
macro "heap_shortString_entry " first:ident tail:ident : tactic =>
  `(tactic| (
    have hu : ($first).toNat < 256 := ($first).toBitVec.isLt
    have hv : ($first).toBitVec.toNat = ($first).toNat := rfl
    have hsign : (BitVec.signExtend 32 ($first).toBitVec).getLsbD 31 = true := by bv_bits
    have hlenpos : 0 < ($first :: $tail).length := by simp
    have hbound : ($first :: $tail).length < 2^64 := by omega
    have hnz : BitVec.ofNat 64 ($first :: $tail).length ≠ 0#64 := by bv_arith
    have hmask : BitVec.zeroExtend 64 (BitVec.signExtend 32 ($first).toBitVec) &&& 255#64 =
        BitVec.ofNat 64 ($first).toNat := by bv_bits
    have hsize : BitVec.ofNat 64 ($first).toNat &&& 127#64 =
        BitVec.ofNat 64 (($first).toNat - 128) := by bv_bits
    have hcmp : (184#32).ule (BitVec.truncate 32 (BitVec.ofNat 64 ($first).toNat)) = false := by bv_arith
    have hneone : BitVec.truncate 32 (BitVec.ofNat 64 (($first).toNat - 128)) ≠ 1#32 := by bv_arith))

theorem heapVecU8_shortString [RlpHeapPlaced] (h : HeapContext)
    (first : UInt8) (tail initial : List UInt8)
    (hp : 128 ≤ first.toNat ∧ first.toNat ≤ 183) (hne : first.toNat ≠ 129) :
    let prog := heapPC12.rebase heapPl12.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "rlp_decode_vec_u8")
      (alloyRlpHeapMultiLib.withCodeLoaded heapMpl
        (heapCallSpec heapMpl h (decoderArgs (first :: tail)) (first :: tail) initial 1
          (decodeVecU8Result (first :: tail)))) := by
  dsimp only
  rw [heapVecU8_shortString_model first tail hp hne]
  by_cases hfit : first.toNat - 128 ≤ tail.length
  · simp only [hfit, ↓reduceIte]
    wp_entry
    heap_shortString_entry first tail
    have hcompare : (BitVec.ofNat 64 (first.toNat - 128)).ule
        (BitVec.ofNat 64 (first :: tail).length - 1#64) = true := by
      simp only [List.length_cons] at *; bv_arith
    heap_error_start (first :: tail), 8
    simp only [List.map_cons, pointsToBytesRO_cons]
    wp_steps
    repeat' (wp_step; wp_steps)
    heap_error_finish 8
  · simp only [hfit, ↓reduceIte]
    wp_entry
    heap_shortString_entry first tail
    have hcompare : (BitVec.ofNat 64 (first.toNat - 128)).ule
        (BitVec.ofNat 64 (first :: tail).length - 1#64) = false := by
      simp only [List.length_cons] at *; bv_arith
    heap_error_start (first :: tail), 1
    simp only [List.map_cons, pointsToBytesRO_cons]
    wp_steps
    repeat' (wp_step; wp_steps)
    heap_error_finish 1

theorem heapVecU8_81_empty [RlpHeapPlaced] (h : HeapContext) (initial : List UInt8) :
    let prog := heapPC12.rebase heapPl12.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "rlp_decode_vec_u8")
      (alloyRlpHeapMultiLib.withCodeLoaded heapMpl
        (heapCallSpec heapMpl h (decoderArgs [129]) [129] initial 1
          (decodeVecU8Result [129]))) := by
  dsimp only
  have hm : decodeVecU8Result [129] = { error := 1 } := by decide
  rw [hm]
  wp_entry
  heap_error_start [129], 1
  simp only [List.map_cons, pointsToBytesRO_cons, List.map_nil, pointsToBytesRO_nil,
    sepConj_emp]
  wp_steps
  repeat' (wp_step; wp_steps)
  heap_error_finish 1

theorem heapVecU8_81_model (second : UInt8) (tail : List UInt8) :
    decodeVecU8Result (129 :: second :: tail) =
      { error := if second.toNat < 128 then 2 else 8 } := by
  by_cases hp : second.toNat < 128
  all_goals simp [decodeVecU8Result, decodeVecU8, decodeUIntList, decodeBytesList,
    decodeBytes, decodeHeader, hp, explicitHeader, Except.mapError, Except.bind, Bind.bind,
    Except.map, heapByteResult, DecodeError.code, RlpError.code]

theorem heapVecU8_81 [RlpHeapPlaced] (h : HeapContext)
    (second : UInt8) (tail initial : List UInt8) :
    let prog := heapPC12.rebase heapPl12.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "rlp_decode_vec_u8")
      (alloyRlpHeapMultiLib.withCodeLoaded heapMpl
        (heapCallSpec heapMpl h (decoderArgs (129 :: second :: tail)) (129 :: second :: tail) initial 1
          (decodeVecU8Result (129 :: second :: tail)))) := by
  dsimp only
  rw [heapVecU8_81_model]
  by_cases hp : second.toNat < 128
  · simp only [hp, ↓reduceIte]
    wp_entry
    have hu : second.toBitVec.toNat < 128 := hp
    have hsign : (BitVec.signExtend 32 second.toBitVec).getLsbD 31 = false := by bv_bits
    have hb : (129 :: second :: tail).length < 2^64 := by omega
    have hnz : BitVec.ofNat 64 (129 :: second :: tail).length ≠ 0#64 := by
      simp only [List.length_cons] at *; bv_arith
    have hrest : BitVec.ofNat 64 (129 :: second :: tail).length - 1#64 ≠ 0#64 := by
      simp only [List.length_cons] at *; bv_arith
    heap_error_start (129 :: second :: tail), 2
    simp only [List.map_cons, pointsToBytesRO_cons]
    wp_steps
    repeat' (wp_step; wp_steps)
    heap_error_finish 2
  · simp only [hp, ↓reduceIte]
    wp_entry
    have hu : second.toBitVec.toNat = second.toNat := rfl
    have hsign : (BitVec.signExtend 32 second.toBitVec).getLsbD 31 = true := by bv_bits
    have hb : (129 :: second :: tail).length < 2^64 := by omega
    have hnz : BitVec.ofNat 64 (129 :: second :: tail).length ≠ 0#64 := by
      simp only [List.length_cons] at *; bv_arith
    have hrest : BitVec.ofNat 64 (129 :: second :: tail).length - 1#64 ≠ 0#64 := by
      simp only [List.length_cons] at *; bv_arith
    heap_error_start (129 :: second :: tail), 8
    simp only [List.map_cons, pointsToBytesRO_cons]
    wp_steps
    repeat' (wp_step; wp_steps)
    heap_error_finish 8

theorem heapVecU8_shortList_truncated_model (first : UInt8) (tail : List UInt8)
    (hp : 192 ≤ first.toNat ∧ first.toNat ≤ 247)
    (hf : tail.length < first.toNat - 192) :
    decodeVecU8Result (first :: tail) = { error := 1 } := by
  have hn : ¬1 + (first.toNat - 192) ≤ tail.length + 1 := by omega
  simp [decodeVecU8Result, decodeVecU8, decodeUIntList, decodeBytesList,
    decodeBytes, decodeHeader, show ¬first.toNat < 128 by omega,
    show ¬first.toNat ≤ 183 by omega, hp, explicitHeader, hn,
    Except.mapError, Except.bind, Bind.bind, Except.map, heapByteResult, DecodeError.code, RlpError.code]

theorem heapVecU8_shortList_truncated [RlpHeapPlaced] (h : HeapContext)
    (first : UInt8) (tail initial : List UInt8)
    (hp : 192 ≤ first.toNat ∧ first.toNat ≤ 247)
    (hf : tail.length < first.toNat - 192) :
    let prog := heapPC12.rebase heapPl12.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "rlp_decode_vec_u8")
      (alloyRlpHeapMultiLib.withCodeLoaded heapMpl
        (heapCallSpec heapMpl h (decoderArgs (first :: tail)) (first :: tail) initial 1
          (decodeVecU8Result (first :: tail)))) := by
  dsimp only
  rw [heapVecU8_shortList_truncated_model first tail hp hf]
  wp_entry
  have hu : first.toNat < 256 := first.toBitVec.isLt
  have hv : first.toBitVec.toNat = first.toNat := rfl
  have hsign : (BitVec.signExtend 32 first.toBitVec).getLsbD 31 = true := by bv_bits
  have hb : (first :: tail).length < 2^64 := by omega
  have hnz : BitVec.ofNat 64 (first :: tail).length ≠ 0#64 := by
    simp only [List.length_cons] at *; bv_arith
  have hmask : BitVec.zeroExtend 64 (BitVec.signExtend 32 first.toBitVec) &&& 255#64 =
      BitVec.ofNat 64 first.toNat := by bv_bits
  have hcmp : (184#32).ule (BitVec.truncate 32 (BitVec.ofNat 64 first.toNat)) = true := by bv_arith
  have hlist : (200#32).ule (BitVec.truncate 32
      (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 first.toNat) + 8#32) &&& 255#64)) =
        true := by bv_bits
  have hsize : BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 first.toNat) + 64#32) &&&
      255#64 = BitVec.ofNat 64 (first.toNat - 192) := by bv_bits
  have hcompare : (BitVec.ofNat 64 (first.toNat - 192)).ule
      (BitVec.ofNat 64 (first :: tail).length - 1#64) = false := by
    simp only [List.length_cons] at *; bv_arith
  heap_error_start (first :: tail), 1
  simp only [List.map_cons, pointsToBytesRO_cons]
  wp_steps
  repeat' (wp_step; wp_steps)
  heap_error_finish 1

theorem heapVecU8_emptyList_model (tail : List UInt8) :
    decodeVecU8Result (192 :: tail) = { consumed := 1 } := by
  simp [decodeVecU8Result, decodeVecU8, decodeUIntList, decodeBytesList,
    decodeBytes, decodeHeader, explicitHeader, Except.mapError, Except.bind, Bind.bind,
    Except.map, heapByteResult, decodeUIntItems]

theorem heapVecU8_emptyList [RlpHeapPlaced] (h : HeapContext)
    (tail initial : List UInt8) :
    let prog := heapPC12.rebase heapPl12.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "rlp_decode_vec_u8")
      (alloyRlpHeapMultiLib.withCodeLoaded heapMpl
        (heapCallSpec heapMpl h (decoderArgs (192 :: tail)) (192 :: tail) initial 1
          (decodeVecU8Result (192 :: tail)))) := by
  dsimp only
  rw [heapVecU8_emptyList_model]
  wp_entry
  have hb : (192 :: tail).length < 2^64 := by omega
  have hnz : BitVec.ofNat 64 (192 :: tail).length ≠ 0#64 := by
    simp only [List.length_cons] at *; bv_arith
  have hge : (0#64).ule (BitVec.ofNat 64 (192 :: tail).length - 1#64) = true := by bv_arith
  heap_empty_start (192 :: tail), 1
  simp only [List.map_cons, pointsToBytesRO_cons]
  wp_steps
  repeat' (wp_step; wp_steps)
  wp_conv_pre =>
    simp only [show BitVec.zeroExtend 64 (BitVec.zeroExtend 32 (UInt8.toBitVec 192) + 64#32) &&&
      255#64 = 0#64 from by decide, BitVec.sub_zero,
      show ∀ n : BitVec 64, n - (n - 1#64) = 1#64 from by intro n; bv_arith]
  heap_empty_finish

def heapLongWidth (first : UInt8) : Nat :=
  first.toNat - (if 248 ≤ first.toNat then 247 else 183)

theorem heapLongWidth_bounds (first : UInt8)
    (hp : (184 ≤ first.toNat ∧ first.toNat ≤ 191) ∨ 248 ≤ first.toNat) :
    1 ≤ heapLongWidth first ∧ heapLongWidth first ≤ 8 := by
  have hb : first.toNat < 256 := first.toBitVec.isLt
  unfold heapLongWidth
  split <;> omega

theorem heapVecU8_long_truncated_model (first : UInt8) (tail : List UInt8)
    (hp : (184 ≤ first.toNat ∧ first.toNat ≤ 191) ∨ 248 ≤ first.toNat)
    (hf : tail.length < heapLongWidth first) :
    decodeVecU8Result (first :: tail) = { error := 1 } := by
  have hs : ¬first.toNat < 128 := by omega
  have hs' : ¬first.toNat ≤ 183 := by omega
  have hl : ¬(192 ≤ first.toNat ∧ first.toNat ≤ 247) := by omega
  have hn : min (heapLongWidth first) tail.length < heapLongWidth first := by
    rw [Nat.min_eq_right (by omega)]
    exact hf
  simp only [heapLongWidth] at hn
  simp [decodeVecU8Result, decodeVecU8, decodeUIntList, decodeBytesList,
    decodeBytes, decodeHeader, hs, hs', hl, hn, Except.mapError, Except.bind, Bind.bind,
    Except.map, heapByteResult, DecodeError.code, RlpError.code]

set_option hygiene false in
macro "heap_long_entry " first:ident tail:ident : tactic =>
  `(tactic| (
    have hu : ($first).toNat < 256 := ($first).toBitVec.isLt
    have hv : ($first).toBitVec.toNat = ($first).toNat := rfl
    have hsign : (BitVec.signExtend 32 ($first).toBitVec).getLsbD 31 = true := by bv_bits
    have hb : ($first :: $tail).length < 2^64 := by
      simp only [List.length_cons] at *; omega
    have hnz : BitVec.ofNat 64 ($first :: $tail).length ≠ 0#64 := by
      simp only [List.length_cons] at *; bv_arith
    have hmask : BitVec.zeroExtend 64 (BitVec.signExtend 32 ($first).toBitVec) &&& 255#64 =
        BitVec.ofNat 64 ($first).toNat := by bv_bits
    have hcmp : (184#32).ule (BitVec.truncate 32 (BitVec.ofNat 64 ($first).toNat)) = true := by bv_arith
    have hlist : (200#32).ule (BitVec.truncate 32
        (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 ($first).toNat) + 8#32) &&& 255#64)) =
          false := by bv_bits
    have hw := heapLongWidth_bounds $first hp
    have hwidth : BitVec.zeroExtend 64
        (BitVec.truncate 32 (BitVec.ofNat 64 ($first).toNat) -
          (if (BitVec.truncate 32 (BitVec.ofNat 64 ($first).toNat)).ule 247#32 = false
            then 4294967287#32 else 4294967223#32)) &&& 255#64 =
        BitVec.ofNat 64 (heapLongWidth $first) := by
      unfold heapLongWidth; split <;> bv_bits))

theorem heapVecU8_long_truncated [RlpHeapPlaced] (h : HeapContext)
    (first : UInt8) (tail initial : List UInt8)
    (hp : (184 ≤ first.toNat ∧ first.toNat ≤ 191) ∨ 248 ≤ first.toNat)
    (hf : tail.length < heapLongWidth first) :
    let prog := heapPC12.rebase heapPl12.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "rlp_decode_vec_u8")
      (alloyRlpHeapMultiLib.withCodeLoaded heapMpl
        (heapCallSpec heapMpl h (decoderArgs (first :: tail)) (first :: tail) initial 1
          (decodeVecU8Result (first :: tail)))) := by
  dsimp only
  rw [heapVecU8_long_truncated_model first tail hp hf]
  wp_entry
  heap_long_entry first tail
  have hcompare : (BitVec.ofNat 64 (heapLongWidth first)).ule
      (BitVec.ofNat 64 (first :: tail).length - 1#64) = false := by
    simp only [List.length_cons] at *; bv_arith
  heap_error_start (first :: tail), 1
  simp only [List.map_cons, pointsToBytesRO_cons]
  wp_steps
  repeat' (wp_step; wp_steps)
  heap_error_finish 1

theorem heapVecU8_long_zero_model (first : UInt8) (tail : List UInt8)
    (hp : (184 ≤ first.toNat ∧ first.toNat ≤ 191) ∨ 248 ≤ first.toNat)
    (hf : heapLongWidth first ≤ tail.length + 1) :
    decodeVecU8Result (first :: 0 :: tail) = { error := 3 } := by
  have hw := heapLongWidth_bounds first hp
  have hs : ¬first.toNat < 128 := by omega
  have hs' : ¬first.toNat ≤ 183 := by omega
  have hl : ¬(192 ≤ first.toNat ∧ first.toNat ≤ 247) := by omega
  have hn : ¬min (heapLongWidth first) (tail.length + 1) < heapLongWidth first := by omega
  have hz : (List.take (heapLongWidth first) (0 :: tail)).head? = some 0 := by
    cases hk : heapLongWidth first with
    | zero => omega
    | succ k => simp
  simp only [heapLongWidth] at hn hz
  simp [decodeVecU8Result, decodeVecU8, decodeUIntList, decodeBytesList,
    decodeBytes, decodeHeader, hs, hs', hl, hn, hz, Except.mapError, Except.bind, Bind.bind,
    Except.map, heapByteResult, DecodeError.code, RlpError.code]

theorem heapVecU8_long_zero [RlpHeapPlaced] (h : HeapContext)
    (first : UInt8) (tail initial : List UInt8)
    (hp : (184 ≤ first.toNat ∧ first.toNat ≤ 191) ∨ 248 ≤ first.toNat)
    (hf : heapLongWidth first ≤ tail.length + 1) :
    let prog := heapPC12.rebase heapPl12.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "rlp_decode_vec_u8")
      (alloyRlpHeapMultiLib.withCodeLoaded heapMpl
        (heapCallSpec heapMpl h (decoderArgs (first :: 0 :: tail)) (first :: 0 :: tail) initial 1
          (decodeVecU8Result (first :: 0 :: tail)))) := by
  dsimp only
  rw [heapVecU8_long_zero_model first tail hp hf]
  wp_entry
  let rest : List UInt8 := 0 :: tail
  have hrestlen : rest.length = tail.length + 1 := rfl
  heap_long_entry first rest
  have hcompare : (BitVec.ofNat 64 (heapLongWidth first)).ule
      (BitVec.ofNat 64 (first :: rest).length - 1#64) = true := by
    simp only [List.length_cons, rest] at *; bv_arith
  heap_error_start (first :: rest), 3
  simp only [rest, List.map_cons, pointsToBytesRO_cons]
  wp_steps
  repeat' (wp_step; wp_steps)
  heap_error_finish 3

theorem heapVecU8_childBoundary_model (tail : List UInt8) :
    decodeVecU8Result (193 :: 129 :: tail) = { error := 1 } := by
  simp [decodeVecU8Result, decodeVecU8, decodeUIntList, decodeBytesList,
    decodeBytes, decodeHeader, explicitHeader, Except.mapError, Except.bind, Bind.bind,
    Except.map, heapByteResult, decodeUIntItems, decodeUInt, DecodeError.code, RlpError.code]

theorem heapVecU8_childBoundary [RlpHeapPlaced] (h : HeapContext)
    (tail initial : List UInt8) :
    let prog := heapPC12.rebase heapPl12.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "rlp_decode_vec_u8")
      (alloyRlpHeapMultiLib.withCodeLoaded heapMpl
        (heapCallSpec heapMpl h (decoderArgs (193 :: 129 :: tail)) (193 :: 129 :: tail) initial 1
          (decodeVecU8Result (193 :: 129 :: tail)))) := by
  dsimp only
  rw [heapVecU8_childBoundary_model]
  wp_entry
  have hb : (193 :: 129 :: tail).length < 2^64 := by omega
  have hnz : BitVec.ofNat 64 (193 :: 129 :: tail).length ≠ 0#64 := by
    simp only [List.length_cons] at *; bv_arith
  have hge : (1#64).ule (BitVec.ofNat 64 (193 :: 129 :: tail).length - 1#64) = true := by
    simp only [List.length_cons] at *; bv_arith
  have hfb : U8Fallback [129] := by simp [U8Fallback]
  have hsize : BitVec.zeroExtend 64 (BitVec.zeroExtend 32 (UInt8.toBitVec 193) + 64#32) &&&
      255#64 = 1#64 := by decide
  have hcall : heapPl12.base + 460#64 +
      (heapPl12.ρ "alloy_rlp::decode::decode_integer_slow::<1>" - heapPl12.base - 460#64) =
        heapPl0.base := by
    have ha : heapPl12.ρ "alloy_rlp::decode::decode_integer_slow::<1>" = heapPl0.base :=
      heapU8Slow_address 12
    rw [ha]; bv_lin
  heap_error_start (193 :: 129 :: tail), 1
  simp only [List.map_cons, pointsToBytesRO_cons]
  wp_cut_codeLoaded
  wp_steps
  repeat' (wp_step; wp_steps)
  apply SepWP.done
  · wp_norm_lhs
  · wp_norm_lhs
  intro hcl_m
  have hin : inputBytes (a.input + 1#64) [129] =
      ((a.input + 1#64) ↦₈ᵣ UInt8.toBitVec 129) := by
    simp [inputBytes, pointsToBytesRO_cons]
  wp_conv_pre => rw [← hin, memRegion_split (a.sp - 88#64) 16 8 (by decide)]
  have h_pre : (a.input + 1#64).toNat + [129].length ≤ 18446744073709551616 := by
    have hi := (a.input + 1#64).isLt
    simp only [List.length_cons, List.length_nil]
    omega
  wp_call (heapU8Slow_cross (heapPurePC12.rebase heapPl12.base (fun _ => none))
      (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _) [129])
    (a.input + 1#64, a.sp - 104#64, a.sp - 88#64)
  rcases (show MallocngProcPreserved _ sf from by assumption) with
    ⟨hfs, htr, htp, hstart, horacle, hsym, hsig⟩
  simp only [wp_norm] at hfs htr htp hstart horacle hsym hsig
  wp_steps
  repeat' (wp_step; wp_steps)
  heap_error_finish 1

end CaseStudies.AlloyRlp.Proofs
