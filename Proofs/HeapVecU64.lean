module

public import CaseStudies.AlloyRlp.Proofs.HeapVecU64Placed
public import CaseStudies.AlloyRlp.Proofs.HeapModel

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

set_option hygiene false in
macro "heap64_noalloc_memory" : tactic =>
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
macro "heap64_error_start " bytes:term "," code:term : tactic =>
  `(tactic| (
    have hargs : ∀ rv ∈ decoderArgs $bytes a, s0.readReg64 rv.1 = rv.2 := by assumption
    have hx0 := hargs (.x0, a.input) (by simp [decoderArgs])
    have hx1 := hargs (.x1, BitVec.ofNat 64 (List.length $bytes)) (by simp [decoderArgs])
    have hx2 := hargs (.x2, a.output) (by simp [decoderArgs])
    refine SepWP.mono (oom := fun _ => ⌜False⌝) ?_ (fun _ _ _ _ hp => hp)
    change SepWP _ _ _ _ (fun sf Q =>
      (sf.mem ⊨ Q ∗ R →
        sf.mem ⊨ (heapCallSpec heapMpl h (decoderArgs $bytes) $bytes initial 8
          { error := $code }).post a s0 sf ∗ R) ∧
        sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf)
    refine heap_pure_error_lift h heapMpl a $bytes initial 8 $code (by decide)
      (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _) ?_
    change SepWP (heapPurePC11.rebase heapPl11.base (fun _ => none)) _ _ _ _
    heap64_noalloc_memory))

set_option hygiene false in
macro "heap64_empty_start " bytes:term "," consumed:term : tactic =>
  `(tactic| (
    have hargs : ∀ rv ∈ decoderArgs $bytes a, s0.readReg64 rv.1 = rv.2 := by assumption
    have hx0 := hargs (.x0, a.input) (by simp [decoderArgs])
    have hx1 := hargs (.x1, BitVec.ofNat 64 (List.length $bytes)) (by simp [decoderArgs])
    have hx2 := hargs (.x2, a.output) (by simp [decoderArgs])
    refine SepWP.mono (oom := fun _ => ⌜False⌝) ?_ (fun _ _ _ _ hp => hp)
    change SepWP _ _ _ _ (fun sf Q =>
      (sf.mem ⊨ Q ∗ R →
        sf.mem ⊨ (heapCallSpec heapMpl h (decoderArgs $bytes) $bytes initial 8
          { consumed := $consumed }).post a s0 sf ∗ R) ∧
        sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf)
    refine heap_pure_empty_lift h heapMpl a $bytes initial 8 $consumed (by decide)
      (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _) ?_
    change SepWP (heapPurePC11.rebase heapPl11.base (fun _ => none)) _ _ _ _
    heap64_noalloc_memory))

set_option hygiene false in
macro "heap64_stack_finish" : tactic =>
  `(tactic| (
    rw [memRegion_split_sub a.sp 8192 8048 144,
      memRegion_split_sub a.sp 144 8 136, memRegion_split_sub a.sp 136 8 128,
      memRegion_split_sub a.sp 128 8 120, memRegion_split_sub a.sp 120 8 112,
      memRegion_split_sub a.sp 112 8 104, memRegion_split_sub a.sp 104 40 64,
      memRegion_split_sub a.sp 64 8 56, memRegion_split_sub a.sp 56 8 48,
      memRegion_split_sub a.sp 48 8 40, memRegion_split_sub a.sp 40 8 32,
      memRegion_split_sub a.sp 32 8 24, memRegion_split_sub a.sp 24 8 16,
      memRegion_split_sub a.sp 16 8 8]
    wp_done))

set_option hygiene false in
macro "heap64_error_finish " code:term : tactic =>
  `(tactic| (
    unfold heapPureErrorPost heapErrorFrame MallocngProcPreserved
    rw [heap_record_error _ $code (by decide), heap_data]
    simp only [inputBytes, List.map_cons, pointsToBytesRO_cons,
      List.map_nil, pointsToBytesRO_nil, emp_sepConj]
    heap64_stack_finish))

set_option hygiene false in
macro "heap64_empty_finish" : tactic =>
  `(tactic| (
    unfold heapPureEmptyPost heapEmptyFrame MallocngProcPreserved
    rw [heap_record_empty, heap_data]
    simp only [inputBytes, List.map_cons, pointsToBytesRO_cons,
      List.map_nil, pointsToBytesRO_nil, emp_sepConj]
    heap64_stack_finish))

theorem heapVecU64_empty [RlpHeapPlaced] (h : HeapContext) (initial : List UInt8) :
    let prog := heapPC11.rebase heapPl11.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "rlp_decode_vec_u64")
      (alloyRlpHeapMultiLib.withCodeLoaded heapMpl
        (heapCallSpec heapMpl h (decoderArgs []) [] initial 8 (decodeVecU64Result []))) := by
  dsimp only
  wp_entry
  have hargs : ∀ rv ∈ decoderArgs [] a, s0.readReg64 rv.1 = rv.2 := by assumption
  have hx1 := hargs (.x1, 0#64) (by simp [decoderArgs])
  have hx2 := hargs (.x2, a.output) (by simp [decoderArgs])
  have hlen : initial.length = 40 := by assumption
  refine SepWP.mono (oom := fun _ => ⌜False⌝) ?_ (fun _ _ _ _ hp => hp)
  change SepWP _ _ _ _ (fun sf Q =>
    (sf.mem ⊨ Q ∗ R →
      sf.mem ⊨ (heapCallSpec heapMpl h (decoderArgs []) [] initial 8
        { error := 1 }).post a s0 sf ∗ R) ∧
      sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf)
  refine heap_pure_error_lift h heapMpl a [] initial 8 1 (by decide)
    (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _) ?_
  change SepWP (heapPurePC11.rebase heapPl11.base (fun _ => none)) _ _ _ _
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
  rw [memRegion_split_sub a.sp 8192 8048 144,
      memRegion_split_sub a.sp 144 8 136, memRegion_split_sub a.sp 136 8 128,
    memRegion_split_sub a.sp 128 8 120, memRegion_split_sub a.sp 120 8 112,
    memRegion_split_sub a.sp 112 8 104, memRegion_split_sub a.sp 104 40 64,
    memRegion_split_sub a.sp 64 8 56, memRegion_split_sub a.sp 56 8 48,
    memRegion_split_sub a.sp 48 8 40, memRegion_split_sub a.sp 40 8 32,
    memRegion_split_sub a.sp 32 8 24, memRegion_split_sub a.sp 24 8 16,
    memRegion_split_sub a.sp 16 8 8]
  wp_done

theorem heapVecU64_literal_model (first : UInt8) (tail : List UInt8)
    (hp : first.toNat < 128) :
    decodeVecU64Result (first :: tail) = { error := 8 } := by
  simp [decodeVecU64Result, decodeVecU64, decodeUIntList, decodeBytesList,
    decodeBytes, decodeHeader, hp, Except.mapError, Except.bind, Bind.bind,
    Except.map, heapWordResult, DecodeError.code]

theorem heapVecU64_literal [RlpHeapPlaced] (h : HeapContext)
    (first : UInt8) (tail initial : List UInt8) (hp : first.toNat < 128) :
    let prog := heapPC11.rebase heapPl11.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "rlp_decode_vec_u64")
      (alloyRlpHeapMultiLib.withCodeLoaded heapMpl
        (heapCallSpec heapMpl h (decoderArgs (first :: tail)) (first :: tail) initial 8
          (decodeVecU64Result (first :: tail)))) := by
  dsimp only
  rw [heapVecU64_literal_model first tail hp]
  wp_entry
  have hu : first.toBitVec.toNat < 128 := hp
  have hsign : (BitVec.signExtend 32 first.toBitVec).getLsbD 31 = false := by bv_bits
  have hlenpos : 0 < (first :: tail).length := by simp
  have hbound : (first :: tail).length < 2^64 := by omega
  have hnz : BitVec.ofNat 64 (first :: tail).length ≠ 0#64 := by bv_arith
  heap64_error_start (first :: tail), 8
  simp only [List.map_cons, pointsToBytesRO_cons]
  wp_steps
  repeat' (wp_step; wp_steps)
  heap64_error_finish 8

theorem heapVecU64_shortString_model (first : UInt8) (tail : List UInt8)
    (hp : 128 ≤ first.toNat ∧ first.toNat ≤ 183) (hne : first.toNat ≠ 129) :
    decodeVecU64Result (first :: tail) =
      { error := if first.toNat - 128 ≤ tail.length then 8 else 1 } := by
  have hsize : first.toNat - 128 ≠ 1 := by omega
  by_cases hf : first.toNat - 128 ≤ tail.length
  all_goals simp [decodeVecU64Result, decodeVecU64, decodeUIntList, decodeBytesList,
    decodeBytes, decodeHeader, show ¬first.toNat < 128 by omega, hp.2, hsize,
    explicitHeader, show (1 + (first.toNat - 128) ≤ tail.length + 1) ↔
      first.toNat - 128 ≤ tail.length by omega,
    hf, Except.mapError, Except.bind, Bind.bind, Except.map, heapWordResult,
    DecodeError.code, RlpError.code]

set_option hygiene false in
macro "heap64_shortString_entry " first:ident tail:ident : tactic =>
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

theorem heapVecU64_shortString [RlpHeapPlaced] (h : HeapContext)
    (first : UInt8) (tail initial : List UInt8)
    (hp : 128 ≤ first.toNat ∧ first.toNat ≤ 183) (hne : first.toNat ≠ 129) :
    let prog := heapPC11.rebase heapPl11.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "rlp_decode_vec_u64")
      (alloyRlpHeapMultiLib.withCodeLoaded heapMpl
        (heapCallSpec heapMpl h (decoderArgs (first :: tail)) (first :: tail) initial 8
          (decodeVecU64Result (first :: tail)))) := by
  dsimp only
  rw [heapVecU64_shortString_model first tail hp hne]
  by_cases hfit : first.toNat - 128 ≤ tail.length
  · simp only [hfit, ↓reduceIte]
    wp_entry
    heap64_shortString_entry first tail
    have hcompare : (BitVec.ofNat 64 (first.toNat - 128)).ule
        (BitVec.ofNat 64 (first :: tail).length - 1#64) = true := by
      simp only [List.length_cons] at *; bv_arith
    heap64_error_start (first :: tail), 8
    simp only [List.map_cons, pointsToBytesRO_cons]
    wp_steps
    repeat' (wp_step; wp_steps)
    heap64_error_finish 8
  · simp only [hfit, ↓reduceIte]
    wp_entry
    heap64_shortString_entry first tail
    have hcompare : (BitVec.ofNat 64 (first.toNat - 128)).ule
        (BitVec.ofNat 64 (first :: tail).length - 1#64) = false := by
      simp only [List.length_cons] at *; bv_arith
    heap64_error_start (first :: tail), 1
    simp only [List.map_cons, pointsToBytesRO_cons]
    wp_steps
    repeat' (wp_step; wp_steps)
    heap64_error_finish 1

theorem heapVecU64_81_empty [RlpHeapPlaced] (h : HeapContext) (initial : List UInt8) :
    let prog := heapPC11.rebase heapPl11.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "rlp_decode_vec_u64")
      (alloyRlpHeapMultiLib.withCodeLoaded heapMpl
        (heapCallSpec heapMpl h (decoderArgs [129]) [129] initial 8
          (decodeVecU64Result [129]))) := by
  dsimp only
  have hm : decodeVecU64Result [129] = { error := 1 } := by decide
  rw [hm]
  wp_entry
  heap64_error_start [129], 1
  simp only [List.map_cons, pointsToBytesRO_cons, List.map_nil, pointsToBytesRO_nil,
    sepConj_emp]
  wp_steps
  repeat' (wp_step; wp_steps)
  heap64_error_finish 1

theorem heapVecU64_81_model (second : UInt8) (tail : List UInt8) :
    decodeVecU64Result (129 :: second :: tail) =
      { error := if second.toNat < 128 then 2 else 8 } := by
  by_cases hp : second.toNat < 128
  all_goals simp [decodeVecU64Result, decodeVecU64, decodeUIntList, decodeBytesList,
    decodeBytes, decodeHeader, hp, explicitHeader, Except.mapError, Except.bind, Bind.bind,
    Except.map, heapWordResult, DecodeError.code, RlpError.code]

theorem heapVecU64_81 [RlpHeapPlaced] (h : HeapContext)
    (second : UInt8) (tail initial : List UInt8) :
    let prog := heapPC11.rebase heapPl11.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "rlp_decode_vec_u64")
      (alloyRlpHeapMultiLib.withCodeLoaded heapMpl
        (heapCallSpec heapMpl h (decoderArgs (129 :: second :: tail)) (129 :: second :: tail) initial 8
          (decodeVecU64Result (129 :: second :: tail)))) := by
  dsimp only
  rw [heapVecU64_81_model]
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
    heap64_error_start (129 :: second :: tail), 2
    simp only [List.map_cons, pointsToBytesRO_cons]
    wp_steps
    repeat' (wp_step; wp_steps)
    heap64_error_finish 2
  · simp only [hp, ↓reduceIte]
    wp_entry
    have hu : second.toBitVec.toNat = second.toNat := rfl
    have hsign : (BitVec.signExtend 32 second.toBitVec).getLsbD 31 = true := by bv_bits
    have hb : (129 :: second :: tail).length < 2^64 := by omega
    have hnz : BitVec.ofNat 64 (129 :: second :: tail).length ≠ 0#64 := by
      simp only [List.length_cons] at *; bv_arith
    have hrest : BitVec.ofNat 64 (129 :: second :: tail).length - 1#64 ≠ 0#64 := by
      simp only [List.length_cons] at *; bv_arith
    heap64_error_start (129 :: second :: tail), 8
    simp only [List.map_cons, pointsToBytesRO_cons]
    wp_steps
    repeat' (wp_step; wp_steps)
    heap64_error_finish 8

theorem heapVecU64_shortList_truncated_model (first : UInt8) (tail : List UInt8)
    (hp : 192 ≤ first.toNat ∧ first.toNat ≤ 247)
    (hf : tail.length < first.toNat - 192) :
    decodeVecU64Result (first :: tail) = { error := 1 } := by
  have hn : ¬1 + (first.toNat - 192) ≤ tail.length + 1 := by omega
  simp [decodeVecU64Result, decodeVecU64, decodeUIntList, decodeBytesList,
    decodeBytes, decodeHeader, show ¬first.toNat < 128 by omega,
    show ¬first.toNat ≤ 183 by omega, hp, explicitHeader, hn,
    Except.mapError, Except.bind, Bind.bind, Except.map, heapWordResult, DecodeError.code, RlpError.code]

theorem heapVecU64_shortList_truncated [RlpHeapPlaced] (h : HeapContext)
    (first : UInt8) (tail initial : List UInt8)
    (hp : 192 ≤ first.toNat ∧ first.toNat ≤ 247)
    (hf : tail.length < first.toNat - 192) :
    let prog := heapPC11.rebase heapPl11.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "rlp_decode_vec_u64")
      (alloyRlpHeapMultiLib.withCodeLoaded heapMpl
        (heapCallSpec heapMpl h (decoderArgs (first :: tail)) (first :: tail) initial 8
          (decodeVecU64Result (first :: tail)))) := by
  dsimp only
  rw [heapVecU64_shortList_truncated_model first tail hp hf]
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
  heap64_error_start (first :: tail), 1
  simp only [List.map_cons, pointsToBytesRO_cons]
  wp_steps
  repeat' (wp_step; wp_steps)
  heap64_error_finish 1

theorem heapVecU64_emptyList_model (tail : List UInt8) :
    decodeVecU64Result (192 :: tail) = { consumed := 1 } := by
  simp [decodeVecU64Result, decodeVecU64, decodeUIntList, decodeBytesList,
    decodeBytes, decodeHeader, explicitHeader, Except.mapError, Except.bind, Bind.bind,
    Except.map, heapWordResult, decodeUIntItems]

theorem heapVecU64_emptyList [RlpHeapPlaced] (h : HeapContext)
    (tail initial : List UInt8) :
    let prog := heapPC11.rebase heapPl11.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "rlp_decode_vec_u64")
      (alloyRlpHeapMultiLib.withCodeLoaded heapMpl
        (heapCallSpec heapMpl h (decoderArgs (192 :: tail)) (192 :: tail) initial 8
          (decodeVecU64Result (192 :: tail)))) := by
  dsimp only
  rw [heapVecU64_emptyList_model]
  wp_entry
  have hb : (192 :: tail).length < 2^64 := by omega
  have hnz : BitVec.ofNat 64 (192 :: tail).length ≠ 0#64 := by
    simp only [List.length_cons] at *; bv_arith
  have hge : (0#64).ule (BitVec.ofNat 64 (192 :: tail).length - 1#64) = true := by bv_arith
  heap64_empty_start (192 :: tail), 1
  simp only [List.map_cons, pointsToBytesRO_cons]
  wp_steps
  repeat' (wp_step; wp_steps)
  wp_conv_pre =>
    simp only [show BitVec.zeroExtend 64 (BitVec.zeroExtend 32 (UInt8.toBitVec 192) + 64#32) &&&
      255#64 = 0#64 from by decide, BitVec.sub_zero,
      show ∀ n : BitVec 64, n - (n - 1#64) = 1#64 from by intro n; bv_arith]
  heap64_empty_finish

def heap64LongWidth (first : UInt8) : Nat :=
  first.toNat - (if 248 ≤ first.toNat then 247 else 183)

theorem heap64LongWidth_bounds (first : UInt8)
    (hp : (184 ≤ first.toNat ∧ first.toNat ≤ 191) ∨ 248 ≤ first.toNat) :
    1 ≤ heap64LongWidth first ∧ heap64LongWidth first ≤ 8 := by
  have hb : first.toNat < 256 := first.toBitVec.isLt
  unfold heap64LongWidth
  split <;> omega

theorem heapVecU64_long_truncated_model (first : UInt8) (tail : List UInt8)
    (hp : (184 ≤ first.toNat ∧ first.toNat ≤ 191) ∨ 248 ≤ first.toNat)
    (hf : tail.length < heap64LongWidth first) :
    decodeVecU64Result (first :: tail) = { error := 1 } := by
  have hs : ¬first.toNat < 128 := by omega
  have hs' : ¬first.toNat ≤ 183 := by omega
  have hl : ¬(192 ≤ first.toNat ∧ first.toNat ≤ 247) := by omega
  have hn : min (heap64LongWidth first) tail.length < heap64LongWidth first := by
    rw [Nat.min_eq_right (by omega)]
    exact hf
  simp only [heap64LongWidth] at hn
  simp [decodeVecU64Result, decodeVecU64, decodeUIntList, decodeBytesList,
    decodeBytes, decodeHeader, hs, hs', hl, hn, Except.mapError, Except.bind, Bind.bind,
    Except.map, heapWordResult, DecodeError.code, RlpError.code]

set_option hygiene false in
macro "heap64_long_entry " first:ident tail:ident : tactic =>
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
    have hw := heap64LongWidth_bounds $first hp
    have hwidth : BitVec.zeroExtend 64
        (BitVec.truncate 32 (BitVec.ofNat 64 ($first).toNat) -
          (if (BitVec.truncate 32 (BitVec.ofNat 64 ($first).toNat)).ule 247#32 = false
            then 4294967287#32 else 4294967223#32)) &&& 255#64 =
        BitVec.ofNat 64 (heap64LongWidth $first) := by
      unfold heap64LongWidth; split <;> bv_bits))

theorem heapVecU64_long_truncated [RlpHeapPlaced] (h : HeapContext)
    (first : UInt8) (tail initial : List UInt8)
    (hp : (184 ≤ first.toNat ∧ first.toNat ≤ 191) ∨ 248 ≤ first.toNat)
    (hf : tail.length < heap64LongWidth first) :
    let prog := heapPC11.rebase heapPl11.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "rlp_decode_vec_u64")
      (alloyRlpHeapMultiLib.withCodeLoaded heapMpl
        (heapCallSpec heapMpl h (decoderArgs (first :: tail)) (first :: tail) initial 8
          (decodeVecU64Result (first :: tail)))) := by
  dsimp only
  rw [heapVecU64_long_truncated_model first tail hp hf]
  wp_entry
  heap64_long_entry first tail
  have hcompare : (BitVec.ofNat 64 (heap64LongWidth first)).ule
      (BitVec.ofNat 64 (first :: tail).length - 1#64) = false := by
    simp only [List.length_cons] at *; bv_arith
  heap64_error_start (first :: tail), 1
  simp only [List.map_cons, pointsToBytesRO_cons]
  wp_steps
  repeat' (wp_step; wp_steps)
  heap64_error_finish 1

theorem heapVecU64_long_zero_model (first : UInt8) (tail : List UInt8)
    (hp : (184 ≤ first.toNat ∧ first.toNat ≤ 191) ∨ 248 ≤ first.toNat)
    (hf : heap64LongWidth first ≤ tail.length + 1) :
    decodeVecU64Result (first :: 0 :: tail) = { error := 3 } := by
  have hw := heap64LongWidth_bounds first hp
  have hs : ¬first.toNat < 128 := by omega
  have hs' : ¬first.toNat ≤ 183 := by omega
  have hl : ¬(192 ≤ first.toNat ∧ first.toNat ≤ 247) := by omega
  have hn : ¬min (heap64LongWidth first) (tail.length + 1) < heap64LongWidth first := by omega
  have hz : (List.take (heap64LongWidth first) (0 :: tail)).head? = some 0 := by
    cases hk : heap64LongWidth first with
    | zero => omega
    | succ k => simp
  simp only [heap64LongWidth] at hn hz
  simp [decodeVecU64Result, decodeVecU64, decodeUIntList, decodeBytesList,
    decodeBytes, decodeHeader, hs, hs', hl, hn, hz, Except.mapError, Except.bind, Bind.bind,
    Except.map, heapWordResult, DecodeError.code, RlpError.code]

theorem heapVecU64_long_zero [RlpHeapPlaced] (h : HeapContext)
    (first : UInt8) (tail initial : List UInt8)
    (hp : (184 ≤ first.toNat ∧ first.toNat ≤ 191) ∨ 248 ≤ first.toNat)
    (hf : heap64LongWidth first ≤ tail.length + 1) :
    let prog := heapPC11.rebase heapPl11.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "rlp_decode_vec_u64")
      (alloyRlpHeapMultiLib.withCodeLoaded heapMpl
        (heapCallSpec heapMpl h (decoderArgs (first :: 0 :: tail)) (first :: 0 :: tail) initial 8
          (decodeVecU64Result (first :: 0 :: tail)))) := by
  dsimp only
  rw [heapVecU64_long_zero_model first tail hp hf]
  wp_entry
  let rest : List UInt8 := 0 :: tail
  have hrestlen : rest.length = tail.length + 1 := rfl
  heap64_long_entry first rest
  have hcompare : (BitVec.ofNat 64 (heap64LongWidth first)).ule
      (BitVec.ofNat 64 (first :: rest).length - 1#64) = true := by
    simp only [List.length_cons, rest] at *; bv_arith
  heap64_error_start (first :: rest), 3
  simp only [rest, List.map_cons, pointsToBytesRO_cons]
  wp_steps
  repeat' (wp_step; wp_steps)
  heap64_error_finish 3


end CaseStudies.AlloyRlp.Proofs
