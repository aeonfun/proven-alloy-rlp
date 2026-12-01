module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawPlaced
public import CaseStudies.AlloyRlp.Proofs.HeaderRawPure

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 12000000
set_option Elab.async false

set_option hygiene false in
macro "raw_args " bytes:term : tactic =>
  `(tactic| (
    have hargs : ∀ rv ∈ decoderArgs $bytes a, s0.readReg64 rv.1 = rv.2 := by assumption
    have hx0 := hargs (.x0, a.input) (by simp [decoderArgs])
    have hx1 := hargs (.x1, BitVec.ofNat 64 (List.length $bytes)) (by simp [decoderArgs])
    have hx2 := hargs (.x2, a.output) (by simp [decoderArgs])
    have hdomain : tierCBorrowDomain a.input (List.length $bytes) 1 := by assumption
    obtain ⟨hinput, halign, hbound, hrange⟩ := hdomain))

set_option hygiene false in
macro "raw_memory" : tactic =>
  `(tactic| (
    have hlen : initial.length = 56 := by assumption
    have hmem : pointsToBytes a.output (initial.map UInt8.toBitVec) ⊢ memRegion a.output 56 := by
      simpa only [List.length_map, hlen] using
        pointsToBytes_entails_memRegion a.output (initial.map UInt8.toBitVec)
    refine SepWP.weaken_pre (sepConj_mono_right (sepConj_mono_left hmem)) ?_
    simp only [heapScratchBytes, inputBytes, List.map_nil, pointsToBytesRO_nil, emp_sepConj]
    wp_conv_pre =>
      rw [memRegion_split a.output 8 48 (by decide),
        memRegion_split (a.output + 8#64) 8 40 (by decide),
        memRegion_split (a.output + 8#64 + 8#64) 8 32 (by decide),
        memRegion_split (a.output + 8#64 + 8#64 + 8#64) 8 24 (by decide),
        memRegion_split (a.output + 8#64 + 8#64 + 8#64 + 8#64) 8 16 (by decide),
        memRegion_split (a.output + 8#64 + 8#64 + 8#64 + 8#64 + 8#64) 8 8 (by decide)]
    simp only [memRegion_eight, sepExists_sepConj_left, sepExists_sepConj_right]
    repeat' (apply SepWP.exists_elim; intro)))

set_option hygiene false in
macro "raw_stack_finish" : tactic =>
  `(tactic| (
    rw [memRegion_split_sub a.sp 8192 8096 96,
      memRegion_split_sub a.sp 96 8 88, memRegion_split_sub a.sp 88 8 80,
      memRegion_split_sub a.sp 80 8 72, memRegion_split_sub a.sp 72 8 64,
      memRegion_split_sub a.sp 64 8 56, memRegion_split_sub a.sp 56 8 48,
      memRegion_split_sub a.sp 48 8 40, memRegion_split_sub a.sp 40 8 32,
      memRegion_split_sub a.sp 32 8 24, memRegion_split_sub a.sp 24 8 16,
      memRegion_split_sub a.sp 16 8 8]
    wp_done))

set_option hygiene false in
macro "raw_start " bytes:term "," result:term : tactic =>
  `(tactic| (
    refine raw_pure_lift h rawMpl a $bytes initial $result
      (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _) ?_
    change SepWP (rawPurePC16.rebase rawPl16.base (fun _ => none)) _ _ _ _
    raw_memory
    simp only [List.map_cons, pointsToBytesRO_cons]))

set_option hygiene false in
macro "raw_finish " result:term : tactic =>
  `(tactic| (
    unfold rawPurePost rawFrame MallocngProcPreserved
    simp only [raw_output_kind_zero, raw_record_words,
      bigEndian, List.foldl_cons, List.foldl_nil, Nat.mul_zero, Nat.zero_add]
    simp only [inputBytes, List.append_cons, List.nil_append, List.map_cons, pointsToBytesRO_cons,
      List.map_nil, pointsToBytesRO_nil, emp_sepConj]
    raw_stack_finish))

set_option hygiene false in
macro "raw_shortString_entry " first:ident tail:ident : tactic =>
  `(tactic| (
    have hu : ($first).toNat < 256 := ($first).toBitVec.isLt
    have hv : ($first).toBitVec.toNat = ($first).toNat := rfl
    have hsign : (BitVec.signExtend 32 ($first).toBitVec).getLsbD 31 = true := by bv_bits
    have hlenpos : 0 < ($first :: $tail).length := by simp
    have hb : ($first :: $tail).length < 2^64 := by omega
    have hnz : BitVec.ofNat 64 ($first :: $tail).length ≠ 0#64 := by bv_arith
    have hmask : BitVec.zeroExtend 64 (BitVec.signExtend 32 ($first).toBitVec) &&& 255#64 =
        BitVec.ofNat 64 ($first).toNat := by bv_bits
    have hsize : BitVec.ofNat 64 ($first).toNat &&& 127#64 =
        BitVec.ofNat 64 (($first).toNat - 128) := by bv_bits
    have hcmp : (184#32).ule (BitVec.truncate 32 (BitVec.ofNat 64 ($first).toNat)) = false := by bv_arith
    have hneone : BitVec.truncate 32 (BitVec.ofNat 64 (($first).toNat - 128)) ≠ 1#32 := by bv_arith))

theorem raw_empty_placed [RlpRawPlaced] (h : HeapContext) (initial : List UInt8) :
    let prog := rawPC16.rebase rawPl16.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "rlp_header_decode_raw")
      (alloyRlpTierCHeapMultiLib.withCodeLoaded rawMpl
        (rawSpec rawMpl h [] initial (decodeRawResult []))) := by
  dsimp only
  rw [raw_empty]
  wp_entry
  have hargs : ∀ rv ∈ decoderArgs [] a, s0.readReg64 rv.1 = rv.2 := by assumption
  have hx1 := hargs (.x1, 0#64) (by simp [decoderArgs])
  have hx2 := hargs (.x2, a.output) (by simp [decoderArgs])
  refine raw_pure_lift h rawMpl a [] initial { error := 1 }
    (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _) ?_
  change SepWP (rawPurePC16.rebase rawPl16.base (fun _ => none)) _ _ _ _
  raw_memory
  wp_steps
  repeat' (wp_step; wp_steps)
  unfold rawPurePost rawFrame MallocngProcPreserved
  simp only [raw_output_noalloc h _ a.output { error := 1 } (by decide), raw_record_words]
  simp only [inputBytes, List.map_nil, pointsToBytesRO_nil, emp_sepConj]
  raw_stack_finish

theorem raw_literal_placed [RlpRawPlaced] (h : HeapContext)
    (first : UInt8) (tail initial : List UInt8) (hp : first.toNat < 128) :
    let prog := rawPC16.rebase rawPl16.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "rlp_header_decode_raw")
      (alloyRlpTierCHeapMultiLib.withCodeLoaded rawMpl
        (rawSpec rawMpl h (first :: tail) initial (decodeRawResult (first :: tail)))) := by
  dsimp only
  rw [raw_literal first tail hp]
  wp_entry
  have hargs : ∀ rv ∈ decoderArgs (first :: tail) a,
      s0.readReg64 rv.1 = rv.2 := by assumption
  have hx0 := hargs (.x0, a.input) (by simp [decoderArgs])
  have hx1 := hargs (.x1, BitVec.ofNat 64 (first :: tail).length) (by simp [decoderArgs])
  have hx2 := hargs (.x2, a.output) (by simp [decoderArgs])
  have hdomain : tierCBorrowDomain a.input (first :: tail).length 1 := by assumption
  obtain ⟨hinput, halign, hbound, hrange⟩ := hdomain
  have hu : first.toBitVec.toNat < 128 := hp
  have hsign : (BitVec.signExtend 32 first.toBitVec).getLsbD 31 = false := by bv_bits
  have hnz : BitVec.ofNat 64 (first :: tail).length ≠ 0#64 := by
    have hlenpos : 0 < (first :: tail).length := by simp
    bv_arith
  refine raw_pure_lift h rawMpl a (first :: tail) initial { length := 1, consumed := 1 }
    (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _) ?_
  change SepWP (rawPurePC16.rebase rawPl16.base (fun _ => none)) _ _ _ _
  raw_memory
  simp only [List.map_cons, pointsToBytesRO_cons]
  wp_steps
  repeat' (wp_step; wp_steps)
  unfold rawPurePost rawFrame MallocngProcPreserved
  simp only [raw_output_noalloc h _ a.output
    { length := 1, consumed := 1 } (by decide), raw_record_words]
  simp only [inputBytes, List.map_cons, pointsToBytesRO_cons]
  raw_stack_finish

theorem raw_shortString_model (first : UInt8) (tail : List UInt8)
    (hp : 128 ≤ first.toNat ∧ first.toNat ≤ 183) (hne : first.toNat ≠ 129) :
    decodeRawResult (first :: tail) =
      if first.toNat - 128 ≤ tail.length then
        { offset := 1, length := first.toNat - 128, consumed := 1 + (first.toNat - 128) }
      else { error := 1 } := by
  have hs : ¬first.toNat < 128 := by omega
  have hf : first.toNat - 128 ≠ 1 := by omega
  by_cases hfit : first.toNat - 128 ≤ tail.length
  all_goals simp [decodeRawResult, decodeRaw, decodeHeader, explicitHeader, hs, hp.2,
    hf, hfit, show (1 + (first.toNat - 128) ≤ tail.length + 1) ↔
      first.toNat - 128 ≤ tail.length by omega,
    Except.mapError, Except.bind, Bind.bind, DecodeError.code, RlpError.code,
    List.length_take, Nat.min_def]

theorem raw_shortString_placed [RlpRawPlaced] (h : HeapContext)
    (first : UInt8) (tail initial : List UInt8)
    (hp : 128 ≤ first.toNat ∧ first.toNat ≤ 183) (hne : first.toNat ≠ 129) :
    let prog := rawPC16.rebase rawPl16.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "rlp_header_decode_raw")
      (alloyRlpTierCHeapMultiLib.withCodeLoaded rawMpl
        (rawSpec rawMpl h (first :: tail) initial (decodeRawResult (first :: tail)))) := by
  dsimp only
  rw [raw_shortString_model first tail hp hne]
  by_cases hfit : first.toNat - 128 ≤ tail.length
  · simp only [hfit, ↓reduceIte]
    wp_entry
    raw_args (first :: tail)
    raw_shortString_entry first tail
    have hcompare : (BitVec.ofNat 64 (first.toNat - 128)).ule
        (BitVec.ofNat 64 (first :: tail).length - 1#64) = true := by
      simp only [List.length_cons] at *; bv_arith
    raw_start (first :: tail),
      { offset := 1, length := first.toNat - 128, consumed := 1 + (first.toNat - 128) }
    wp_steps
    repeat' (wp_step; wp_steps)
    raw_finish { offset := 1, length := first.toNat - 128, consumed := 1 + (first.toNat - 128) }
  · simp only [hfit, ↓reduceIte]
    wp_entry
    raw_args (first :: tail)
    raw_shortString_entry first tail
    have hcompare : (BitVec.ofNat 64 (first.toNat - 128)).ule
        (BitVec.ofNat 64 (first :: tail).length - 1#64) = false := by
      simp only [List.length_cons] at *; bv_arith
    raw_start (first :: tail), { error := 1 }
    wp_steps
    repeat' (wp_step; wp_steps)
    raw_finish { error := 1 }

theorem raw_81_empty_placed [RlpRawPlaced] (h : HeapContext) (initial : List UInt8) :
    let prog := rawPC16.rebase rawPl16.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "rlp_header_decode_raw")
      (alloyRlpTierCHeapMultiLib.withCodeLoaded rawMpl
        (rawSpec rawMpl h [129] initial (decodeRawResult [129]))) := by
  dsimp only
  have hm : decodeRawResult [129] = { error := 1 } := by decide
  rw [hm]
  wp_entry
  raw_args [129]
  raw_start [129], { error := 1 }
  simp only [List.map_nil, pointsToBytesRO_nil, sepConj_emp]
  wp_steps
  repeat' (wp_step; wp_steps)
  raw_finish { error := 1 }

theorem raw_81_model (second : UInt8) (tail : List UInt8) :
    decodeRawResult (129 :: second :: tail) =
      if second.toNat < 128 then { error := 2 }
      else { offset := 1, length := 1, consumed := 2 } := by
  by_cases hp : second.toNat < 128
  all_goals simp [decodeRawResult, decodeRaw, decodeHeader, hp, explicitHeader,
    Except.mapError, Except.bind, Bind.bind, DecodeError.code, RlpError.code]

theorem raw_81_placed [RlpRawPlaced] (h : HeapContext)
    (second : UInt8) (tail initial : List UInt8) :
    let prog := rawPC16.rebase rawPl16.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "rlp_header_decode_raw")
      (alloyRlpTierCHeapMultiLib.withCodeLoaded rawMpl
        (rawSpec rawMpl h (129 :: second :: tail) initial
          (decodeRawResult (129 :: second :: tail)))) := by
  dsimp only
  rw [raw_81_model]
  by_cases hp : second.toNat < 128
  · simp only [hp, ↓reduceIte]
    wp_entry
    raw_args (129 :: second :: tail)
    have hu : second.toBitVec.toNat < 128 := hp
    have hsign : (BitVec.signExtend 32 second.toBitVec).getLsbD 31 = false := by bv_bits
    have hb : (129 :: second :: tail).length < 2^64 := by omega
    have hnz : BitVec.ofNat 64 (129 :: second :: tail).length ≠ 0#64 := by
      simp only [List.length_cons] at *; bv_arith
    have hrest : BitVec.ofNat 64 (129 :: second :: tail).length - 1#64 ≠ 0#64 := by
      simp only [List.length_cons] at *; bv_arith
    raw_start (129 :: second :: tail), { error := 2 }
    wp_steps
    repeat' (wp_step; wp_steps)
    raw_finish { error := 2 }
  · simp only [hp, ↓reduceIte]
    wp_entry
    raw_args (129 :: second :: tail)
    have hu : second.toBitVec.toNat = second.toNat := rfl
    have hsign : (BitVec.signExtend 32 second.toBitVec).getLsbD 31 = true := by bv_bits
    have hb : (129 :: second :: tail).length < 2^64 := by omega
    have hnz : BitVec.ofNat 64 (129 :: second :: tail).length ≠ 0#64 := by
      simp only [List.length_cons] at *; bv_arith
    have hrest : BitVec.ofNat 64 (129 :: second :: tail).length - 1#64 ≠ 0#64 := by
      simp only [List.length_cons] at *; bv_arith
    raw_start (129 :: second :: tail), { offset := 1, length := 1, consumed := 2 }
    wp_steps
    repeat' (wp_step; wp_steps)
    raw_finish { offset := 1, length := 1, consumed := 2 }

end CaseStudies.AlloyRlp.Proofs.Raw
