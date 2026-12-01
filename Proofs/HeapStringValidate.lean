module

public import CaseStudies.AlloyRlp.Proofs.HeapStringHeader
public import CaseStudies.AlloyRlp.Proofs.HeapStringModel
public import CaseStudies.AlloyRlp.Proofs.Utf8Model

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng ProofLib.GenPlacedFetches

/-- The actual method's successful parse ABI. Validation can still reject the
payload; the cursor advances by the parsed object in either validation outcome. -/
def heapDecodeStrParsedSpec (mpl : MultiPlacement) (bytes : List UInt8) (off size : Nat) :
    Spec HeapStrCallMemory where
  pre := fun m s =>
    ⌜s.readReg64 .x0 = m.out ∧ s.readReg64 .x1 = m.cursor ∧ s.sp = m.sp ∧
      bytes.length < 2^64 ∧ 4096 ≤ m.sp.toNat⌝ ∗
    inputBytes m.buf bytes ∗ (m.cursor ↦₆₄ m.buf) ∗
    ((m.cursor + 8#64) ↦₆₄ BitVec.ofNat 64 bytes.length) ∗
    memRegion m.out 24 ∗ memRegion (m.sp - 4096#64) 4096 ∗
    pointsToBytesRO (mpl.ρ HeapUtf8.coreUtf8CharWidthSym) VerifiedLibraries.RustStd.corePlacedData1
  post := fun m s0 sf =>
    ⌜MallocngProcPreserved s0 sf⌝ ∗ inputBytes m.buf bytes ∗
    (m.cursor ↦₆₄ (m.buf + BitVec.ofNat 64 (off + size))) ∗
    ((m.cursor + 8#64) ↦₆₄ BitVec.ofNat 64 (bytes.length - (off + size))) ∗
    (if Utf8Valid ((bytes.drop off).take size) then
      (m.out ↦₆₄ (-1#64)) ∗ ((m.out + 8#64) ↦₆₄ (m.buf + BitVec.ofNat 64 off)) ∗
        ((m.out + 16#64) ↦₆₄ BitVec.ofNat 64 size)
    else (m.out ↦₆₄ 9#64) ∗ memRegion (m.out + 8#64) 16) ∗
    memRegion (m.sp - 4096#64) 4096 ∗
    pointsToBytesRO (mpl.ρ HeapUtf8.coreUtf8CharWidthSym) VerifiedLibraries.RustStd.corePlacedData1

@[simp, arm64_norm, wp_norm] theorem heapDecodeStr_utf8_address [RlpHeapPlaced] :
    heapPl6.ρ "core::str::converts::from_utf8" = HeapUtf8.fuPl1.base := by
  have hl : lookupBlockSym "core::str::converts::from_utf8" alloyRlpHeapMultiLib.blocks = some (64, 0) := by decide
  simp [heapPl6, HeapUtf8.fuPl1, MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, hl]

@[simp, arm64_norm, wp_norm] theorem heapDecodeStr_utf8_call [RlpHeapPlaced] :
    heapPl6.base + 64#64 + (heapPl6.ρ "core::str::converts::from_utf8" - heapPl6.base - 64#64) = HeapUtf8.fuPl1.base := by
  rw [heapDecodeStr_utf8_address]
  bv_lin

@[simp, arm64_norm, wp_norm] theorem heapDecodeStr_utf8_entry [RlpHeapPlaced] :
    alloyRlpHeapMultiLib.fnAddr heapMpl VerifiedLibraries.RustStd.coreFromUtf8Sym = HeapUtf8.fuPl1.base := by
  change heapMpl.base 64 + 0#64 = heapMpl.base 64
  bv_lin

/-- Split the method's real 32-byte temporary into the UTF-8 sret layout. -/
theorem heapDecodeStr_sret (sp : BitVec 64) :
    memRegion (sp - 64#64) 32 = ∃∗ b18 : BitVec 16, ∃∗ b20 : BitVec 32,
      memRegion (sp - 64#64) 8 ∗ memRegion (sp - 56#64) 18 ∗
      ((sp - 56#64 + 18#64) ↦₁₆ b18) ∗ ((sp - 56#64 + 20#64) ↦₃₂ b20) := by
  rw [memRegion_split (sp - 64#64) 8 24 (by decide),
    show sp - 64#64 + 8#64 = sp - 56#64 by bv_lin,
    memRegion_split (sp - 56#64) 18 6 (by decide),
    memRegion_split (sp - 56#64 + 18#64) 2 4 (by decide),
    show sp - 56#64 + 18#64 + 2#64 = sp - 56#64 + 20#64 by bv_lin,
    memRegion_two, memRegion_four]
  simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  apply Entails.antisymm
  · repeat' (apply Entails.sepExists_elim; intro)
    repeat' (apply Entails.sepExists_right)
    sep_entail
  · repeat' (apply Entails.sepExists_elim; intro)
    repeat' (apply Entails.sepExists_right)
    sep_entail

@[simp, arm64_norm, wp_norm] theorem heapSvcPC6_fnOff_0x0 (svc : State → State) [RlpHeapPlaced] :
    (heapSvcPC6 svc).fnOff "<alloy_rlp::header::Header>::decode_str" = 0 := heapPC6_fnOff_0x0


theorem heapDecodeStr_error_len_region (p : BitVec 64) (len : Option (BitVec 8)) :
    VerifiedLibraries.RustStd.utf8ErrorLenAt p len ⊢ memRegion p 2 := by
  cases len with
  | none =>
    simp only [VerifiedLibraries.RustStd.utf8ErrorLenAt, sepExists_sepConj_right]
    apply Entails.sepExists_elim; intro pad
    sep_entail
  | some len =>
    simp only [VerifiedLibraries.RustStd.utf8ErrorLenAt]
    sep_entail

theorem heapDecodeStr_error_sret (ret p : BitVec 64) (len : Nat)
    (b18 : BitVec 16) (b20 : BitVec 32) (e : VerifiedLibraries.RustStd.Utf8Error) :
    VerifiedLibraries.RustStd.fromUtf8SretPost ret p len b18 b20 (.error e) ⊢
      (ret ↦₆₄ 1#64) ∗ ((ret + 8#64) ↦₆₄ BitVec.ofNat 64 e.valid_up_to) ∗
        memRegion (ret + 16#64) 8 := by
  simp only [VerifiedLibraries.RustStd.fromUtf8SretPost]
  refine Entails.trans (sepConj_mono_right (sepConj_mono_right
    (sepConj_mono_left (heapDecodeStr_error_len_region _ _)))) ?_
  rw [memRegion_split (ret + 16#64) 2 6 (by decide),
    memRegion_split (ret + 16#64 + 2#64) 2 4 (by decide)]
  simp only [memRegion_two, memRegion_four, sepExists_sepConj_left, sepExists_sepConj_right]
  repeat' (apply Entails.sepExists_elim; intro)
  repeat' (apply Entails.sepExists_right)
  sep_entail

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Literal parsing followed by the actual UTF-8 call and method return. -/
theorem heapDecodeStr_literal [RlpHeapPlaced]
    (first : UInt8) (tail : List UInt8) (hp : first.toNat < 128) :
    let prog := heapPC6.rebase heapPl6.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "<alloy_rlp::header::Header>::decode_str")
      (alloyRlpHeapMultiLib.withCodeLoaded heapMpl (heapDecodeStrParsedSpec heapMpl (first :: tail) 0 1)) := by
  dsimp only
  wp_entry
  have hlen : (first :: tail).length < 2^64 := by assumption
  have hne : BitVec.ofNat 64 (first :: tail).length ≠ 0#64 := by
    have hpos : 0 < (first :: tail).length := by simp
    bv_arith
  have hbit : (BitVec.zeroExtend 64 (BitVec.truncate 32
      (BitVec.signExtend 64 first.toBitVec))).getLsbD 31 = false := by
    cases first with
    | ofBitVec b => change b.toNat < 128 at hp; bv_bits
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
  have hsingle : BitVec.ofNat 64 [first.toBitVec].length = 1#64 := rfl
  have hsingleBound : [first.toBitVec].length < 2^64 := by simp
  wp_call hutf8 (a.buf, a.sp - 56#64, [first.toBitVec], _, _)
  have hvalid : Utf8Valid [first] := by simp [Utf8Valid, utf8Valid, hp]
  have hok := (utf8_model [first] 0).mpr hvalid
  simp only [List.map_cons, List.map_nil] at hok
  change VerifiedLibraries.RustStd.runUtf8Validation [first.toBitVec] = .ok () at hok
  wp_conv_pre => simp only [hok, VerifiedLibraries.RustStd.fromUtf8SretPost]
  wp_step
  wp_steps
  repeat' (wp_step; wp_steps)
  simp only [List.drop_zero, List.take_succ_cons, List.take_zero, hvalid, ite_true,
    BitVec.add_zero]
  rw [memRegion_split_sub a.sp 4096 4032 64,
    memRegion_split_sub a.sp 64 8 56,
    memRegion_split_sub a.sp 56 8 48,
    memRegion_split_sub a.sp 48 8 40,
    memRegion_split_sub a.sp 40 8 32,
    memRegion_split_sub a.sp 32 8 24,
    memRegion_split_sub a.sp 24 8 16,
    memRegion_split_sub a.sp 16 8 8]
  unfold MallocngProcPreserved at *
  wp_done

/-- Short explicit strings, with arbitrary payload, suffix and UTF-8 outcome. -/
theorem heapDecodeStr_shortString [RlpHeapPlaced]
    (first : UInt8) (tail : List UInt8) (hp : 128 ≤ first.toNat ∧ first.toNat ≤ 183)
    (hone : first.toNat - 128 ≠ 1) (hfit : first.toNat - 128 ≤ tail.length) :
    let prog := heapPC6.rebase heapPl6.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "<alloy_rlp::header::Header>::decode_str")
      (alloyRlpHeapMultiLib.withCodeLoaded heapMpl (heapDecodeStrParsedSpec heapMpl (first :: tail) 1 (first.toNat - 128))) := by
  dsimp only
  wp_entry
  have hlen : (first :: tail).length < 2^64 := by assumption
  have hne : BitVec.ofNat 64 (first :: tail).length ≠ 0#64 := by
    have hpos : 0 < (first :: tail).length := by simp
    bv_arith
  have hbit : (BitVec.zeroExtend 64 (BitVec.truncate 32
      (BitVec.signExtend 64 first.toBitVec))).getLsbD 31 = true := by
    have hv : first.toBitVec.toNat = first.toNat := rfl
    bv_bits
  have hge : (184#64).ule (BitVec.zeroExtend 64 first.toBitVec) = false := by
    have hv : first.toBitVec.toNat = first.toNat := rfl
    bv_arith
  have hsize : BitVec.zeroExtend 64 first.toBitVec &&& 127#64 =
      BitVec.ofNat 64 (first.toNat - 128) := by
    have hv : first.toBitVec.toNat = first.toNat := rfl
    bv_bits
  have hone' : (BitVec.truncate 32 (BitVec.ofNat 64 (first.toNat - 128)) != 1#32) = true := by
    have hu : first.toNat < 256 := first.toBitVec.isLt
    bv_arith
  have hcmp : (BitVec.ofNat 64 (first.toNat - 128)).ule
      (BitVec.ofNat 64 (first :: tail).length - 1#64) = true := by
    have hlen' : (first :: tail).length = tail.length + 1 := rfl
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
  let payload := tail.take (first.toNat - 128)
  have hpaylen : (payload.map UInt8.toBitVec).length = first.toNat - 128 := by
    simp only [payload, List.length_map, List.length_take]; omega
  have hpaybound : (payload.map UInt8.toBitVec).length < 2^64 := by omega
  have hslice := pointsToBytesRO_split3 (a.buf + 1#64) (tail.map UInt8.toBitVec) 0
    (first.toNat - 128) (by simp only [List.length_map]; omega)
  wp_conv_pre =>
    rw [hslice]
    simp only [List.take_zero, pointsToBytesRO_nil, emp_sepConj, List.drop_zero,
      BitVec.add_zero, ← List.map_take, ← List.map_drop]
  wp_call hutf8 (a.buf + 1#64, a.sp - 56#64, payload.map UInt8.toBitVec, _, _)
  cases hutf : VerifiedLibraries.RustStd.runUtf8Validation (payload.map UInt8.toBitVec) with
  | ok value =>
    cases value
    have hv : Utf8Valid payload := (utf8_model payload 0).mp hutf
    wp_conv_pre => simp only [hutf, VerifiedLibraries.RustStd.fromUtf8SretPost]
    wp_steps
    repeat' (wp_step; wp_steps)
    simp only [List.drop_succ_cons, List.drop_zero, show Utf8Valid (tail.take (first.toNat - 128)) from hv, ite_true]
    rw [memRegion_split_sub a.sp 4096 4032 64,
      memRegion_split_sub a.sp 64 8 56,
      memRegion_split_sub a.sp 56 8 48,
      memRegion_split_sub a.sp 48 8 40,
      memRegion_split_sub a.sp 40 8 32,
      memRegion_split_sub a.sp 32 8 24,
      memRegion_split_sub a.sp 24 8 16,
      memRegion_split_sub a.sp 16 8 8]
    unfold MallocngProcPreserved at *
    have hslice' := congrArg (fun P => (a.buf ↦₈ᵣ first.toBitVec) ∗ P) hslice
    simp only [List.take_zero, pointsToBytesRO_nil, emp_sepConj, List.drop_zero,
      BitVec.add_zero, ← List.map_take, ← List.map_drop] at hslice'
    rw [hslice']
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
    simp only [List.drop_succ_cons, List.drop_zero, show ¬Utf8Valid (tail.take (first.toNat - 128)) from hv, ite_false]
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
    have hslice' := congrArg (fun P => (a.buf ↦₈ᵣ first.toBitVec) ∗ P) hslice
    simp only [List.take_zero, pointsToBytesRO_nil, emp_sepConj, List.drop_zero,
      BitVec.add_zero, ← List.map_take, ← List.map_drop] at hslice'
    rw [hslice']
    wp_done

/-- The canonical 0x81 form is validated as a one-byte non-ASCII payload. -/
theorem heapDecodeStr_81_payload [RlpHeapPlaced]
    (second : UInt8) (tail : List UInt8) (hs : 128 ≤ second.toNat) :
    let prog := heapPC6.rebase heapPl6.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "<alloy_rlp::header::Header>::decode_str")
      (alloyRlpHeapMultiLib.withCodeLoaded heapMpl (heapDecodeStrParsedSpec heapMpl (129 :: second :: tail : List UInt8) 1 1)) := by
  dsimp only
  wp_entry
  have hlen : (129 :: second :: tail : List UInt8).length < 2^64 := by assumption
  have hne : BitVec.ofNat 64 (129 :: second :: tail : List UInt8).length ≠ 0#64 := by
    have hpos : 0 < (129 :: second :: tail : List UInt8).length := by simp
    bv_arith
  have hsecond : (BitVec.zeroExtend 64 (BitVec.truncate 32
      (BitVec.signExtend 64 second.toBitVec))).getLsbD 31 = true := by
    have hv : second.toBitVec.toNat = second.toNat := rfl
    bv_bits
  have hrest : BitVec.ofNat 64 (129 :: second :: tail : List UInt8).length - 1#64 ≠ 0#64 := by
    have hpos : 2 ≤ (129 :: second :: tail : List UInt8).length := by simp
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
  let payload := (second :: tail).take 1
  have hpaylen : (payload.map UInt8.toBitVec).length = 1 := by
    simp only [payload, List.length_map, List.length_take, List.length_cons]; omega
  have hpaybound : (payload.map UInt8.toBitVec).length < 2^64 := by omega
  have hslice := pointsToBytesRO_split3 (a.buf + 1#64) ((second :: tail).map UInt8.toBitVec) 0
    1 (by simp only [List.length_map, List.length_cons]; omega)
  simp only [List.map_cons] at hslice
  wp_conv_pre =>
    rw [← pointsToBytesRO_cons]
    rw [hslice]
    simp only [List.take_zero, pointsToBytesRO_nil, emp_sepConj, List.drop_zero,
      BitVec.add_zero, ← List.map_take, ← List.map_drop]
  wp_call hutf8 (a.buf + 1#64, a.sp - 56#64, payload.map UInt8.toBitVec, _, _)
  cases hutf : VerifiedLibraries.RustStd.runUtf8Validation (payload.map UInt8.toBitVec) with
  | ok value =>
    cases value
    have hv : Utf8Valid payload := (utf8_model payload 0).mp hutf
    wp_conv_pre => simp only [hutf, VerifiedLibraries.RustStd.fromUtf8SretPost]
    wp_steps
    repeat' (wp_step; wp_steps)
    simp only [List.drop_succ_cons, List.drop_zero, show Utf8Valid ((second :: tail).take 1) from hv, ite_true]
    rw [memRegion_split_sub a.sp 4096 4032 64,
      memRegion_split_sub a.sp 64 8 56,
      memRegion_split_sub a.sp 56 8 48,
      memRegion_split_sub a.sp 48 8 40,
      memRegion_split_sub a.sp 40 8 32,
      memRegion_split_sub a.sp 32 8 24,
      memRegion_split_sub a.sp 24 8 16,
      memRegion_split_sub a.sp 16 8 8]
    unfold MallocngProcPreserved at *
    simp only [payload, List.map_cons, List.take_succ_cons, List.take_zero,
      List.map_nil, pointsToBytesRO_cons, pointsToBytesRO_nil, sepConj_emp,
      List.drop_zero, List.drop_succ_cons]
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
    simp only [List.drop_succ_cons, List.drop_zero, show ¬Utf8Valid ((second :: tail).take 1) from hv, ite_false]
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
    simp only [payload, List.map_cons, List.take_succ_cons, List.take_zero,
      List.map_nil, pointsToBytesRO_cons, pointsToBytesRO_nil, sepConj_emp,
      List.drop_zero, List.drop_succ_cons]
    wp_done

theorem heapSvcPC6_pairStep_0x58 (svc : State → State) [RlpHeapPlaced] (b : BitVec 64)
    (X : String → Option (State → State)) (hb : b = heapPl6.base)
    {tgt : BitVec 64} {s : State} {P : SepProp}
    {post : State → SepProp → Prop} {oom : State → SepProp}
    (hpc : s.pc = b + 88#64) (hrun : s.status = .Running)
    (hnext : SepWP ((heapSvcPC6 svc).rebase b X) tgt
      ((s.writeReg64 (.gpr 8#5)
        (heapPl6.ρ "alloy_rlp_verified:.rodata..Lanon.0")).setPC
          (b + 96#64)) P post oom) :
    SepWP ((heapSvcPC6 svc).rebase b X) tgt s P post oom := by
  subst b
  let r : RelocEntry :=
    { off := 88
      kind := .adrpHi21
      sym := "alloy_rlp_verified:.rodata..Lanon.0" }
  have ht : heapLib6.text.target heapPl6 r =
      heapPl6.ρ "alloy_rlp_verified:.rodata..Lanon.0" := by
    simp [CodeBlock.target, CodeBlock.resolve, r, heapLib6, alloyRlpHeapMultiLib,
      MultiPlacedLib.blockLib, alloyRlpHeapBlocks, lookup, addSignedAddr]
  refine CodeBlock.sepWP_relaxablePair heapPlaceable6.text rfl rfl
    (by decide) (show heapLib6.text.relocAt? 88 = some r by decide)
    (show (heapLib6.text.wordAt 88).extractLsb' 0 5 = 8#5 by decide)
    (by decide) ?_ ?_ hpc hrun ?_
  · exact hookAtOff?_rebase_of_placeable (b := heapPl6.base)
      heap6_code_eq heap6_tree_size heapPlaceable6 (by decide)
  · exact hookAtOff?_rebase_of_placeable (b := heapPl6.base)
      heap6_code_eq heap6_tree_size heapPlaceable6 (by decide)
  · simpa only [ht] using hnext


/- Recheck the nonallocating method bodies for every caller supervisor. The
actual validator contract is itself supervisor-parametric. -/
open Lean Meta Elab Command in
run_cmd do
  let ns := `CaseStudies.AlloyRlp.Proofs
  for (source, target) in [(`heapDecodeStr_literal, `heapDecodeStr_svc_literal),
      (`heapDecodeStr_shortString, `heapDecodeStr_svc_shortString),
      (`heapDecodeStr_81_payload, `heapDecodeStr_svc_81_payload)] do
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

/-- Place the parsed-and-validated method in an arbitrary unhooked caller.
Code bytes, UTF-8 table and input ownership are all supplied by the caller. -/
theorem heapDecodeStr_parsed_cross [RlpHeapPlaced] (P : Program)
    (hno : ∀ pc, P.externAt? pc = none) (bytes : List UInt8) (off size : Nat)
    (hbody : subroutine_ok ((heapSvcPC6 P.svc).rebase heapPl6.base (fun _ => none))
      heapPl6.base (alloyRlpHeapMultiLib.withCodeLoaded heapMpl
        (heapDecodeStrParsedSpec heapMpl bytes off size))) :
    subroutine_ok P heapPl6.base
      (alloyRlpHeapMultiLib.withCodeLoaded heapMpl (heapDecodeStrParsedSpec heapMpl bytes off size)) := by
  apply subroutine_ok_of_steps_outcome
  intro x R s0 hpc hrun hpre hsp _
  have hm : s0.mem ⊨ ⌜alloyRlpHeapMultiLib.CodeLoaded heapMpl s0.mem⌝ ∗
      ((heapDecodeStrParsedSpec heapMpl bytes off size).pre x s0 ∗ R) := by
    simpa only [MultiPlacedLib.withCodeLoaded,
      sepConj_comm ((heapDecodeStrParsedSpec heapMpl bytes off size).pre x s0)
        ⌜alloyRlpHeapMultiLib.CodeLoaded heapMpl s0.mem⌝,
      sepConj_assoc] using hpre
  rw [satisfies_pure_sepConj] at hm
  have hcl : ((heapSvcPC6 P.svc).rebase heapPl6.base (fun _ => none)).CodeLoaded s0.mem :=
    (hm.1 6 (by decide)).of_base_code rfl rfl
  obtain ⟨sf, hs, hout⟩ := subroutine_ok_elim_steps_outcome hbody x R s0 hpc hrun hpre hsp hcl
  exact ⟨sf, Steps.of_sameHooks (P := P) (Q := (heapSvcPC6 P.svc).rebase heapPl6.base (fun _ => none))
    (by intro pc; rw [hno]; exact PlacedLib.externAt?_program_rebase_none _ _ _ _) rfl hs, hout⟩

end CaseStudies.AlloyRlp.Proofs
