module

public import CaseStudies.AlloyRlp.Proofs.TierCVecU64AppendEmpty

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Original empty-input error path: no RawVec access or allocation. -/
theorem pure_tierCVecU64_append_header_empty [RlpTierCHeapPlaced] (s0 : State)
    (cursor p out : BitVec 64)
    (hpc : s0.pc = nestedPl0.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx0 : s0.readReg64 .x0 = out)
    (hx1 : s0.readReg64 .x1 = cursor) :
    SepWP (nestedPurePC0.rebase nestedPl0.base (fun _ => none)) (s0.readReg64 .lr) s0
      ((cursor ↦₆₄ p) ∗ ((cursor + 8#64) ↦₆₄ 0#64) ∗
        memRegion (s0.sp - 112#64) 112 ∗ memRegion out 24)
      (sepPost (fun sf => sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧ MallocngProcPreserved s0 sf)
        ((cursor ↦₆₄ p) ∗ ((cursor + 8#64) ↦₆₄ 0#64) ∗
          memRegion (s0.sp - 112#64) 112 ∗ (out ↦₆₄ 2#64) ∗ memRegion (out + 8#64) 16)) := by
  simp only [Reg.x0, Reg.x1] at hx0 hx1
  wp_conv_pre => rw [memRegion_split out 8 16 (by decide)]
  simp only [memRegion_eight, sepExists_sepConj_left, sepExists_sepConj_right]
  repeat' (apply SepWP.exists_elim; intro)
  unfold CalleeSavedPreserved MallocngProcPreserved
  repeat' wp_step
  wp_done

/-- Original outer literal rejects the string kind without inspecting RawVec. -/
theorem pure_tierCVecU64_append_header_literal [RlpTierCHeapPlaced] (s0 : State)
    (first : UInt8) (tail : List UInt8) (cursor p out : BitVec 64)
    (hf : first.toNat < 128) (hb : (first :: tail).length < 2^64)
    (hpc : s0.pc = nestedPl0.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx0 : s0.readReg64 .x0 = out)
    (hx1 : s0.readReg64 .x1 = cursor) :
    SepWP (nestedPurePC0.rebase nestedPl0.base (fun _ => none)) (s0.readReg64 .lr) s0
      (inputBytes p (first :: tail) ∗ (cursor ↦₆₄ p) ∗
        ((cursor + 8#64) ↦₆₄ BitVec.ofNat 64 (first :: tail).length) ∗
        memRegion (s0.sp - 112#64) 112 ∗ memRegion out 24)
      (sepPost (fun sf => sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧ MallocngProcPreserved s0 sf)
        (inputBytes p (first :: tail) ∗ (cursor ↦₆₄ p) ∗
          ((cursor + 8#64) ↦₆₄ BitVec.ofNat 64 (first :: tail).length) ∗
          memRegion (s0.sp - 112#64) 112 ∗ (out ↦₆₄ 6#64) ∗ memRegion (out + 8#64) 16)) := by
  have hn : BitVec.ofNat 64 (tail.length + 1) ≠ 0#64 := by
    simp only [List.length_cons] at hb; bv_arith
  have hfirst : first.toBitVec.toNat = first.toNat := rfl
  simp only [Reg.x0, Reg.x1] at hx0 hx1
  wp_conv_pre => rw [memRegion_split out 8 16 (by decide)]
  simp only [memRegion_eight, sepExists_sepConj_left, sepExists_sepConj_right]
  repeat' (apply SepWP.exists_elim; intro)
  unfold inputBytes CalleeSavedPreserved MallocngProcPreserved
  simp only [List.map_cons, pointsToBytesRO_cons, List.length_cons]
  repeat' wp_step
  wp_done

/-- Original ordinary short-string header paths, complete or truncated. The
canonical-singleton check at 0x81 is handled by its own path. -/
theorem pure_tierCVecU64_append_header_short_string [RlpTierCHeapPlaced] (s0 : State)
    (first : UInt8) (tail : List UInt8) (cursor p out : BitVec 64)
    (hf : 128 ≤ first.toNat ∧ first.toNat ≤ 183) (h81 : first.toNat ≠ 129)
    (hb : (first :: tail).length < 2^64)
    (hpc : s0.pc = nestedPl0.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx0 : s0.readReg64 .x0 = out)
    (hx1 : s0.readReg64 .x1 = cursor) :
    SepWP (nestedPurePC0.rebase nestedPl0.base (fun _ => none)) (s0.readReg64 .lr) s0
      (inputBytes p (first :: tail) ∗ (cursor ↦₆₄ p) ∗
        ((cursor + 8#64) ↦₆₄ BitVec.ofNat 64 (first :: tail).length) ∗
        memRegion (s0.sp - 112#64) 112 ∗ memRegion out 24)
      (sepPost (fun sf => sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧ MallocngProcPreserved s0 sf)
        (inputBytes p (first :: tail) ∗ (cursor ↦₆₄ (p + 1#64)) ∗
          ((cursor + 8#64) ↦₆₄ BitVec.ofNat 64 tail.length) ∗
          memRegion (s0.sp - 112#64) 112 ∗
          (out ↦₆₄ (if tail.length < first.toNat - 128 then 2#64 else 6#64)) ∗ memRegion (out + 8#64) 16)) := by
  have hn : BitVec.ofNat 64 (tail.length + 1) ≠ 0#64 := by
    simp only [List.length_cons] at hb; bv_arith
  have hfirst : first.toBitVec.toNat = first.toNat := rfl
  have hmask : BitVec.zeroExtend 64 first.toBitVec &&& 127#64 = BitVec.ofNat 64 (first.toNat - 128) := by bv_arith
  have hr : BitVec.ofNat 64 (tail.length + 1) - 1#64 = BitVec.ofNat 64 tail.length := by bv_arith
  simp only [Reg.x0, Reg.x1] at hx0 hx1
  wp_conv_pre => rw [memRegion_split out 8 16 (by decide)]
  simp only [memRegion_eight, sepExists_sepConj_left, sepExists_sepConj_right]
  repeat' (apply SepWP.exists_elim; intro)
  unfold inputBytes CalleeSavedPreserved MallocngProcPreserved
  simp only [List.map_cons, pointsToBytesRO_cons, List.length_cons]
  by_cases ht : tail.length < first.toNat - 128
  · have hcmp : (BitVec.ofNat 64 (first.toNat - 128)).ule (BitVec.ofNat 64 tail.length) = false := by
      simp only [List.length_cons] at hb
      bv_arith
    simp only [ht, ↓reduceIte]
    repeat' wp_step
    wp_done
  · have hcmp : (BitVec.ofNat 64 (first.toNat - 128)).ule (BitVec.ofNat 64 tail.length) = true := by
      simp only [List.length_cons] at hb
      bv_arith
    simp only [ht, ↓reduceIte]
    repeat' wp_step
    wp_done

/-- Original explicit singleton-string header with absent payload. -/
theorem pure_tierCVecU64_append_header_81_empty [RlpTierCHeapPlaced] (s0 : State)
    (cursor p out : BitVec 64)
    (hpc : s0.pc = nestedPl0.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx0 : s0.readReg64 .x0 = out)
    (hx1 : s0.readReg64 .x1 = cursor) :
    SepWP (nestedPurePC0.rebase nestedPl0.base (fun _ => none)) (s0.readReg64 .lr) s0
      (inputBytes p ([129] : List UInt8) ∗ (cursor ↦₆₄ p) ∗
        ((cursor + 8#64) ↦₆₄ BitVec.ofNat 64 ([129] : List UInt8).length) ∗
        memRegion (s0.sp - 112#64) 112 ∗ memRegion out 24)
      (sepPost (fun sf => sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧ MallocngProcPreserved s0 sf)
        (inputBytes p ([129] : List UInt8) ∗ (cursor ↦₆₄ (p + 1#64)) ∗
          ((cursor + 8#64) ↦₆₄ 0#64) ∗
          memRegion (s0.sp - 112#64) 112 ∗
          (out ↦₆₄ 2#64) ∗ memRegion (out + 8#64) 16)) := by
  simp only [Reg.x0, Reg.x1] at hx0 hx1
  wp_conv_pre => rw [memRegion_split out 8 16 (by decide)]
  simp only [memRegion_eight, sepExists_sepConj_left, sepExists_sepConj_right]
  repeat' (apply SepWP.exists_elim; intro)
  unfold inputBytes CalleeSavedPreserved MallocngProcPreserved
  simp only [List.map_cons, pointsToBytesRO_cons, List.length_cons]
  repeat' wp_step
  wp_done

/-- Both actual signed-byte singleton canonicality branches. -/
theorem pure_tierCVecU64_append_header_81 [RlpTierCHeapPlaced] (s0 : State)
    (second : UInt8) (rest : List UInt8) (cursor p out : BitVec 64)
    (hb : (129 :: second :: rest).length < 2^64)
    (hpc : s0.pc = nestedPl0.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx0 : s0.readReg64 .x0 = out)
    (hx1 : s0.readReg64 .x1 = cursor) :
    SepWP (nestedPurePC0.rebase nestedPl0.base (fun _ => none)) (s0.readReg64 .lr) s0
      (inputBytes p (129 :: second :: rest) ∗ (cursor ↦₆₄ p) ∗
        ((cursor + 8#64) ↦₆₄ BitVec.ofNat 64 (129 :: second :: rest).length) ∗
        memRegion (s0.sp - 112#64) 112 ∗ memRegion out 24)
      (sepPost (fun sf => sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧ MallocngProcPreserved s0 sf)
        (inputBytes p (129 :: second :: rest) ∗ (cursor ↦₆₄ (p + 1#64)) ∗
          ((cursor + 8#64) ↦₆₄ BitVec.ofNat 64 (second :: rest).length) ∗
          memRegion (s0.sp - 112#64) 112 ∗
          (out ↦₆₄ (if second.toNat < 128 then 3#64 else 6#64)) ∗ memRegion (out + 8#64) 16)) := by
  have hn : BitVec.ofNat 64 (rest.length + 2) ≠ 0#64 := by
    simp only [List.length_cons] at hb; bv_arith
  have hr : BitVec.ofNat 64 (rest.length + 2) - 1#64 = BitVec.ofNat 64 (rest.length + 1) := by bv_arith
  have hrn : BitVec.ofNat 64 (rest.length + 1) ≠ 0#64 := by
    simp only [List.length_cons] at hb; bv_arith
  have hsecond : second.toBitVec.toNat = second.toNat := rfl
  simp only [Reg.x0, Reg.x1] at hx0 hx1
  wp_conv_pre => rw [memRegion_split out 8 16 (by decide)]
  simp only [memRegion_eight, sepExists_sepConj_left, sepExists_sepConj_right]
  repeat' (apply SepWP.exists_elim; intro)
  unfold inputBytes CalleeSavedPreserved MallocngProcPreserved
  simp only [List.map_cons, pointsToBytesRO_cons, List.length_cons]
  by_cases ht : second.toNat < 128
  · simp only [ht, ↓reduceIte]
    repeat' wp_step
    wp_done
  · simp only [ht, ↓reduceIte]
    repeat' wp_step
    wp_done

/-- Original truncated short-list header returns before reading RawVec. -/
theorem pure_tierCVecU64_append_header_short_list_truncated [RlpTierCHeapPlaced] (s0 : State)
    (first : UInt8) (tail : List UInt8) (cursor p out : BitVec 64)
    (hf : 192 ≤ first.toNat ∧ first.toNat ≤ 247) (ht : tail.length < first.toNat - 192)
    (hb : (first :: tail).length < 2^64)
    (hpc : s0.pc = nestedPl0.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx0 : s0.readReg64 .x0 = out)
    (hx1 : s0.readReg64 .x1 = cursor) :
    SepWP (nestedPurePC0.rebase nestedPl0.base (fun _ => none)) (s0.readReg64 .lr) s0
      (inputBytes p (first :: tail) ∗ (cursor ↦₆₄ p) ∗
        ((cursor + 8#64) ↦₆₄ BitVec.ofNat 64 (first :: tail).length) ∗
        memRegion (s0.sp - 112#64) 112 ∗ memRegion out 24)
      (sepPost (fun sf => sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧ MallocngProcPreserved s0 sf)
        (inputBytes p (first :: tail) ∗ (cursor ↦₆₄ (p + 1#64)) ∗
          ((cursor + 8#64) ↦₆₄ BitVec.ofNat 64 tail.length) ∗
          memRegion (s0.sp - 112#64) 112 ∗
          (out ↦₆₄ 2#64) ∗ memRegion (out + 8#64) 16)) := by
  have hn : BitVec.ofNat 64 (tail.length + 1) ≠ 0#64 := by
    simp only [List.length_cons] at hb; bv_arith
  have hfirst : first.toBitVec.toNat = first.toNat := rfl
  have hsize : BitVec.zeroExtend 64 (BitVec.zeroExtend 32 first.toBitVec + 64#32) &&& 255#64 =
      BitVec.ofNat 64 (first.toNat - 192) := by bv_arith
  have hcmp : (BitVec.ofNat 64 (first.toNat - 192)).ule (BitVec.ofNat 64 tail.length) = false := by
    simp only [List.length_cons] at hb; bv_arith
  have hr : BitVec.ofNat 64 (tail.length + 1) - 1#64 = BitVec.ofNat 64 tail.length := by bv_arith
  simp only [Reg.x0, Reg.x1] at hx0 hx1
  wp_conv_pre => rw [memRegion_split out 8 16 (by decide)]
  simp only [memRegion_eight, sepExists_sepConj_left, sepExists_sepConj_right]
  repeat' (apply SepWP.exists_elim; intro)
  unfold inputBytes CalleeSavedPreserved MallocngProcPreserved
  simp only [List.map_cons, pointsToBytesRO_cons, List.length_cons]
  repeat' wp_step
  wp_done

/-- Standard handler with exact VM preservation for the real caller heap. -/
theorem tierCVecU64_append_header_empty [RlpTierCHeapPlaced] (s0 : State)
    (cursor p out : BitVec 64)
    (hpc : s0.pc = nestedPl0.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx0 : s0.readReg64 .x0 = out)
    (hx1 : s0.readReg64 .x1 = cursor) :
    SepWP (nestedPC0.rebase nestedPl0.base (fun _ => none)) (s0.readReg64 .lr) s0
      ((cursor ↦₆₄ p) ∗ ((cursor + 8#64) ↦₆₄ 0#64) ∗
        memRegion (s0.sp - 112#64) 112 ∗ memRegion out 24)
      (fun sf Q => ProofLib.NonSyscallPreserved s0 sf ∧
        sepPost (fun sf => sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧ MallocngProcPreserved s0 sf)
        ((cursor ↦₆₄ p) ∗ ((cursor + 8#64) ↦₆₄ 0#64) ∗
          memRegion (s0.sp - 112#64) 112 ∗ (out ↦₆₄ 2#64) ∗ memRegion (out + 8#64) 16) sf Q) := by
  apply SepWP.lift_noSyscalls
    (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _)
  exact pure_tierCVecU64_append_header_empty s0 cursor p out hpc hrun hsp hx0 hx1

/-- Standard handler with exact VM preservation for the real caller heap. -/
theorem tierCVecU64_append_header_literal [RlpTierCHeapPlaced] (s0 : State)
    (first : UInt8) (tail : List UInt8) (cursor p out : BitVec 64)
    (hf : first.toNat < 128) (hb : (first :: tail).length < 2^64)
    (hpc : s0.pc = nestedPl0.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx0 : s0.readReg64 .x0 = out)
    (hx1 : s0.readReg64 .x1 = cursor) :
    SepWP (nestedPC0.rebase nestedPl0.base (fun _ => none)) (s0.readReg64 .lr) s0
      (inputBytes p (first :: tail) ∗ (cursor ↦₆₄ p) ∗
        ((cursor + 8#64) ↦₆₄ BitVec.ofNat 64 (first :: tail).length) ∗
        memRegion (s0.sp - 112#64) 112 ∗ memRegion out 24)
      (fun sf Q => ProofLib.NonSyscallPreserved s0 sf ∧
        sepPost (fun sf => sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧ MallocngProcPreserved s0 sf)
        (inputBytes p (first :: tail) ∗ (cursor ↦₆₄ p) ∗
          ((cursor + 8#64) ↦₆₄ BitVec.ofNat 64 (first :: tail).length) ∗
          memRegion (s0.sp - 112#64) 112 ∗ (out ↦₆₄ 6#64) ∗ memRegion (out + 8#64) 16) sf Q) := by
  apply SepWP.lift_noSyscalls
    (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _)
  exact pure_tierCVecU64_append_header_literal s0 first tail cursor p out hf hb hpc hrun hsp hx0 hx1

/-- Standard handler with exact VM preservation for the real caller heap. -/
theorem tierCVecU64_append_header_short_string [RlpTierCHeapPlaced] (s0 : State)
    (first : UInt8) (tail : List UInt8) (cursor p out : BitVec 64)
    (hf : 128 ≤ first.toNat ∧ first.toNat ≤ 183) (h81 : first.toNat ≠ 129)
    (hb : (first :: tail).length < 2^64)
    (hpc : s0.pc = nestedPl0.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx0 : s0.readReg64 .x0 = out)
    (hx1 : s0.readReg64 .x1 = cursor) :
    SepWP (nestedPC0.rebase nestedPl0.base (fun _ => none)) (s0.readReg64 .lr) s0
      (inputBytes p (first :: tail) ∗ (cursor ↦₆₄ p) ∗
        ((cursor + 8#64) ↦₆₄ BitVec.ofNat 64 (first :: tail).length) ∗
        memRegion (s0.sp - 112#64) 112 ∗ memRegion out 24)
      (fun sf Q => ProofLib.NonSyscallPreserved s0 sf ∧
        sepPost (fun sf => sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧ MallocngProcPreserved s0 sf)
        (inputBytes p (first :: tail) ∗ (cursor ↦₆₄ (p + 1#64)) ∗
          ((cursor + 8#64) ↦₆₄ BitVec.ofNat 64 tail.length) ∗
          memRegion (s0.sp - 112#64) 112 ∗
          (out ↦₆₄ (if tail.length < first.toNat - 128 then 2#64 else 6#64)) ∗ memRegion (out + 8#64) 16) sf Q) := by
  apply SepWP.lift_noSyscalls
    (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _)
  exact pure_tierCVecU64_append_header_short_string s0 first tail cursor p out hf h81 hb hpc hrun hsp hx0 hx1

/-- Standard handler with exact VM preservation for the real caller heap. -/
theorem tierCVecU64_append_header_81_empty [RlpTierCHeapPlaced] (s0 : State)
    (cursor p out : BitVec 64)
    (hpc : s0.pc = nestedPl0.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx0 : s0.readReg64 .x0 = out)
    (hx1 : s0.readReg64 .x1 = cursor) :
    SepWP (nestedPC0.rebase nestedPl0.base (fun _ => none)) (s0.readReg64 .lr) s0
      (inputBytes p ([129] : List UInt8) ∗ (cursor ↦₆₄ p) ∗
        ((cursor + 8#64) ↦₆₄ BitVec.ofNat 64 ([129] : List UInt8).length) ∗
        memRegion (s0.sp - 112#64) 112 ∗ memRegion out 24)
      (fun sf Q => ProofLib.NonSyscallPreserved s0 sf ∧
        sepPost (fun sf => sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧ MallocngProcPreserved s0 sf)
        (inputBytes p ([129] : List UInt8) ∗ (cursor ↦₆₄ (p + 1#64)) ∗
          ((cursor + 8#64) ↦₆₄ 0#64) ∗
          memRegion (s0.sp - 112#64) 112 ∗
          (out ↦₆₄ 2#64) ∗ memRegion (out + 8#64) 16) sf Q) := by
  apply SepWP.lift_noSyscalls
    (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _)
  exact pure_tierCVecU64_append_header_81_empty s0 cursor p out hpc hrun hsp hx0 hx1

/-- Standard handler with exact VM preservation for the real caller heap. -/
theorem tierCVecU64_append_header_81 [RlpTierCHeapPlaced] (s0 : State)
    (second : UInt8) (rest : List UInt8) (cursor p out : BitVec 64)
    (hb : (129 :: second :: rest).length < 2^64)
    (hpc : s0.pc = nestedPl0.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx0 : s0.readReg64 .x0 = out)
    (hx1 : s0.readReg64 .x1 = cursor) :
    SepWP (nestedPC0.rebase nestedPl0.base (fun _ => none)) (s0.readReg64 .lr) s0
      (inputBytes p (129 :: second :: rest) ∗ (cursor ↦₆₄ p) ∗
        ((cursor + 8#64) ↦₆₄ BitVec.ofNat 64 (129 :: second :: rest).length) ∗
        memRegion (s0.sp - 112#64) 112 ∗ memRegion out 24)
      (fun sf Q => ProofLib.NonSyscallPreserved s0 sf ∧
        sepPost (fun sf => sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧ MallocngProcPreserved s0 sf)
        (inputBytes p (129 :: second :: rest) ∗ (cursor ↦₆₄ (p + 1#64)) ∗
          ((cursor + 8#64) ↦₆₄ BitVec.ofNat 64 (second :: rest).length) ∗
          memRegion (s0.sp - 112#64) 112 ∗
          (out ↦₆₄ (if second.toNat < 128 then 3#64 else 6#64)) ∗ memRegion (out + 8#64) 16) sf Q) := by
  apply SepWP.lift_noSyscalls
    (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _)
  exact pure_tierCVecU64_append_header_81 s0 second rest cursor p out hb hpc hrun hsp hx0 hx1

/-- Standard handler with exact VM preservation for the real caller heap. -/
theorem tierCVecU64_append_header_short_list_truncated [RlpTierCHeapPlaced] (s0 : State)
    (first : UInt8) (tail : List UInt8) (cursor p out : BitVec 64)
    (hf : 192 ≤ first.toNat ∧ first.toNat ≤ 247) (ht : tail.length < first.toNat - 192)
    (hb : (first :: tail).length < 2^64)
    (hpc : s0.pc = nestedPl0.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx0 : s0.readReg64 .x0 = out)
    (hx1 : s0.readReg64 .x1 = cursor) :
    SepWP (nestedPC0.rebase nestedPl0.base (fun _ => none)) (s0.readReg64 .lr) s0
      (inputBytes p (first :: tail) ∗ (cursor ↦₆₄ p) ∗
        ((cursor + 8#64) ↦₆₄ BitVec.ofNat 64 (first :: tail).length) ∗
        memRegion (s0.sp - 112#64) 112 ∗ memRegion out 24)
      (fun sf Q => ProofLib.NonSyscallPreserved s0 sf ∧
        sepPost (fun sf => sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧ MallocngProcPreserved s0 sf)
        (inputBytes p (first :: tail) ∗ (cursor ↦₆₄ (p + 1#64)) ∗
          ((cursor + 8#64) ↦₆₄ BitVec.ofNat 64 tail.length) ∗
          memRegion (s0.sp - 112#64) 112 ∗
          (out ↦₆₄ 2#64) ∗ memRegion (out + 8#64) 16) sf Q) := by
  apply SepWP.lift_noSyscalls
    (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _)
  exact pure_tierCVecU64_append_header_short_list_truncated s0 first tail cursor p out hf ht hb hpc hrun hsp hx0 hx1

end CaseStudies.AlloyRlp.Proofs
