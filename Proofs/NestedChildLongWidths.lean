module

public import CaseStudies.AlloyRlp.Proofs.NestedChildLongTwo

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 4000000
set_option Elab.async false

theorem nestedChild_longList_three_enter [RlpTierCHeapPlaced] (s0 : State)
    (first : UInt8) (field payload suffix : List UInt8) (p out slice : BitVec 64)
    (hwidth : field.length = 3)
    (hprefix : first.toNat = 247 + field.length)
    (hzero : field.head? ≠ some 0)
    (hsize : payload.length = bigEndian field) (hlarge : 56 ≤ payload.length)
    (hb : (first :: (field ++ (payload ++ suffix))).length < 2^64)
    (hpc : s0.pc = nestedChildPl10.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hx0 : s0.readReg64 .x0 = out) (hx1 : s0.readReg64 .x1 = slice) :
    SepWP (nestedChildPC10.rebase nestedChildPl10.base (fun _ => none)) (nestedChildPl10.base + 400#64) s0
      (inputBytes p (first :: (field ++ (payload ++ suffix))) ∗
        memRegion (s0.sp - 128#64) 128 ∗ (slice ↦₆₄ p) ∗
        ((slice + 8#64) ↦₆₄ BitVec.ofNat 64 (first :: (field ++ (payload ++ suffix))).length))
      (sepPost (fun sf => nestedChildEntryRegs s0 sf out slice payload.length)
        (inputBytes p (first :: (field ++ (payload ++ suffix))) ∗
          (slice ↦₆₄ (p + BitVec.ofNat 64 (1 + field.length + payload.length))) ∗
          ((slice + 8#64) ↦₆₄ BitVec.ofNat 64 suffix.length) ∗
          heapU8LoopLocals (s0.sp - 128#64) (p + BitVec.ofNat 64 (1 + field.length))
            1#64 0 0 payload.length ∗
          memRegion (s0.sp - 88#64) 40 ∗ nestedChildSaved (s0.sp - 128#64) s0)) := by
  rcases field with _ | ⟨d0, _ | ⟨d1, _ | ⟨d2, tail⟩⟩⟩
  all_goals try (simp only [List.length_cons, List.length_nil] at hwidth; omega)
  have ht : tail = [] := by
    apply List.eq_nil_of_length_eq_zero
    simp only [List.length_cons] at hwidth
    omega
  subst tail
  nested_child_long_enter [d0, d1, d2], 3

theorem nestedChild_longList_four_enter [RlpTierCHeapPlaced] (s0 : State)
    (first : UInt8) (field payload suffix : List UInt8) (p out slice : BitVec 64)
    (hwidth : field.length = 4)
    (hprefix : first.toNat = 247 + field.length)
    (hzero : field.head? ≠ some 0)
    (hsize : payload.length = bigEndian field) (hlarge : 56 ≤ payload.length)
    (hb : (first :: (field ++ (payload ++ suffix))).length < 2^64)
    (hpc : s0.pc = nestedChildPl10.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hx0 : s0.readReg64 .x0 = out) (hx1 : s0.readReg64 .x1 = slice) :
    SepWP (nestedChildPC10.rebase nestedChildPl10.base (fun _ => none)) (nestedChildPl10.base + 400#64) s0
      (inputBytes p (first :: (field ++ (payload ++ suffix))) ∗
        memRegion (s0.sp - 128#64) 128 ∗ (slice ↦₆₄ p) ∗
        ((slice + 8#64) ↦₆₄ BitVec.ofNat 64 (first :: (field ++ (payload ++ suffix))).length))
      (sepPost (fun sf => nestedChildEntryRegs s0 sf out slice payload.length)
        (inputBytes p (first :: (field ++ (payload ++ suffix))) ∗
          (slice ↦₆₄ (p + BitVec.ofNat 64 (1 + field.length + payload.length))) ∗
          ((slice + 8#64) ↦₆₄ BitVec.ofNat 64 suffix.length) ∗
          heapU8LoopLocals (s0.sp - 128#64) (p + BitVec.ofNat 64 (1 + field.length))
            1#64 0 0 payload.length ∗
          memRegion (s0.sp - 88#64) 40 ∗ nestedChildSaved (s0.sp - 128#64) s0)) := by
  rcases field with _ | ⟨d0, _ | ⟨d1, _ | ⟨d2, _ | ⟨d3, tail⟩⟩⟩⟩
  all_goals try (simp only [List.length_cons, List.length_nil] at hwidth; omega)
  have ht : tail = [] := by
    apply List.eq_nil_of_length_eq_zero
    simp only [List.length_cons] at hwidth
    omega
  subst tail
  nested_child_long_enter [d0, d1, d2, d3], 4

theorem nestedChild_longList_five_enter [RlpTierCHeapPlaced] (s0 : State)
    (first : UInt8) (field payload suffix : List UInt8) (p out slice : BitVec 64)
    (hwidth : field.length = 5)
    (hprefix : first.toNat = 247 + field.length)
    (hzero : field.head? ≠ some 0)
    (hsize : payload.length = bigEndian field) (hlarge : 56 ≤ payload.length)
    (hb : (first :: (field ++ (payload ++ suffix))).length < 2^64)
    (hpc : s0.pc = nestedChildPl10.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hx0 : s0.readReg64 .x0 = out) (hx1 : s0.readReg64 .x1 = slice) :
    SepWP (nestedChildPC10.rebase nestedChildPl10.base (fun _ => none)) (nestedChildPl10.base + 400#64) s0
      (inputBytes p (first :: (field ++ (payload ++ suffix))) ∗
        memRegion (s0.sp - 128#64) 128 ∗ (slice ↦₆₄ p) ∗
        ((slice + 8#64) ↦₆₄ BitVec.ofNat 64 (first :: (field ++ (payload ++ suffix))).length))
      (sepPost (fun sf => nestedChildEntryRegs s0 sf out slice payload.length)
        (inputBytes p (first :: (field ++ (payload ++ suffix))) ∗
          (slice ↦₆₄ (p + BitVec.ofNat 64 (1 + field.length + payload.length))) ∗
          ((slice + 8#64) ↦₆₄ BitVec.ofNat 64 suffix.length) ∗
          heapU8LoopLocals (s0.sp - 128#64) (p + BitVec.ofNat 64 (1 + field.length))
            1#64 0 0 payload.length ∗
          memRegion (s0.sp - 88#64) 40 ∗ nestedChildSaved (s0.sp - 128#64) s0)) := by
  rcases field with _ | ⟨d0, _ | ⟨d1, _ | ⟨d2, _ | ⟨d3, _ | ⟨d4, tail⟩⟩⟩⟩⟩
  all_goals try (simp only [List.length_cons, List.length_nil] at hwidth; omega)
  have ht : tail = [] := by
    apply List.eq_nil_of_length_eq_zero
    simp only [List.length_cons] at hwidth
    omega
  subst tail
  nested_child_long_enter [d0, d1, d2, d3, d4], 5

theorem nestedChild_longList_six_enter [RlpTierCHeapPlaced] (s0 : State)
    (first : UInt8) (field payload suffix : List UInt8) (p out slice : BitVec 64)
    (hwidth : field.length = 6)
    (hprefix : first.toNat = 247 + field.length)
    (hzero : field.head? ≠ some 0)
    (hsize : payload.length = bigEndian field) (hlarge : 56 ≤ payload.length)
    (hb : (first :: (field ++ (payload ++ suffix))).length < 2^64)
    (hpc : s0.pc = nestedChildPl10.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hx0 : s0.readReg64 .x0 = out) (hx1 : s0.readReg64 .x1 = slice) :
    SepWP (nestedChildPC10.rebase nestedChildPl10.base (fun _ => none)) (nestedChildPl10.base + 400#64) s0
      (inputBytes p (first :: (field ++ (payload ++ suffix))) ∗
        memRegion (s0.sp - 128#64) 128 ∗ (slice ↦₆₄ p) ∗
        ((slice + 8#64) ↦₆₄ BitVec.ofNat 64 (first :: (field ++ (payload ++ suffix))).length))
      (sepPost (fun sf => nestedChildEntryRegs s0 sf out slice payload.length)
        (inputBytes p (first :: (field ++ (payload ++ suffix))) ∗
          (slice ↦₆₄ (p + BitVec.ofNat 64 (1 + field.length + payload.length))) ∗
          ((slice + 8#64) ↦₆₄ BitVec.ofNat 64 suffix.length) ∗
          heapU8LoopLocals (s0.sp - 128#64) (p + BitVec.ofNat 64 (1 + field.length))
            1#64 0 0 payload.length ∗
          memRegion (s0.sp - 88#64) 40 ∗ nestedChildSaved (s0.sp - 128#64) s0)) := by
  rcases field with _ | ⟨d0, _ | ⟨d1, _ | ⟨d2, _ | ⟨d3, _ | ⟨d4, _ | ⟨d5, tail⟩⟩⟩⟩⟩⟩
  all_goals try (simp only [List.length_cons, List.length_nil] at hwidth; omega)
  have ht : tail = [] := by
    apply List.eq_nil_of_length_eq_zero
    simp only [List.length_cons] at hwidth
    omega
  subst tail
  nested_child_long_enter [d0, d1, d2, d3, d4, d5], 6

theorem nestedChild_longList_seven_enter [RlpTierCHeapPlaced] (s0 : State)
    (first : UInt8) (field payload suffix : List UInt8) (p out slice : BitVec 64)
    (hwidth : field.length = 7)
    (hprefix : first.toNat = 247 + field.length)
    (hzero : field.head? ≠ some 0)
    (hsize : payload.length = bigEndian field) (hlarge : 56 ≤ payload.length)
    (hb : (first :: (field ++ (payload ++ suffix))).length < 2^64)
    (hpc : s0.pc = nestedChildPl10.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hx0 : s0.readReg64 .x0 = out) (hx1 : s0.readReg64 .x1 = slice) :
    SepWP (nestedChildPC10.rebase nestedChildPl10.base (fun _ => none)) (nestedChildPl10.base + 400#64) s0
      (inputBytes p (first :: (field ++ (payload ++ suffix))) ∗
        memRegion (s0.sp - 128#64) 128 ∗ (slice ↦₆₄ p) ∗
        ((slice + 8#64) ↦₆₄ BitVec.ofNat 64 (first :: (field ++ (payload ++ suffix))).length))
      (sepPost (fun sf => nestedChildEntryRegs s0 sf out slice payload.length)
        (inputBytes p (first :: (field ++ (payload ++ suffix))) ∗
          (slice ↦₆₄ (p + BitVec.ofNat 64 (1 + field.length + payload.length))) ∗
          ((slice + 8#64) ↦₆₄ BitVec.ofNat 64 suffix.length) ∗
          heapU8LoopLocals (s0.sp - 128#64) (p + BitVec.ofNat 64 (1 + field.length))
            1#64 0 0 payload.length ∗
          memRegion (s0.sp - 88#64) 40 ∗ nestedChildSaved (s0.sp - 128#64) s0)) := by
  rcases field with _ | ⟨d0, _ | ⟨d1, _ | ⟨d2, _ | ⟨d3, _ | ⟨d4, _ | ⟨d5, _ | ⟨d6, tail⟩⟩⟩⟩⟩⟩⟩
  all_goals try (simp only [List.length_cons, List.length_nil] at hwidth; omega)
  have ht : tail = [] := by
    apply List.eq_nil_of_length_eq_zero
    simp only [List.length_cons] at hwidth
    omega
  subst tail
  nested_child_long_enter [d0, d1, d2, d3, d4, d5, d6], 7

theorem nestedChild_longList_eight_enter [RlpTierCHeapPlaced] (s0 : State)
    (first : UInt8) (field payload suffix : List UInt8) (p out slice : BitVec 64)
    (hwidth : field.length = 8)
    (hprefix : first.toNat = 247 + field.length)
    (hzero : field.head? ≠ some 0)
    (hsize : payload.length = bigEndian field) (hlarge : 56 ≤ payload.length)
    (hb : (first :: (field ++ (payload ++ suffix))).length < 2^64)
    (hpc : s0.pc = nestedChildPl10.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hx0 : s0.readReg64 .x0 = out) (hx1 : s0.readReg64 .x1 = slice) :
    SepWP (nestedChildPC10.rebase nestedChildPl10.base (fun _ => none)) (nestedChildPl10.base + 400#64) s0
      (inputBytes p (first :: (field ++ (payload ++ suffix))) ∗
        memRegion (s0.sp - 128#64) 128 ∗ (slice ↦₆₄ p) ∗
        ((slice + 8#64) ↦₆₄ BitVec.ofNat 64 (first :: (field ++ (payload ++ suffix))).length))
      (sepPost (fun sf => nestedChildEntryRegs s0 sf out slice payload.length)
        (inputBytes p (first :: (field ++ (payload ++ suffix))) ∗
          (slice ↦₆₄ (p + BitVec.ofNat 64 (1 + field.length + payload.length))) ∗
          ((slice + 8#64) ↦₆₄ BitVec.ofNat 64 suffix.length) ∗
          heapU8LoopLocals (s0.sp - 128#64) (p + BitVec.ofNat 64 (1 + field.length))
            1#64 0 0 payload.length ∗
          memRegion (s0.sp - 88#64) 40 ∗ nestedChildSaved (s0.sp - 128#64) s0)) := by
  rcases field with _ | ⟨d0, _ | ⟨d1, _ | ⟨d2, _ | ⟨d3, _ | ⟨d4, _ | ⟨d5, _ | ⟨d6, _ | ⟨d7, tail⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals try (simp only [List.length_cons, List.length_nil] at hwidth; omega)
  have ht : tail = [] := by
    apply List.eq_nil_of_length_eq_zero
    simp only [List.length_cons] at hwidth
    omega
  subst tail
  nested_child_long_enter [d0, d1, d2, d3, d4, d5, d6, d7], 8

end CaseStudies.AlloyRlp.Proofs
