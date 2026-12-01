module

public import CaseStudies.AlloyRlp.Proofs.NestedVecPermuteModel

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

def nestedVecPermuteStable (s0 sf : State) : Prop :=
  sf.sp = s0.sp ∧ sf.readReg64 .fp = s0.readReg64 .fp ∧ sf.readReg64 .lr = s0.readReg64 .lr ∧
    sf.readReg64 .x19 = s0.readReg64 .x19 ∧ sf.readReg64 .x20 = s0.readReg64 .x20 ∧
    sf.readReg64 .x21 = s0.readReg64 .x21 ∧ sf.readReg64 .x22 = s0.readReg64 .x22 ∧
    sf.readReg64 .x24 = s0.readReg64 .x24 ∧ sf.readReg64 .x26 = s0.readReg64 .x26 ∧
    sf.readReg64 .x27 = s0.readReg64 .x27 ∧ sf.readReg64 .x28 = s0.readReg64 .x28 ∧
    calleeSavedVRegs sf = calleeSavedVRegs s0 ∧ MallocngProcPreserved s0 sf

/-- Actual same-allocation collection setup, including empty outer input. -/
theorem pure_nestedVec_permute_enter [RlpTierCHeapPlaced] (s0 : State)
    (data capacity : BitVec 64) (length : Nat) (hb : length < 2^64)
    (hpc : s0.pc = nestedPl13.base + 532#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx20 : s0.readReg64 .x20 = data)
    (hx24 : s0.readReg64 .x24 = BitVec.ofNat 64 length) :
    SepWP (nestedPurePC13.rebase nestedPl13.base (fun _ => none))
      (nestedPl13.base + (if length = 0 then 600#64 else 564#64)) s0
      ((s0.sp + 8#64) ↦₆₄ capacity)
      (sepPost (fun sf => sf.readReg64 .x8 = data + BitVec.ofNat 64 (24 * length) ∧
        sf.readReg64 .x9 = data ∧ (length ≠ 0 → sf.readReg64 .x10 = data) ∧
        sf.readReg64 .x23 = capacity ∧ sf.readReg64 .x25 = data ∧
        sf.readReg64 .x1 = s0.readReg64 .x21 ∧ nestedVecPermuteStable s0 sf)
        ((s0.sp + 8#64) ↦₆₄ capacity)) := by
  have hm : BitVec.ofNat 64 length * 24#64 + data = data + BitVec.ofNat 64 (24 * length) := by bv_arith
  simp only [Reg.x20, Reg.x24] at hx20 hx24
  unfold nestedVecPermuteStable MallocngProcPreserved
  by_cases hz : length = 0
  · subst length
    simp only [↓reduceIte, ne_eq, not_true_eq_false, false_implies]
    wp_steps
    wp_done
  · have hnz : BitVec.ofNat 64 length ≠ 0#64 := by bv_arith
    simp only [hz, ne_eq, not_false_eq_true, true_implies, ↓reduceIte]
    wp_steps
    wp_done

/-- Fully consumed source rows skip the compiler's leftover-child cleanup.
The actual end pointer becomes the initialized output descriptor cursor. -/
theorem pure_nestedVec_permute_finish [RlpTierCHeapPlaced] (s0 : State)
    (endPtr : BitVec 64) (nonempty : Bool)
    (hpc : s0.pc = nestedPl13.base + (if nonempty then 596#64 else 600#64))
    (hrun : s0.status = .Running) (hx8 : s0.readReg64 .x8 = endPtr)
    (hx9 : s0.readReg64 .x9 = endPtr) (hx25 : nonempty = false → s0.readReg64 .x25 = endPtr) :
    SepWP (nestedPurePC13.rebase nestedPl13.base (fun _ => none)) (nestedPl13.base + 668#64) s0 emp
      (sepPost (fun sf => sf.readReg64 .x25 = endPtr ∧ sf.readReg64 .x23 = s0.readReg64 .x23 ∧
        sf.readReg64 .x1 = s0.readReg64 .x1 ∧ nestedVecPermuteStable s0 sf) emp) := by
  simp only [Reg.x8, Reg.x9] at hx8 hx9
  unfold nestedVecPermuteStable MallocngProcPreserved
  cases nonempty with
  | false =>
    have h25 := hx25 rfl
    simp only [Reg.x25] at h25
    simp only [Bool.false_eq_true, ↓reduceIte] at hpc
    wp_steps
    wp_done
  | true =>
    simp only [↓reduceIte] at hpc
    wp_steps
    wp_done

/-- Complete actual same-buffer descriptor collection, for every outer input.
All rows are permuted, no child is freed on this success path, and the spare
cleanup tail is excluded by the actual end-pointer equality. Child bytes and
allocation tokens may remain framed throughout this allocation-free segment. -/
theorem pure_nestedVec_permute [RlpTierCHeapPlaced] (s0 : State)
    (children : List (BitVec 64 × BitVec 64 × BitVec 64)) (data capacity : BitVec 64)
    (hb : 24 * children.length < 2^64)
    (hpc : s0.pc = nestedPl13.base + 532#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx20 : s0.readReg64 .x20 = data)
    (hx24 : s0.readReg64 .x24 = BitVec.ofNat 64 children.length) :
    SepWP (nestedPurePC13.rebase nestedPl13.base (fun _ => none)) (nestedPl13.base + 668#64) s0
      (((s0.sp + 8#64) ↦₆₄ capacity) ∗ nestedVecRustRows data children)
      (sepPost (fun sf => sf.readReg64 .x25 = data + BitVec.ofNat 64 (24 * children.length) ∧
        sf.readReg64 .x23 = capacity ∧ sf.readReg64 .x1 = s0.readReg64 .x21 ∧
        nestedVecPermuteStable s0 sf)
        (((s0.sp + 8#64) ↦₆₄ capacity) ∗ nestedVecOwnedRows data children)) := by
  have hp := pure_nestedVec_permute_enter s0 data capacity children.length (by omega)
    hpc hrun hsp hx20 hx24
  refine SepWP.bind_sepPost hp (F := nestedVecRustRows data children) (Entails.refl _) ?_
  intro sm hpcm hrunm hm
  rcases hm with ⟨h8m, h9m, h10m, h23m, h25m, h1m, hstablem⟩
  by_cases he : children = []
  · subst children
    simp only [List.length_nil, ↓reduceIte] at hpcm
    simp only [List.length_nil, Nat.mul_zero, BitVec.add_zero] at h8m
    have ht := pure_nestedVec_permute_finish sm data false hpcm hrunm h8m h9m (fun _ => h25m)
    refine SepWP.done_sepPost ht
      (F := (s0.sp + 8#64) ↦₆₄ capacity) (by simp only [nestedVecRustRows, sepConj_emp, emp_sepConj]; sep_entail)
      ?_ (by simp only [nestedVecOwnedRows, sepConj_emp, emp_sepConj]; sep_entail)
    intro sf _ _ hf
    rcases hf with ⟨h25f, h23f, h1f, hstablef⟩
    refine ⟨by simpa using h25f, h23f.trans h23m, h1f.trans h1m, ?_⟩
    unfold nestedVecPermuteStable MallocngProcPreserved at *
    simp_all
  · have hp : 0 < children.length := List.length_pos_iff.mpr he
    simp only [Nat.ne_of_gt hp, ↓reduceIte] at hpcm
    have hl := nestedVec_permute_loop sm children data he hb hpcm hrunm h8m (h10m (by omega))
    refine SepWP.bind_sepPost hl (F := (s0.sp + 8#64) ↦₆₄ capacity) (by sep_entail) ?_
    intro sn hpcn hrunn hn
    rcases hn with ⟨h8n, h9n, h10n, hspn, hcsn, hlrn, h1n, hprocn⟩
    have ht := pure_nestedVec_permute_finish sn (data + BitVec.ofNat 64 (24 * children.length)) true
      hpcn hrunn h8n h9n (by simp)
    refine SepWP.done_sepPost ht
      (F := ((s0.sp + 8#64) ↦₆₄ capacity) ∗ nestedVecOwnedRows data children)
      (by sep_entail) ?_ (by sep_entail)
    intro sf _ _ hf
    rcases hf with ⟨h25f, h23f, h1f, hstablef⟩
    have h23n : sn.readReg64 .x23 = capacity := by unfold CalleeSavedPreserved at hcsn; simp_all
    refine ⟨h25f, h23f.trans h23n, h1f.trans (h1n.trans h1m), ?_⟩
    unfold nestedVecPermuteStable CalleeSavedPreserved MallocngProcPreserved at *
    simp_all

/-- Standard-handler execution of the complete actual permutation against
exactly the reviewed C descriptor bytes. Child allocations stay framed, and
VM/permissions/physical availability are preserved by the real instructions. -/
theorem nestedVec_permute_reviewed [RlpTierCHeapPlaced] (s0 : State)
    (values : List (List UInt8)) (allocs : List TierCAllocation) (data capacity : BitVec 64)
    (ha : allocs.length = values.length) (hb : 24 * values.length < 2^64)
    (hpc : s0.pc = nestedPl13.base + 532#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx20 : s0.readReg64 .x20 = data)
    (hx24 : s0.readReg64 .x24 = BitVec.ofNat 64 values.length) :
    SepWP (nestedPC13.rebase nestedPl13.base (fun _ => none)) (nestedPl13.base + 668#64) s0
      (((s0.sp + 8#64) ↦₆₄ capacity) ∗ nestedVecRustRows data (nestedVecRowsOf values allocs))
      (sepPost (fun sf => ProofLib.NonSyscallPreserved s0 sf ∧
        sf.readReg64 .x25 = data + BitVec.ofNat 64 (24 * values.length) ∧
        sf.readReg64 .x23 = capacity ∧ sf.readReg64 .x1 = s0.readReg64 .x21 ∧
        nestedVecPermuteStable s0 sf)
        (((s0.sp + 8#64) ↦₆₄ capacity) ∗
          pointsToBytes data ((tierCNestedRecords values allocs).map UInt8.toBitVec))) := by
  have hl : (nestedVecRowsOf values allocs).length = values.length := by
    simp only [nestedVecRowsOf, List.length_map, List.length_zip, ha, Nat.min_self]
  have ht := pure_nestedVec_permute s0 (nestedVecRowsOf values allocs) data capacity
    (by simpa only [hl] using hb) hpc hrun hsp hx20 (by simpa only [hl] using hx24)
  have hs := SepWP.lift_noSyscalls
    (prog := nestedPC13.rebase nestedPl13.base (fun _ => none))
    (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _) ht
  refine SepWP.mono hs ?_
  intro sf Q hpcf hrunf hf
  rcases hf with ⟨hvm, hout, hQ⟩
  refine ⟨⟨hvm, by simpa only [hl] using hout⟩, ?_⟩
  simpa only [nestedVecOwnedRows_reviewed] using hQ

end CaseStudies.AlloyRlp.Proofs
