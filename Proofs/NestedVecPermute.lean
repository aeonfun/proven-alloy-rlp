module

public import CaseStudies.AlloyRlp.Proofs.NestedVecHeader

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Rust Vec rows before the wrapper's same-layout map/collect. Child
allocation tokens and initialized byte buffers stay outside this assertion. -/
def nestedVecRustRows (record : BitVec 64) : List (BitVec 64 × BitVec 64 × BitVec 64) → SepProp
  | [] => emp
  | (capacity, data, length) :: rest =>
    ((record ↦₆₄ capacity) ∗ ((record + 8#64) ↦₆₄ data) ∗ ((record + 16#64) ↦₆₄ length)) ∗
      nestedVecRustRows (record + 24#64) rest

/-- Stable C OwnedBytes order, written in the existing descriptor allocation. -/
def nestedVecOwnedRows (record : BitVec 64) : List (BitVec 64 × BitVec 64 × BitVec 64) → SepProp
  | [] => emp
  | (capacity, data, length) :: rest =>
    ((record ↦₆₄ data) ∗ ((record + 8#64) ↦₆₄ length) ∗ ((record + 16#64) ↦₆₄ capacity)) ∗
      nestedVecOwnedRows (record + 24#64) rest

/-- Actual SIMD/scalar permutation of one descriptor; no bytes are copied to
a fresh allocation. The capacity word moves after the data/length pair. -/
theorem nestedVec_permute_step [RlpTierCHeapPlaced] (s0 : State)
    (record endPtr capacity data length : BitVec 64) (last : Bool)
    (hlast : (record + 24#64 == endPtr) = last)
    (hpc : s0.pc = nestedPl13.base + 564#64) (hrun : s0.status = .Running)
    (hx8 : s0.readReg64 .x8 = endPtr) (hx10 : s0.readReg64 .x10 = record) :
    SepWP (nestedPurePC13.rebase nestedPl13.base (fun _ => none))
      (nestedPl13.base + (if last then 596#64 else 564#64)) s0
      ((record ↦₆₄ capacity) ∗ ((record + 8#64) ↦₆₄ data) ∗ ((record + 16#64) ↦₆₄ length))
      (sepPost (fun sf => sf.readReg64 .x8 = endPtr ∧ sf.readReg64 .x9 = record + 24#64 ∧
        sf.readReg64 .x10 = record + 24#64 ∧ sf.sp = s0.sp ∧
        CalleeSavedPreserved s0 sf ∧ sf.readReg64 .lr = s0.readReg64 .lr ∧ sf.readReg64 .x1 = s0.readReg64 .x1 ∧ MallocngProcPreserved s0 sf)
        ((record ↦₆₄ data) ∗ ((record + 8#64) ↦₆₄ length) ∗ ((record + 16#64) ↦₆₄ capacity))) := by
  have h16 : record + 8#64 + 8#64 = record + 16#64 := by bv_arith
  simp only [Reg.x8, Reg.x10] at hx8 hx10
  unfold CalleeSavedPreserved MallocngProcPreserved
  cases last with
  | false =>
    have hne : record + 24#64 ≠ endPtr := by simpa only [beq_eq_false_iff_ne] using hlast
    simp only [Bool.false_eq_true, ↓reduceIte]
    wp_step
    wp_steps
    wp_done
  | true =>
    have he : record + 24#64 = endPtr := by simpa only [beq_iff_eq] using hlast
    simp only [↓reduceIte]
    wp_step
    wp_steps
    wp_done

/-- Complete real descriptor permutation for an arbitrary nonempty decoded
outer vector. Every owned child stays framed; the same outer allocation is
retained and rewritten in place to the reviewed stable C layout. -/
theorem nestedVec_permute_loop [RlpTierCHeapPlaced] (s0 : State)
    (children : List (BitVec 64 × BitVec 64 × BitVec 64)) (record : BitVec 64)
    (hne : children ≠ []) (hb : 24 * children.length < 2^64)
    (hpc : s0.pc = nestedPl13.base + 564#64) (hrun : s0.status = .Running)
    (hx8 : s0.readReg64 .x8 = record + BitVec.ofNat 64 (24 * children.length))
    (hx10 : s0.readReg64 .x10 = record) :
    let endPtr := record + BitVec.ofNat 64 (24 * children.length)
    SepWP (nestedPurePC13.rebase nestedPl13.base (fun _ => none)) (nestedPl13.base + 596#64) s0
      (nestedVecRustRows record children)
      (sepPost (fun sf => sf.readReg64 .x8 = endPtr ∧ sf.readReg64 .x9 = endPtr ∧
        sf.readReg64 .x10 = endPtr ∧ sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧
        sf.readReg64 .lr = s0.readReg64 .lr ∧ sf.readReg64 .x1 = s0.readReg64 .x1 ∧ MallocngProcPreserved s0 sf)
        (nestedVecOwnedRows record children)) := by
  dsimp only
  induction children generalizing s0 record with
  | nil => exact False.elim (hne rfl)
  | cons child rest ih =>
    obtain ⟨capacity, data, length⟩ := child
    have hlen : 24 * ((capacity, data, length) :: rest).length = 24 + 24 * rest.length := by simp; omega
    have hend : record + 24#64 + BitVec.ofNat 64 (24 * rest.length) =
        record + BitVec.ofNat 64 (24 * ((capacity, data, length) :: rest).length) := by rw [hlen]; bv_arith
    have hlast : (record + 24#64 == record + BitVec.ofNat 64 (24 * ((capacity, data, length) :: rest).length)) =
        decide (rest = []) := by
      by_cases he : rest = []
      · subst rest; simp
      · have hp := List.length_pos_iff.mpr he
        simp only [he, decide_false]
        simp only [List.length_cons] at hb ⊢
        apply beq_eq_false_iff_ne.mpr
        intro heq
        have hc := (BitVec.add_right_inj record).mp heq
        have hh := congrArg BitVec.toNat hc
        change 24 = (24 * (rest.length + 1)) % 2^64 at hh
        rw [Nat.mod_eq_of_lt hb] at hh
        omega
    have hs := nestedVec_permute_step s0 record
      (record + BitVec.ofNat 64 (24 * ((capacity, data, length) :: rest).length)) capacity data length
      (decide (rest = [])) hlast hpc hrun hx8 hx10
    apply SepWP.weaken_pre (P' :=
      ((record ↦₆₄ capacity) ∗ ((record + 8#64) ↦₆₄ data) ∗ ((record + 16#64) ↦₆₄ length)) ∗
        nestedVecRustRows (record + 24#64) rest) (Entails.refl _)
    refine SepWP.bind_sepPost hs (F := nestedVecRustRows (record + 24#64) rest) (Entails.refl _) ?_
    intro sm hpcm hrunm hm
    rcases hm with ⟨h8m, h9m, h10m, hspm, hcsm, hlrm, h1m, hprocm⟩
    by_cases he : rest = []
    · subst rest
      simp only [decide_true, ↓reduceIte] at hpcm
      apply SepWP.done hpcm hrunm
      refine ⟨⟨h8m, by simpa using h9m, by simpa using h10m, hspm, hcsm, hlrm, h1m, hprocm⟩, ?_⟩
      simp only [nestedVecRustRows, nestedVecOwnedRows, sepConj_emp]
      exact Entails.refl _
    · simp only [he, decide_false, Bool.false_eq_true, ↓reduceIte] at hpcm
      have ht := ih sm (record + 24#64) he (by omega) hpcm hrunm
        (by rw [hend]; exact h8m) h10m
      refine SepWP.done_sepPost ht
        (F := (record ↦₆₄ data) ∗ ((record + 8#64) ↦₆₄ length) ∗ ((record + 16#64) ↦₆₄ capacity))
        (by sep_entail) ?_ (by simp only [nestedVecOwnedRows]; sep_entail)
      intro sf _ _ hf
      rcases hf with ⟨h8f, h9f, h10f, hspf, hcsf, hlrf, h1f, hprocf⟩
      have hcs : CalleeSavedPreserved s0 sf := by unfold CalleeSavedPreserved at *; simp_all
      have hproc : MallocngProcPreserved s0 sf := by unfold MallocngProcPreserved at *; simp_all
      exact ⟨by simpa only [hend] using h8f, by simpa only [hend] using h9f,
        by simpa only [hend] using h10f, hspf.trans hspm, hcs, hlrf.trans hlrm, h1f.trans h1m, hproc⟩

end CaseStudies.AlloyRlp.Proofs
