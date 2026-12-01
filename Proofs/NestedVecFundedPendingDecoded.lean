module

public import CaseStudies.AlloyRlp.Proofs.NestedVecFundedDecodedLayout

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Exact non-growing insertion in the recursive decoded-child ownership,
with the pending child allocation and all spare outer rows retained. -/
theorem nestedVec_pending_push_decoded_tight [RlpTierCHeapPlaced] (γ : GhostName)
    (A : VerifiedLibraries.Mallocng.MallocngAddrs) (s0 : State)
    (children : List (List UInt8 × TierCAllocation)) (values : List UInt8) (a : TierCAllocation)
    (p data tp brkStart : BitVec 64) (capacity remaining : Nat) (b : MallocngBudget)
    (ivs : List (BitVec 64 × Nat)) (hroom : children.length < capacity)
    (hcap : 24 * capacity < 2^64) (hb : remaining < 2^64)
    (hpc : s0.pc = nestedPl13.base + 364#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hx20 : s0.readReg64 .x20 = 24#64)
    (hx23 : s0.readReg64 .x23 = BitVec.ofNat 64 a.capacity)
    (hx24 : s0.readReg64 .x24 = BitVec.ofNat 64 children.length)
    (hx25 : s0.readReg64 .x25 = BitVec.ofNat 64 values.length)
    (hx26 : s0.readReg64 .x26 = a.data) :
    SepWP (nestedPC13.rebase nestedPl13.base (fun _ => none))
      (nestedPl13.base + (if remaining = 0 then 528#64 else 396#64)) s0
      (nestedVecLoopLocals s0.sp p data capacity children.length remaining ∗
        (nestedDecodedChildren mallocngIface γ data children ∗ nestedDecodedOuterTight γ data capacity children.length) ∗
        nestedChildGrowOld mallocngIface γ a.data a.capacity (values.map UInt8.toBitVec) ∗
        MallocngEnv mallocngIface γ A tp brkStart b ivs s0)
      (fun sf Q => sf.readReg64 .x24 = BitVec.ofNat 64 (children.length + 1) ∧
        nestedVecLoopStable s0 sf ∧ ProofLib.NonSyscallPreserved s0 sf ∧
        (Q ⊢ nestedVecLoopLocals s0.sp p data capacity (children.length + 1) remaining ∗
          nestedDecodedChildren mallocngIface γ data (children ++ [(values, a)]) ∗
          nestedDecodedOuterTight γ data capacity (children.length + 1) ∗
          MallocngEnv mallocngIface γ A tp brkStart b ivs sf)) := by
  rw [nestedDecodedOuter_growth_tight γ data children capacity (by omega)]
  have hpos : capacity ≠ 0 := by omega
  rw [if_neg hpos]
  apply SepWP.weaken_pre (P' :=
    ⌜(MallocngTightInitBlock γ 16).pureWf data (24 * capacity, nestedDecodedRustBytes children)⌝ ∗
      ((nestedVecLoopLocals s0.sp p data capacity children.length remaining ∗
        (MallocngTightInitBlock γ 16).interp data (24 * capacity, nestedDecodedRustBytes children) ∗
        MallocngEnv mallocngIface γ A tp brkStart b ivs s0) ∗
        nestedDecodedTokens mallocngIface γ (children ++ [(values, a)]))) (by
      rw [nestedDecodedTokens_append]
      simp only [nestedDecodedTokens, List.map_cons, List.map_nil, sepAll_cons, sepAll_nil, sepConj_emp]
      sep_entail)
  apply SepWP.pure_elim
  intro hwf
  have hp := nestedVec_pending_push_tight γ A s0 values a p data tp brkStart capacity children.length
    remaining (nestedDecodedRustBytes children) b ivs (nestedDecodedRustBytes_length children) hwf
    hroom hcap hb hpc hrun hsp hx20 hx23 hx24 hx25 hx26
  refine SepWP.mono (heapVecU8_frame hp (F := nestedDecodedTokens mallocngIface γ (children ++ [(values, a)]))) ?_
  intro sf R hpcf hrunf hf
  rcases hf with ⟨_, ⟨h24f, hstable, hvm, hwff, hR⟩, hframe⟩
  have hloop : nestedVecLoopStable s0 sf := by
    unfold nestedVecLoopStable nestedVecPushStable MallocngProcPreserved at *
    simp_all
  refine ⟨h24f, hloop, hvm, Entails.trans hframe ?_⟩
  apply Entails.trans (sepConj_mono_left hR)
  have hnew : (MallocngTightInitBlock γ 16).pureWf data
      (24 * capacity, nestedDecodedRustBytes children ++ nestedDecodedRustBytes [(values, a)]) := by
    refine ⟨hwf.1, hwf.2.1, hwf.2.2.1, ?_⟩
    simp only [List.length_append, nestedDecodedRustBytes_length, List.length_cons,
      List.length_nil, Nat.reduceAdd, Nat.mul_one]
    omega
  have he := nestedDecodedOuter_growth_tight γ data (children ++ [(values, a)]) capacity (by simp; omega)
  rw [nestedDecodedRustBytes_append] at he
  have hmem : (MallocngTightInitBlock γ 16).interp data
        (24 * capacity, nestedDecodedRustBytes children ++ nestedDecodedRustBytes [(values, a)]) ∗
        nestedDecodedTokens mallocngIface γ (children ++ [(values, a)]) ⊢
      nestedDecodedChildren mallocngIface γ data (children ++ [(values, a)]) ∗
        nestedDecodedOuterTight γ data capacity (children.length + 1) := by
    simp only [List.length_append, List.length_cons, List.length_nil, Nat.reduceAdd] at he
    rw [he]
    simp only [hpos, ↓reduceIte]
    apply Entails.trans (Entails.pure_right hnew (Entails.refl _))
    try dsimp only [MallocngTightInitBlock]
    simp only [List.length_append]
    sep_entail
  apply Entails.trans (Q :=
    ((MallocngTightInitBlock γ 16).interp data
      (24 * capacity, nestedDecodedRustBytes children ++ nestedDecodedRustBytes [(values, a)]) ∗
      nestedDecodedTokens mallocngIface γ (children ++ [(values, a)])) ∗
      nestedVecLoopLocals s0.sp p data capacity (children.length + 1) remaining ∗
      MallocngEnv mallocngIface γ A tp brkStart b ivs sf) (by dsimp only [MallocngTightInitBlock]; sep_entail)
  apply Entails.trans (sepConj_mono_left hmem)
  sep_entail

end CaseStudies.AlloyRlp.Proofs
