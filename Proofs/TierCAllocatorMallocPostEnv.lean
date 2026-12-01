module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorMallocEnvComplete

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

set_option maxHeartbeats 2000000
set_option Elab.async false

/-- Reassemble the exact real interface environment at the concrete successor.
The current intervals are indexed by its original CountIvs, with the actual
no-orphan transition to the original entry. -/
theorem tierCAllocatorMalloc_success_env [RlpTierCHeapPlaced]
    (γ : GhostName) (tp brkStart : BitVec 64) (b : MallocngBudget)
    (ivs : List (BitVec 64 × Nat)) (req : Nat) (s0 sf : State) (after : MallocngSt)
    (htp : sf.tpidrEl0 = tp) (hbrk : sf.brkStart = brkStart)
    (hNo : MallocngNoOrphanMappings ivs (dynamicRootRegions after) s0.mem sf.mem)
    (hi : MallocngCountIvsWF (mallocngAllocBudget true req b) (dynamicRootRegions after) after) :
    (MallocngRoTablesA tierCEnframeStoreAddrs ∗
      MallocngCoreStA γ tierCEnframeStoreAddrs brkStart sf.brk
        (mallocngAllocBudget true req b).liveCost (mallocngAllocBudget true req b).peakCost after ∗
      MallocngRuntime tierCEnframeStoreAddrs tp) ⊢
      MallocngPostEnv mallocngIface γ tierCEnframeStoreAddrs tp brkStart
        (mallocngAllocBudget true req b) ivs s0 sf := by
  unfold MallocngPostEnv
  apply Entails.sepExists_right (dynamicRootRegions after)
  apply Entails.pure_right hNo
  unfold MallocngEnv
  apply Entails.pure_right ⟨htp, hbrk⟩
  change _ ⊢ MallocngHeapImpl γ tierCEnframeStoreAddrs tp brkStart sf.brk (mallocngAllocBudget true req b) _
  rw [MallocngHeapImpl_eq, MallocngCoreImpl_eq]
  simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  apply Entails.sepExists_right after
  rw [propext ⟨fun _ => trivial, fun _ => hi⟩, pure_true, emp_sepConj]
  sep_entail

/-- Normalize the full real machine result into caller-owned initialized
bytes, generic real block token, exact next environment and all scratch.
No allocation accounting or outcome is postulated. -/
theorem tierCAllocatorMallocSuccessBody_postEnv [RlpTierCHeapPlaced]
    (γ : GhostName) (tp brkStart : BitVec 64) (b : MallocngBudget)
    (ivs : List (BitVec 64 × Nat)) (req : Nat) (s0 sf : State) :
    tierCAllocatorMallocSuccessBody γ tp brkStart b ivs req s0 sf ⊢
      ∃∗ bs : List (BitVec 8),
        ⌜MallocngBlockWf (sf.readReg64 .x0) req ∧ bs.length = req⌝ ∗
        stackFrame s0 704 ∗ MallocngBlockToken γ (sf.readReg64 .x0) req ∗
        ((sf.readReg64 .x0) ↦ₛ bs) ∗
        MallocngPostEnv mallocngIface γ tierCEnframeStoreAddrs tp brkStart
          (mallocngAllocBudget true req b) ivs s0 sf := by
  unfold tierCAllocatorMallocSuccessBody
  dsimp only
  simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  apply Entails.sepExists_elim
  intro p
  apply Entails.sepExists_elim
  intro bs
  apply Entails.sepExists_elim
  intro after
  rw [sepConj_comm (stackFrame s0 704) _]
  simp only [sepConj_assoc]
  apply Entails.pure_left
  rintro ⟨h0, htp, hbrk, hWf, hLen, hNo, hi, _⟩
  subst p
  apply Entails.sepExists_right bs
  apply Entails.pure_right ⟨hWf, hLen⟩
  have hEnv := tierCAllocatorMalloc_success_env γ tp brkStart b ivs req s0 sf after htp hbrk hNo hi
  apply Entails.trans (Q :=
    (MallocngRoTablesA tierCEnframeStoreAddrs ∗
      MallocngCoreStA γ tierCEnframeStoreAddrs brkStart sf.brk
        (mallocngAllocBudget true req b).liveCost (mallocngAllocBudget true req b).peakCost after ∗
      MallocngRuntime tierCEnframeStoreAddrs tp) ∗
    MallocngBlockTokenK γ (sf.readReg64 .x0) req 0 ∗ ((sf.readReg64 .x0) ↦ₛ bs) ∗ stackFrame s0 704)
    (by sep_entail)
  apply Entails.trans (sepConj_mono hEnv
    (sepConj_mono_left (mallocngBlockTokenK_to_token γ (sf.readReg64 .x0) req 0)))
  sep_entail

/-- Reassemble the actual next environment at the exact preserved roots.
Current physical/RW/mapping facts can index this same environment directly. -/
theorem tierCAllocatorMallocSuccessRoots_postEnv [RlpTierCHeapPlaced]
    (γ : GhostName) (tp brkStart : BitVec 64) (b : MallocngBudget)
    (ivs : List (BitVec 64 × Nat)) (req : Nat) (s0 sf : State) (roots : List (BitVec 64 × Nat)) :
    tierCAllocatorMallocSuccessRoots γ tp brkStart b ivs req s0 sf roots ⊢
      ∃∗ bs : List (BitVec 8),
        ⌜MallocngBlockWf (sf.readReg64 .x0) req ∧ bs.length = req ∧
          MallocngNoOrphanMappings ivs roots s0.mem sf.mem⌝ ∗
        stackFrame s0 704 ∗ MallocngBlockToken γ (sf.readReg64 .x0) req ∗
        ((sf.readReg64 .x0) ↦ₛ bs) ∗
        MallocngEnv mallocngIface γ tierCEnframeStoreAddrs tp brkStart
          (mallocngAllocBudget true req b) roots sf := by
  unfold tierCAllocatorMallocSuccessRoots
  dsimp only
  simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  apply Entails.sepExists_elim
  intro p
  apply Entails.sepExists_elim
  intro bs
  apply Entails.sepExists_elim
  intro after
  rw [sepConj_comm (stackFrame s0 704) _]
  simp only [sepConj_assoc]
  apply Entails.pure_left
  rintro ⟨h0, htp, hbrk, hWf, hLen, hNo, hi, hRoots, _⟩
  subst p
  subst roots
  apply Entails.sepExists_right bs
  apply Entails.pure_right ⟨hWf, hLen, hNo⟩
  have hEnv : (MallocngRoTablesA tierCEnframeStoreAddrs ∗
      MallocngCoreStA γ tierCEnframeStoreAddrs brkStart sf.brk
        (mallocngAllocBudget true req b).liveCost (mallocngAllocBudget true req b).peakCost after ∗
      MallocngRuntime tierCEnframeStoreAddrs tp) ⊢
      MallocngEnv mallocngIface γ tierCEnframeStoreAddrs tp brkStart
        (mallocngAllocBudget true req b) (dynamicRootRegions after) sf := by
    unfold MallocngEnv
    apply Entails.pure_right ⟨htp, hbrk⟩
    change _ ⊢ MallocngHeapImpl γ tierCEnframeStoreAddrs tp brkStart sf.brk (mallocngAllocBudget true req b) _
    rw [MallocngHeapImpl_eq, MallocngCoreImpl_eq]
    simp only [sepExists_sepConj_left, sepExists_sepConj_right]
    apply Entails.sepExists_right after
    rw [propext ⟨fun _ => trivial, fun _ => hi⟩, pure_true, emp_sepConj]
    sep_entail
  apply Entails.trans (Q :=
    (MallocngRoTablesA tierCEnframeStoreAddrs ∗
      MallocngCoreStA γ tierCEnframeStoreAddrs brkStart sf.brk
        (mallocngAllocBudget true req b).liveCost (mallocngAllocBudget true req b).peakCost after ∗
      MallocngRuntime tierCEnframeStoreAddrs tp) ∗
    MallocngBlockTokenK γ (sf.readReg64 .x0) req 0 ∗ ((sf.readReg64 .x0) ↦ₛ bs) ∗ stackFrame s0 704)
    (by sep_entail)
  apply Entails.trans (sepConj_mono hEnv
    (sepConj_mono_left (mallocngBlockTokenK_to_token γ (sf.readReg64 .x0) req 0)))
  sep_entail

end CaseStudies.AlloyRlp.Proofs
