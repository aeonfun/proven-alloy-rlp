module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorMetaGrowth

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 2000000
set_option Elab.async false

/-- Actual growing-brk result retaining fresh mapping reservations, accepted
kernel bounds/canMap/physical guard, and exact new zero-byte ownership. -/
def tierCAllocatorVmMetaMappedGrowthPost (s0 : State) (newBrk : BitVec 64) (sf : State) : SepProp :=
  ∃∗ ok : Bool,
    ⌜MallocngProcPreserved s0 sf ∧
      sf.readReg64 .x0 = (if ok then newBrk else s0.brk) ∧
      sf.brk = (if ok then newBrk else s0.brk) ∧
      sf.mem.perm = (if ok then s0.mem.mapZero s0.brk (newBrk.toNat - s0.brk.toNat)
        else s0.mem).perm ∧
      sf.physMemAvail = (if ok then s0.physMemAvail - (newBrk.toNat - s0.brk.toNat)
        else s0.physMemAvail) ∧
      MallocngMappedDelta 1 (newBrk.toNat - s0.brk.toNat) s0.mem sf.mem ∧
      physPlusRw sf = physPlusRw s0 ∧ HeapRwUpgrade s0.mem sf.mem [] ∧
      (if ok then newBrk.toNat ≤ 2^48 ∧
        s0.mem.canMap s0.brk (newBrk.toNat - s0.brk.toNat) = true ∧
        newBrk.toNat - s0.brk.toNat ≤ s0.physMemAvail else True)⌝ ∗
    (if ok then (s0.brk ↦ₛ List.replicate (newBrk.toNat - s0.brk.toNat) 0#8) ∗
      memMapped s0.brk (newBrk.toNat - s0.brk.toNat) else emp)

/-- Either actual in-body growth SVC, with the exact success, rejection and
physical-OOM branches. The initial MOV setup or lazy-init query establishes
X8 and X0 in the respective callers below. -/
theorem tierCAllocatorVm_meta_grow_svc_mapped [RlpTierCHeapPlaced] (s0 : State)
    (newBrk : BitVec 64) (off : Nat) (hoff : off = 292 ∨ off = 464)
    (hpc : s0.pc = tierCMetaGrowPl25.base + BitVec.ofNat 64 off)
    (hrun : s0.status = .Running)
    (hx0 : s0.readReg64 .x0 = newBrk) (hx8 : s0.readReg64 .x8 = SYS_BRK)
    (hne : newBrk ≠ 0#64) (hmin : s0.brkStart.toNat ≤ newBrk.toNat)
    (hlt : s0.brk.toNat < newBrk.toNat)
    (halOld : 4096 ∣ s0.brk.toNat) (halNew : 4096 ∣ newBrk.toNat) :
    SepWP (tierCMetaGrowPC25.rebase tierCMetaGrowPl25.base (fun _ => none))
      (tierCMetaGrowPl25.base + BitVec.ofNat 64 off + 4#64) s0 emp
      (fun sf Q => sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧
        sf.readReg64 .x1 = s0.readReg64 .x1 ∧ (Q ⊢ tierCAllocatorVmMetaMappedGrowthPost s0 newBrk sf))
      (fun sf => tierCAllocatorVmMetaGrowthOom s0 newBrk sf) := by
  refine tierC_step_svc_brk_grow_physical_mapped (newBrk := newBrk)
    hpc hrun (by
      rcases hoff with rfl | rfl <;> simp [tierCMetaGrowPC25_rebase_fetch_0x124,
        tierCMetaGrowPC25_rebase_fetch_0x1d0])
    hx0 hne hmin hlt halOld halNew hx8 ?_ ?_ ?_
  · intro m' hfit hmap hmem hdelta hphys hconserve
    subst m'
    apply SepWP.done (by simp [arm64_norm]) (by simp [arm64_norm, hrun])
    refine ⟨by simp [arm64_norm], ?_, by simp [arm64_norm], ?_⟩
    · simp [CalleeSavedPreserved, arm64_norm]
    · refine Entails.trans ?_ (Entails.sepExists_intro true)
      apply Entails.pure_right
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp [MallocngProcPreserved, arm64_norm]
      · simp [arm64_norm]
      · rfl
      · rfl
      · rfl
      · simpa only [arm64_norm] using hdelta
      · simpa only [physPlusRw, arm64_norm] using hconserve
      · exact heapRwUpgrade_mapZero _ _ _ []
      · exact ⟨hfit, hmap, hphys⟩
      simp only [↓reduceIte, sepConj_emp]
      exact Entails.refl _
  · apply SepWP.done (by simp [arm64_norm]) (by simp [arm64_norm, hrun])
    refine ⟨by simp [arm64_norm], ?_, by simp [arm64_norm], ?_⟩
    · simp [CalleeSavedPreserved, arm64_norm]
    · refine Entails.trans ?_ (Entails.sepExists_intro false)
      apply Entails.pure_right
      refine ⟨?_, ?_, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
      · simp [MallocngProcPreserved, arm64_norm]
      · simp [arm64_norm]
      · exact ⟨[], by simp, by simp, fun a hm => Or.inl hm⟩
      · rfl
      · exact heapRwUpgrade_of_perm _ _ [] (fun _ => rfl)
      · trivial
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact Entails.refl _
  · intro hshort R hm
    apply Satisfies.pure_intro
    · exact ⟨rfl, rfl, rfl, rfl, rfl, hshort, rfl⟩
    · simpa only [emp_sepConj] using hm

end CaseStudies.AlloyRlp.Proofs
