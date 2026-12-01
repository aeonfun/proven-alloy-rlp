module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorBrkStep
public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorVmTotal

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib ProofLib.ProgramReflection ProofLib.GenPlacedFetches
open VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

abbrev tierCMetaGrowMpl [RlpTierCHeapPlaced] := nestedMpl

gen_block_fetches tierCMetaGrow 25 alloyRlpTierCHeapMultiLib RlpTierCHeapPlaced 190 rebase rho sub
  [284 → 300, 464 → 472]

/-- Exact local result of an actual in-body growing brk. The kernel may reject
the request normally; success transfers the newly zeroed bytes. Physical
conservation and no unrelated permission promotion hold on both outcomes. -/
def tierCAllocatorVmMetaGrowthPost (s0 : State) (newBrk : BitVec 64) (sf : State) : SepProp :=
  ∃∗ ok : Bool,
    ⌜MallocngProcPreserved s0 sf ∧
      sf.readReg64 .x0 = (if ok then newBrk else s0.brk) ∧
      sf.brk = (if ok then newBrk else s0.brk) ∧
      sf.mem.perm = (if ok then s0.mem.mapZero s0.brk (newBrk.toNat - s0.brk.toNat)
        else s0.mem).perm ∧
      sf.physMemAvail = (if ok then s0.physMemAvail - (newBrk.toNat - s0.brk.toNat)
        else s0.physMemAvail) ∧
      MallocngMappedDelta 1 (newBrk.toNat - s0.brk.toNat) s0.mem sf.mem ∧
      physPlusRw sf = physPlusRw s0 ∧ HeapRwUpgrade s0.mem sf.mem []⌝ ∗
    (if ok then s0.brk ↦ₛ List.replicate (newBrk.toNat - s0.brk.toNat) 0#8 else emp)

def tierCAllocatorVmMetaGrowthOom (s0 : State) (newBrk : BitVec 64) (sf : State) : SepProp :=
  ⌜sf.mem = s0.mem ∧ sf.physMemAvail = s0.physMemAvail ∧
    sf.fs = s0.fs ∧ sf.trace = s0.trace ∧ sf.sigActions = s0.sigActions ∧
    sf.physMemAvail < newBrk.toNat - s0.brk.toNat ∧ physPlusRw sf = physPlusRw s0⌝

/-- Either actual in-body growth SVC, with the exact success, rejection and
physical-OOM branches. The initial MOV setup or lazy-init query establishes
X8 and X0 in the respective callers below. -/
theorem tierCAllocatorVm_meta_grow_svc [RlpTierCHeapPlaced] (s0 : State)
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
        (Q ⊢ tierCAllocatorVmMetaGrowthPost s0 newBrk sf))
      (fun sf => tierCAllocatorVmMetaGrowthOom s0 newBrk sf) := by
  refine tierC_step_svc_brk_grow_physical (newBrk := newBrk)
    hpc hrun (by
      rcases hoff with rfl | rfl <;> simp [tierCMetaGrowPC25_rebase_fetch_0x124,
        tierCMetaGrowPC25_rebase_fetch_0x1d0])
    hx0 hne hmin hlt halOld halNew hx8 ?_ ?_ ?_
  · intro m' hfit hmap hmem hdelta hphys hconserve
    subst m'
    apply SepWP.done (by simp [arm64_norm]) (by simp [arm64_norm, hrun])
    refine ⟨by simp [arm64_norm], ?_, ?_⟩
    · simp [CalleeSavedPreserved, arm64_norm]
    · refine Entails.trans ?_ (Entails.sepExists_intro true)
      apply Entails.pure_right
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp [MallocngProcPreserved, arm64_norm]
      · simp [arm64_norm]
      · rfl
      · rfl
      · rfl
      · simpa only [arm64_norm] using hdelta
      · simpa only [physPlusRw, arm64_norm] using hconserve
      · exact heapRwUpgrade_mapZero _ _ _ []
      simp only [↓reduceIte, sepConj_emp]
      exact Entails.refl _
  · apply SepWP.done (by simp [arm64_norm]) (by simp [arm64_norm, hrun])
    refine ⟨by simp [arm64_norm], ?_, ?_⟩
    · simp [CalleeSavedPreserved, arm64_norm]
    · refine Entails.trans ?_ (Entails.sepExists_intro false)
      apply Entails.pure_right
      refine ⟨?_, ?_, rfl, rfl, rfl, ?_, ?_, ?_⟩
      · simp [MallocngProcPreserved, arm64_norm]
      · simp [arm64_norm]
      · exact ⟨[], by simp, by simp, fun a hm => Or.inl hm⟩
      · rfl
      · exact heapRwUpgrade_of_perm _ _ [] (fun _ => rfl)
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact Entails.refl _
  · intro hshort R hm
    apply Satisfies.pure_intro
    · exact ⟨rfl, rfl, rfl, rfl, rfl, hshort, rfl⟩
    · simpa only [emp_sepConj] using hm

/-- The real metadata-body MOV X8,#SYS_BRK/MOV X0,X22/SVC at +284..292.
The successful mapping, recoverable rejection and genuine physical OOM are
all derived from the standard handler, with no syscall-policy premise. -/
theorem tierCAllocatorVm_meta_grow [RlpTierCHeapPlaced] (s0 : State) (newBrk : BitVec 64)
    (hpc : s0.pc = tierCMetaGrowPl25.base + 284#64) (hrun : s0.status = .Running)
    (hx22 : s0.readReg64 .x22 = newBrk)
    (hne : newBrk ≠ 0#64) (hmin : s0.brkStart.toNat ≤ newBrk.toNat)
    (hlt : s0.brk.toNat < newBrk.toNat)
    (halOld : 4096 ∣ s0.brk.toNat) (halNew : 4096 ∣ newBrk.toNat) :
    SepWP (tierCMetaGrowPC25.rebase tierCMetaGrowPl25.base (fun _ => none))
      (tierCMetaGrowPl25.base + 296#64) s0 emp
      (fun sf Q => sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧
        (Q ⊢ tierCAllocatorVmMetaGrowthPost s0 newBrk sf))
      (fun sf => tierCAllocatorVmMetaGrowthOom s0 newBrk sf) := by
  simp only [Reg.x22] at hx22
  wp_step; wp_step
  have hcall := tierCAllocatorVm_meta_grow_svc
    (((s0.writeReg64 .x8 214#64).writeReg64 .x0 newBrk).setPC
      (tierCMetaGrowPl25.base + 292#64)) newBrk 292 (Or.inl rfl)
    (by simp [arm64_norm]) (by simp [arm64_norm, hrun])
    (by simp [arm64_norm]) (by simp [arm64_norm, SYS_BRK])
    hne hmin hlt halOld halNew
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hcall
  refine SepWP.mono hcall ?_ ?_
  · intro sf Q hpcf hrunf hp
    refine ⟨hp.1, ?_, ?_⟩
    · simpa only [CalleeSavedPreserved, arm64_norm] using hp.2.1
    · simpa only [tierCAllocatorVmMetaGrowthPost, MallocngProcPreserved, physPlusRw,
        arm64_norm] using hp.2.2
  · intro sf R hstatus hm
    simpa only [tierCAllocatorVmMetaGrowthOom, physPlusRw, arm64_norm] using hm

/-- Every normal result of the original in-body growth conserves physical
bytes and forbids promotion of unrelated mapped bytes, under any frame. -/
theorem tierCAllocatorVm_meta_growth_accounting (s0 sf : State) (newBrk : BitVec 64)
    (R : SepProp) (ivs : List (BitVec 64 × Nat))
    (hm : sf.mem ⊨ tierCAllocatorVmMetaGrowthPost s0 newBrk sf ∗ R) :
    physPlusRw sf = physPlusRw s0 ∧ HeapRwUpgrade s0.mem sf.mem ivs := by
  simp only [tierCAllocatorVmMetaGrowthPost, sepExists_sepConj_left, satisfies_sepExists] at hm
  obtain ⟨ok, hm⟩ := hm
  simp only [sepConj_assoc, satisfies_pure_sepConj] at hm
  rcases hm.1 with ⟨_, _, _, _, _, _, hc, hu⟩
  refine ⟨hc, ?_⟩
  intro a hmap hrw
  rcases hu a hmap hrw with hold | hin
  · exact Or.inl hold
  · obtain ⟨iv, hiv, _⟩ := hin
    simp at hiv

/-- Local physical room excludes precisely the actual brk-growth OOM.
Kernel rejection remains a normal returned outcome. -/
theorem tierCAllocatorVm_meta_growth_oom_false (s0 sf : State) (newBrk : BitVec 64)
    (R : SepProp) (hreserve : newBrk.toNat - s0.brk.toNat ≤ s0.physMemAvail)
    (hm : sf.mem ⊨ tierCAllocatorVmMetaGrowthOom s0 newBrk sf ∗ R) : False := by
  simp only [tierCAllocatorVmMetaGrowthOom, satisfies_pure_sepConj] at hm
  rcases hm.1 with ⟨_, hf, _, _, _, hshort, _⟩
  omega

/-- Both genuine in-body growth SVCs return under their local physical bound,
including normal kernel rejection. No virtual gap or allocation-success
assumption is added; the handler retains its own checks. -/
theorem tierCAllocatorVm_meta_grow_svc_total [RlpTierCHeapPlaced] (s0 : State)
    (newBrk : BitVec 64) (off : Nat) (hoff : off = 292 ∨ off = 464)
    (hpc : s0.pc = tierCMetaGrowPl25.base + BitVec.ofNat 64 off)
    (hrun : s0.status = .Running)
    (hx0 : s0.readReg64 .x0 = newBrk) (hx8 : s0.readReg64 .x8 = SYS_BRK)
    (hne : newBrk ≠ 0#64) (hmin : s0.brkStart.toNat ≤ newBrk.toNat)
    (hlt : s0.brk.toNat < newBrk.toNat)
    (halOld : 4096 ∣ s0.brk.toNat) (halNew : 4096 ∣ newBrk.toNat)
    (hreserve : newBrk.toNat - s0.brk.toNat ≤ s0.physMemAvail) :
    SepWP (tierCMetaGrowPC25.rebase tierCMetaGrowPl25.base (fun _ => none))
      (tierCMetaGrowPl25.base + BitVec.ofNat 64 off + 4#64) s0 emp
      (fun sf Q => sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧
        (Q ⊢ tierCAllocatorVmMetaGrowthPost s0 newBrk sf)) := by
  exact tierCAllocatorVm_without_oom
    (tierCAllocatorVm_meta_grow_svc s0 newBrk off hoff hpc hrun hx0 hx8 hne hmin hlt halOld halNew)
    (fun sf R hm => tierCAllocatorVm_meta_growth_oom_false s0 sf newBrk R hreserve hm)

end CaseStudies.AlloyRlp.Proofs
