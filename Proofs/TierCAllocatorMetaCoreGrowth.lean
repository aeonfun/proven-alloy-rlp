module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorMetaExhausted
public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorMetaGrowth

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Actual growth result before context commit/activation. The original core
is still owned. Successful growth additionally supplies its real fit/canMap
checks, derived disjointness from every current dynamic region, and the exact
new zero page; ordinary kernel rejection retains just the original core. -/
def tierCAllocatorMetaCoreGrowthPost [RlpTierCHeapPlaced]
    (s0 : State) (inflight : Nat) (γ : GhostName) (brkStart : BitVec 64)
    (liveCost peakCost : Nat) (st : MallocngSt) (sf : State) (Q : SepProp) : Prop :=
  let A := mallocngAddrsOfPlacement
    (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
  let core := MallocngCoreStInflightA inflight γ A brkStart s0.brk liveCost peakCost st
  let newBrk := s0.brk + 4096#64
  ∃ ok : Bool,
    sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧ MallocngProcPreserved s0 sf ∧
    sf.readReg64 .x0 = (if ok then newBrk else s0.brk) ∧
    sf.brk = (if ok then newBrk else s0.brk) ∧
    sf.mem.perm = (if ok then s0.mem.mapZero s0.brk 4096 else s0.mem).perm ∧
    sf.physMemAvail = (if ok then s0.physMemAvail - 4096 else s0.physMemAvail) ∧
    physPlusRw sf = physPlusRw s0 ∧
    (if ok then
      newBrk.toNat ≤ 2^48 ∧ s0.mem.canMap s0.brk 4096 = true ∧
      (∀ r ∈ dynamicRootRegions st, DisjointRegions r.1 r.2 s0.brk 4096) ∧
      (Q ⊢ (s0.brk ↦ₛ List.replicate 4096 0#8) ∗ core)
    else Q ⊢ core)

/-- The real first growth SVC over the whole current concrete core. Every
alignment/break bound comes from WF. The actual kernel guard and that core's
ownership prove new-page disjointness, including unrelated reserved mappings;
no independent disjointness or successful-allocation premise is introduced. -/
theorem tierCAllocatorVm_meta_core_grow_svc [RlpTierCHeapPlaced]
    (s0 : State) (inflight : Nat) (γ : GhostName) (brkStart : BitVec 64)
    (liveCost peakCost : Nat) (st : MallocngSt)
    (hw : MallocngWFInflight inflight (nestedMpl.base 20) brkStart s0.brk liveCost peakCost st)
    (hbrkStart : s0.brkStart = brkStart)
    (hpc : s0.pc = tierCMetaGrowPl25.base + 292#64) (hrun : s0.status = .Running)
    (hx0 : s0.readReg64 .x0 = s0.brk + 4096#64)
    (hx8 : s0.readReg64 .x8 = SYS_BRK) :
    let A := mallocngAddrsOfPlacement
      (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
    SepWP (tierCMetaGrowPC25.rebase tierCMetaGrowPl25.base (fun _ => none))
      (tierCMetaGrowPl25.base + 296#64) s0
      (MallocngCoreStInflightA inflight γ A brkStart s0.brk liveCost peakCost st)
      (tierCAllocatorMetaCoreGrowthPost s0 inflight γ brkStart liveCost peakCost st)
      (fun sf => tierCAllocatorVmMetaGrowthOom s0 (s0.brk + 4096#64) sf) := by
  dsimp only
  have hbounds := hw.brk_bounds
  have hnewNat : (s0.brk + 4096#64).toNat = s0.brk.toNat + 4096 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hlen : (s0.brk + 4096#64).toNat - s0.brk.toNat = 4096 := by omega
  have hne : s0.brk + 4096#64 ≠ 0#64 := by
    intro hz
    rw [hz] at hnewNat
    contradiction
  have hmin : s0.brkStart.toNat ≤ (s0.brk + 4096#64).toNat := by
    rw [hbrkStart, hnewNat]
    omega
  have halt : 4096 ∣ s0.brk.toNat := Nat.dvd_of_mod_eq_zero hbounds.2.2.1
  have halnew : 4096 ∣ (s0.brk + 4096#64).toNat := by
    rw [hnewNat]
    exact Nat.dvd_add halt (Nat.dvd_refl _)
  apply SepWP.with_sat
  rintro ⟨R, hm⟩
  let A := mallocngAddrsOfPlacement
    (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
  let rest := ⌜MallocngWFInflight inflight A.base brkStart s0.brk liveCost peakCost st⌝ ∗
    MallocngLiveAuth γ st.liveMap ∗ (A.ctx ↦ₛ st.ctx.toBytes) ∗
    (A.lock ↦₃₂ 0#32) ∗ (A.replaced ↦₃₂ 0#32) ∗ (A.aaReplaced ↦₃₂ 0#32) ∗
    ((A.libc + 8#64) ↦₆₄ st.auxvPtr) ∗ MallocngAuxvState γ st.auxvPtr st.auxvSnap ∗ R
  have hmDom : s0.mem ⊨ ByteMap st.masterDom (OwnedRwByte st) st.byteVal ∗
      ProtNoneByteMap st.masterDom (OwnedProtNoneByte st) st.byteVal ∗
      MappedSet st.masterDom (OwnedMappedByte st) ∗ rest := by
    apply Satisfies.of_entails hm
    dsimp only [MallocngCoreStInflightA, rest]
    sep_entail
  refine tierC_step_svc_brk_grow_physical (newBrk := s0.brk + 4096#64)
    hpc hrun (by simp [tierCMetaGrowPC25_rebase_fetch_0x124]) hx0 hne hmin
    (by omega) halt halnew hx8 ?_ ?_ ?_
  · intro m' hfit hmap hmem hdelta hphys hconserve
    have hfitPage : s0.brk.toNat + 4096 ≤ 2^48 := by omega
    have hmapPage : s0.mem.canMap s0.brk 4096 = true := by simpa only [hlen] using hmap
    have hdisj := disjoint_dynamicRootRegions_of_canMap hw hmapPage halt
      (by decide) hfitPage hmDom
    subst m'
    apply SepWP.done (by simp [arm64_norm]) (by simp [arm64_norm, hrun])
    refine ⟨true, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [arm64_norm]
    · simp [CalleeSavedPreserved, arm64_norm]
    · simp [MallocngProcPreserved, arm64_norm]
    · simp [arm64_norm]
    · simp [arm64_norm]
    · rw [hlen]
      rfl
    · rw [hlen]
      rfl
    · simpa only [arm64_norm, hlen] using hconserve
    · exact ⟨hfit, hmapPage, hdisj, by simpa only [hlen] using Entails.refl _⟩
  · apply SepWP.done (by simp [arm64_norm]) (by simp [arm64_norm, hrun])
    refine ⟨false, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [arm64_norm]
    · simp [CalleeSavedPreserved, arm64_norm]
    · simp [MallocngProcPreserved, arm64_norm]
    · simp [arm64_norm]
    · simp [arm64_norm]
    · rfl
    · rfl
    · rfl
    · exact Entails.refl _
  · intro hshort R' hm'
    simp only [tierCAllocatorVmMetaGrowthOom, arm64_norm, satisfies_pure_sepConj]
    exact ⟨⟨hshort, rfl⟩, Satisfies.of_sep_right hm'⟩

/-- The original MOV X8/MOV X0 setup reaches the real SVC with all current
core ownership and returns its success/rejection/disjointness certificate. -/
theorem tierCAllocatorVm_meta_core_grow [RlpTierCHeapPlaced]
    (s0 : State) (inflight : Nat) (γ : GhostName) (brkStart : BitVec 64)
    (liveCost peakCost : Nat) (st : MallocngSt)
    (hw : MallocngWFInflight inflight (nestedMpl.base 20) brkStart s0.brk liveCost peakCost st)
    (hbrkStart : s0.brkStart = brkStart)
    (hpc : s0.pc = tierCMetaGrowPl25.base + 284#64) (hrun : s0.status = .Running)
    (hx22 : s0.readReg64 .x22 = s0.brk + 4096#64) :
    let A := mallocngAddrsOfPlacement
      (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
    SepWP (tierCMetaGrowPC25.rebase tierCMetaGrowPl25.base (fun _ => none))
      (tierCMetaGrowPl25.base + 296#64) s0
      (MallocngCoreStInflightA inflight γ A brkStart s0.brk liveCost peakCost st)
      (tierCAllocatorMetaCoreGrowthPost s0 inflight γ brkStart liveCost peakCost st)
      (fun sf => tierCAllocatorVmMetaGrowthOom s0 (s0.brk + 4096#64) sf) := by
  dsimp only
  simp only [Reg.x22] at hx22
  wp_step; wp_step
  have hcall := tierCAllocatorVm_meta_core_grow_svc
    (((s0.writeReg64 .x8 214#64).writeReg64 .x0 (s0.brk + 4096#64)).setPC
      (tierCMetaGrowPl25.base + 292#64)) inflight γ brkStart liveCost peakCost st hw hbrkStart
    (by simp [arm64_norm]) (by simp [arm64_norm, hrun])
    (by simp [arm64_norm]) (by simp [arm64_norm, SYS_BRK])
  refine SepWP.mono hcall ?_ ?_
  · intro sf Q _ _ hp
    simpa only [tierCAllocatorMetaCoreGrowthPost, CalleeSavedPreserved,
      MallocngProcPreserved, physPlusRw, arm64_norm] using hp
  · intro sf R hstatus hm
    simpa only [tierCAllocatorVmMetaGrowthOom, physPlusRw, arm64_norm] using hm


/-- A current physical page reserve excludes precisely the actual growth OOM;
normal kernel rejection, its retained old core and the reserve fallback remain
possible. No allocation-success premise is used. -/
theorem tierCAllocatorVm_meta_core_grow_total [RlpTierCHeapPlaced]
    (s0 : State) (inflight : Nat) (γ : GhostName) (brkStart : BitVec 64)
    (liveCost peakCost : Nat) (st : MallocngSt)
    (hw : MallocngWFInflight inflight (nestedMpl.base 20) brkStart s0.brk liveCost peakCost st)
    (hbrkStart : s0.brkStart = brkStart)
    (hpc : s0.pc = tierCMetaGrowPl25.base + 284#64) (hrun : s0.status = .Running)
    (hx22 : s0.readReg64 .x22 = s0.brk + 4096#64)
    (hreserve : 4096 ≤ s0.physMemAvail) :
    let A := mallocngAddrsOfPlacement
      (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
    SepWP (tierCMetaGrowPC25.rebase tierCMetaGrowPl25.base (fun _ => none))
      (tierCMetaGrowPl25.base + 296#64) s0
      (MallocngCoreStInflightA inflight γ A brkStart s0.brk liveCost peakCost st)
      (tierCAllocatorMetaCoreGrowthPost s0 inflight γ brkStart liveCost peakCost st) := by
  have hnewNat : (s0.brk + 4096#64).toNat = s0.brk.toNat + 4096 := by
    have hb := hw.brk_bounds
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  exact tierCAllocatorVm_without_oom
    (tierCAllocatorVm_meta_core_grow s0 inflight γ brkStart liveCost peakCost st hw hbrkStart
      hpc hrun hx22)
    (fun sf R hm => tierCAllocatorVm_meta_growth_oom_false s0 sf (s0.brk + 4096#64) R
      (by rw [hnewNat]; omega) hm)

end CaseStudies.AlloyRlp.Proofs
