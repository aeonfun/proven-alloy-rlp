module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorMetaMmap
public import CaseStudies.AlloyRlp.Proofs.TierCFundingResources

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

/-- Virtual room depends only on permissions, including arbitrary caller
mappings. The concrete contents of the owned heap and scratch do not matter. -/
theorem tierCAllocatorVm_gap_of_perm {m mf : Memory} {size : Nat}
    (hp : mf.perm = m.perm) (hg : MallocngHasGap m size) : MallocngHasGap mf size := by
  rcases hg with ⟨base, hmin, hal, hfit, hmap⟩
  refine ⟨base, hmin, hal, hfit, ?_⟩
  rw [Memory.canMap, Memory.allPerm_iff] at hmap ⊢
  intro i hi
  simpa only [hp] using hmap i hi

/-- A PROT_NONE reserve cannot run out of physical memory. Its actual
terminal branch is excluded by virtual room alone. -/
theorem tierCAllocatorVm_mmapReserve_oom_false (tp : BitVec 64) (errno : BitVec 32)
    (rawLen : Nat) (s0 sf : State) (R : SepProp)
    (hgap : MallocngHasGap s0.mem (pageAlignUp rawLen))
    (hm : sf.mem ⊨ (tierCAllocatorVmMmapReserveSpec tp errno rawLen).onOom () s0 sf ∗ R) :
    False := by
  simp only [tierCAllocatorVmMmapReserveSpec, satisfies_pure_sepConj] at hm
  rcases hm.1 with ⟨_, _, _, hp, _, _, hno⟩
  exact hno (tierCAllocatorVm_gap_of_perm hp hgap)

/-- The real anonymous RW mmap's OOM is impossible with enough physical
bytes and a virtual gap at this call's entry. Both branches are checked. -/
theorem tierCAllocatorVm_mmapRw_oom_false (tp : BitVec 64) (errno : BitVec 32)
    (rawLen : Nat) (s0 sf : State) (R : SepProp)
    (hgap : MallocngHasGap s0.mem (pageAlignUp rawLen))
    (hphys : pageAlignUp rawLen ≤ s0.physMemAvail)
    (hm : sf.mem ⊨ (tierCAllocatorVmMmapRwSpec tp errno rawLen).onOom () s0 sf ∗ R) :
    False := by
  simp only [tierCAllocatorVmMmapRwSpec, satisfies_pure_sepConj] at hm
  rcases hm.1 with ⟨_, _, _, hp, hf, _, hno | hno⟩
  · exact hno (tierCAllocatorVm_gap_of_perm hp hgap)
  · omega

/-- Real mremap credits the old RW mapping before testing physical room.
Recoverable ENOMEM remains a normal returned outcome in the unchanged post. -/
theorem tierCAllocatorVm_mremap_oom_false (tp oldAddr : BitVec 64) (errno : BitVec 32)
    (oldBs : List (BitVec 8)) (oldLen newRawLen : Nat) (s0 sf : State) (R : SepProp)
    (hphys : pageAlignUp newRawLen ≤ s0.physMemAvail + oldLen)
    (hm : sf.mem ⊨
      (tierCAllocatorVmMremapSpec tp oldAddr errno oldBs oldLen newRawLen).onOom () s0 sf ∗ R) :
    False := by
  simp only [tierCAllocatorVmMremapSpec, satisfies_pure_sepConj] at hm
  rcases hm.1 with ⟨_, _, _, _, _, hno, hf⟩
  omega

/-- Discharge exactly an impossible internal VM outcome while preserving all
normal postconditions and arbitrary separating frames. -/
theorem tierCAllocatorVm_without_oom {P : Program} {target : BitVec 64} {s0 : State}
    {pre : SepProp} {post : State → SepProp → Prop} {oom : State → SepProp}
    (h : SepWP P target s0 pre post oom)
    (hno : ∀ sf R, sf.mem ⊨ oom sf ∗ R → False) : SepWP P target s0 pre post := by
  unfold SepWP at h ⊢
  intro R hm hcl
  obtain ⟨sf, hs, ho⟩ := h R hm hcl
  refine ⟨sf, hs, ?_⟩
  rcases ho with hret | ⟨_, hoom⟩
  · exact Or.inl hret
  · exact False.elim (hno sf R hoom)

/-- All real metadata reserve setup instructions, BL, wrapper, errno tail and
RET, with only the no-gap outcome removed using a proved local gap. -/
theorem tierCAllocatorVm_meta_reserve_total [RlpTierCHeapPlaced] (s0 : State)
    (counter : BitVec 64) (errno : BitVec 32)
    (hpc : s0.pc = tierCMetaMapPl25.base + 324#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem)
    (hx20 : s0.readReg64 .x20 = Obj.pageOf (nestedMpl.ρ "__malloc_context"))
    (hpos : 0 < (s0.readReg64 .x24 * (2#64 <<< (counter.toNat % 64))).toNat)
    (hmax : (s0.readReg64 .x24 * (2#64 <<< (counter.toNat % 64))).toNat ≤ 2^63 - 2)
    (hgap : MallocngHasGap s0.mem
      (pageAlignUp (s0.readReg64 .x24 * (2#64 <<< (counter.toNat % 64))).toNat)) :
    let len := (s0.readReg64 .x24 * (2#64 <<< (counter.toNat % 64))).toNat
    SepWP (tierCMetaMapPC25.rebase tierCMetaMapPl25.base (fun _ => none))
      (tierCMetaMapPl25.base + 368#64) s0
      (((nestedMpl.ρ "__malloc_context" + 48#64) ↦₆₄ counter) ∗
        stackFrame s0 64 ∗ ((s0.tpidrEl0 - 0xa4#64) ↦₃₂ errno))
      (fun sf Q => sf.sp = s0.sp ∧
        CalleeSavedPreserved ((s0.writeReg64 .x22 (2#64 <<< (counter.toNat % 64))).writeReg64
          .x23 (nestedMpl.ρ "__malloc_context")) sf ∧
        (Q ⊢ (tierCAllocatorVmMmapReserveSpec s0.tpidrEl0 errno len).post () s0 sf ∗
          ((nestedMpl.ρ "__malloc_context" + 48#64) ↦₆₄ counter))) := by
  exact tierCAllocatorVm_without_oom
    (tierCAllocatorVm_meta_reserve_return s0 counter errno hpc hrun hsp hcl hx20 hpos hmax)
    (fun sf R hm => tierCAllocatorVm_mmapReserve_oom_false _ _ _ s0 sf R hgap hm)

/-- The reviewed VA inequality supplies the exact local reserve-call gap at
any in-flight allocator state covered by the original mapping delta. No
physical premise is needed to discharge this PROT_NONE branch. -/
theorem tierCAllocatorVm_mmapReserve_oom_false_of_resources
    (h : HeapContext) (n : TierCFundingProfile) (sInit s0 sf : State)
    (budget : MallocngBudget) (ivs : List (BitVec 64 × Nat))
    (request peak rawLen : Nat) (tp : BitVec 64) (errno : BitVec 32) (R : SepProp)
    (hf : TierCFundingResourcesFit h n sInit)
    (hpc : budget.peakCost ≤ tierCFundingPeakCost h n)
    (hpn : budget.peakCount ≤ tierCFundingPeakCount h n)
    (hil : ivs.length ≤ 48 + 2 * budget.peakCount)
    (his : (ivs.map Prod.snd).sum ≤
      tierCFundingFootprint h n)
    (hc : ∀ a, (s0.mem.perm a).mapped = true →
      MallocngInIntervals (h.staticIvs ++ ivs) a)
    (hr : request ≤ tierCFundingMaxRequest n) (hp : peak ≤ tierCFundingPeakCount h n)
    (hd : MallocngMappedDelta 16 (MallocngStepBound request peak) s0.mem sf.mem)
    (hpos : 0 < rawLen) (hb : pageAlignUp rawLen ≤ MallocngStepBound request peak)
    (hm : sf.mem ⊨ (tierCAllocatorVmMmapReserveSpec tp errno rawLen).onOom () s0 sf ∗ R) :
    False := by
  have hgap := tierCFunding_resources_gap h n sInit s0 sf budget ivs request peak
    (pageAlignUp rawLen) hf hpc hpn hil his hc hr hp hd
    (by unfold pageAlignUp PAGE_SIZE; omega) (pageAlignUp_mod_pageSize rawLen) hb
  simp only [tierCAllocatorVmMmapReserveSpec, satisfies_pure_sepConj] at hm
  exact hm.1.2.2.2.2.2.2 hgap

end CaseStudies.AlloyRlp.Proofs
