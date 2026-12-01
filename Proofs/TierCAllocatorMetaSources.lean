module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorMetaFastComplete
public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorMetaReuseFootprint
public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorMetaDebit

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Concrete metadata return with its exact current footprint. This internal
post supports repeated allocator calls without accumulating historical pages. -/
def tierCAllocatorMetaSourcePost [RlpTierCHeapPlaced]
    (s0 : State) (inflight : Nat) (γ : GhostName) (brkStart : BitVec 64)
    (b : MallocngBudget) (ivs : List (BitVec 64 × Nat)) (st : MallocngSt)
    (sf : State) (Q : SepProp) : Prop :=
  let A := mallocngAddrsOfPlacement
    (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
  ∃ (after : MallocngSt) (ivsf : List (BitVec 64 × Nat)),
    TierCAllocatorMetaCallerPreserved st after ∧ MallocngCountIvsWF b ivsf after ∧ after.groups = st.groups ∧ after.liveMap = st.liveMap ∧
    after.reservedMetas = sf.readReg64 .x0 :: st.reservedMetas ∧
    ivsf.length = ivs.length ∧ (ivsf.map Prod.snd).sum = (ivs.map Prod.snd).sum ∧
    sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧ MallocngProcPreserved s0 sf ∧
    sf.brk = s0.brk ∧ physPlusRw sf = physPlusRw s0 ∧
    s0.physMemAvail - 4096 ≤ sf.physMemAvail ∧ HeapRwUpgrade s0.mem sf.mem ivs ∧
    MallocngNoOrphanMappings ivs ivsf s0.mem sf.mem ∧
    (Q ⊢ stackFrame s0 128 ∗ ((sf.readReg64 .x0) ↦ₛ List.replicate 40 0#8) ∗
      MallocngCoreStInflightA (inflight + 1) γ A brkStart s0.brk b.liveCost b.peakCost after ∗
      ((nestedMpl.ρ "__libc" + 48#64) ↦₆₄ 4096#64))

/-- Original initialized metadata entry through complete RET whenever a
free slot, bump slot or protected available page exists. Fast sources and
actual promotion/activation are composed over the same concrete core. Only
the genuine mprotect OOM is excluded, using its internal current page reserve;
there is no allocation-success assumption or extra final export premise. -/
theorem tierCAllocatorVm_meta_sources [RlpTierCHeapPlaced]
    (s0 : State) (inflight : Nat) (γ : GhostName) (brkStart : BitVec 64)
    (b : MallocngBudget) (ivs : List (BitVec 64 × Nat)) (st : MallocngSt)
    (hw : MallocngWFInflight inflight (nestedMpl.base 20) brkStart s0.brk b.liveCost b.peakCost st)
    (hi : MallocngCountIvsWF b ivs st) (hinflight : inflight ≤ 7)
    (hinit : st.ctx.initDone = 1#32)
    (hsource : st.freeMetas ≠ [] ∨ st.ctx.availMetaCount ≠ 0#64 ∨
      st.ctx.availMetaAreaCount ≠ 0#64)
    (hpc : s0.pc = tierCMetaAvailablePl25.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem)
    (hreserve : 4096 ≤ s0.physMemAvail) :
    let A := mallocngAddrsOfPlacement
      (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
    SepWP (tierCMetaAvailablePC25.rebase tierCMetaAvailablePl25.base (fun _ => none))
      (s0.readReg64 .lr) s0
      (stackFrame s0 128 ∗
        MallocngCoreStInflightA inflight γ A brkStart s0.brk b.liveCost b.peakCost st ∗
        ((nestedMpl.ρ "__libc" + 48#64) ↦₆₄ 4096#64))
      (tierCAllocatorMetaSourcePost s0 inflight γ brkStart b ivs st) := by
  dsimp only
  by_cases hfast : st.freeMetas ≠ [] ∨ st.ctx.availMetaCount ≠ 0#64
  · have hpcFast : s0.pc = tierCMetaFastPl25.base := hpc
    have hcall := SepWP.of_sameHooks
      (P := tierCMetaAvailablePC25.rebase tierCMetaAvailablePl25.base (fun _ => none))
      (Q := tierCMetaFastPC25.rebase tierCMetaFastPl25.base (fun _ => none))
      (by intro pc; simp only [tierCMetaAvailablePC25, tierCMetaFastPC25,
        PlacedLib.externAt?_program_rebase_none]) rfl
      ((hcl 25 (by decide)).of_base_code rfl rfl)
      (tierCAllocatorVm_meta_fast_complete s0 inflight γ brkStart b ivs st hw hi hinit
        hfast hpcFast hrun hsp hcl)
    have hstack : stackFrame s0 128 =
        stackFrame s0 80 ∗ memRegion (s0.sp - 128#64) 48 := by
      unfold stackFrame
      rw [memRegion_split (s0.sp - 128#64) 48 80 (by decide)]
      rw [show s0.sp - 128#64 + 48#64 = s0.sp - 80#64 by bv_arith]
      exact sepConj_comm _ _
    have hf := heapVecU8_frame hcall (F := memRegion (s0.sp - 128#64) 48 ∗
      ((nestedMpl.ρ "__libc" + 48#64) ↦₆₄ 4096#64))
    refine SepWP.weaken_pre ?_ (SepWP.mono hf ?_ (by wp_close_oom_default))
    · rw [hstack]
      sep_entail
    · intro sf Q _ _ ⟨Qr, hp, heframe⟩
      rcases hp with ⟨after, hstable, hcount, hgroups, hlive, hreserved, hspf, hcsf, hprocf,
        hbrkf, hconserve, hup, hperm, hno, he⟩
      refine ⟨after, ivs, hstable, hcount, hgroups, hlive, hreserved, rfl, rfl, hspf, hcsf,
        hprocf, hbrkf, hconserve, ?_, hup, hno, ?_⟩
      · unfold physPlusRw at hconserve
        rw [rwBytes_congr (congrFun hperm)] at hconserve
        omega
      · apply Entails.trans heframe
        apply Entails.trans (sepConj_mono_left he)
        rw [hstack]
        sep_entail
  · have hfree : st.freeMetas = [] := Classical.byContradiction fun hn => hfast (Or.inl hn)
    have hcounter : st.ctx.availMetaCount = 0#64 :=
      Classical.byContradiction fun hn => hfast (Or.inr hn)
    have hpages : st.ctx.availMetaAreaCount ≠ 0#64 := by
      rcases hsource with h | h | h
      · exact False.elim (h hfree)
      · exact False.elim (h hcounter)
      · exact h
    have hbump : st.bumpMetas = [] := by
      rcases hw.free_bump_metas_wf.2.2.1 with hz | ⟨hpos, _⟩
      · exact hz.2
      · rw [hcounter] at hpos
        contradiction
    have hcall := tierCAllocatorVm_mprotect_total nestedMpl st.ctx.availMetaAreas
      (List.replicate 4096 0#8) 4096 s0 hreserve
      (tierCAllocatorVm_meta_available_complete_accounted s0 inflight γ brkStart b ivs st hw hi
        hinflight hinit hfree hbump hpages hpc hrun hsp hcl)
    refine SepWP.mono hcall ?_ (by wp_close_oom_default)
    intro sf Q _ _ ⟨h0, hspf, hcsf, hprocf, hbrkf, hconserve, hup, hperm, hdelta, he⟩
    have hcount := tierCAllocatorMetaAfterReuse_counts hw hi hinflight hfree hbump hpages
    have hfoot := tierCAllocatorMetaAfterReuse_footprint hw hpages
    have hno := tierCAllocatorMetaAfterReuse_no_orphans hw hi hpages hdelta
    refine ⟨tierCAllocatorMetaAfterReuse st brkStart s0.brk,
      dynamicRootRegions (tierCAllocatorMetaAfterReuse st brkStart s0.brk),
      (by constructor <;> rfl), hcount, rfl, rfl, ?_, ?_, ?_, hspf, hcsf, hprocf, hbrkf, hconserve,
      tierCAllocatorMeta_promote_debit s0 sf st.ctx.availMetaAreas 4096 hperm hconserve, hup, hno, ?_⟩
    · rw [h0]; rfl
    · simpa only [hi.2.2.1] using hfoot.1
    · simpa only [hi.2.2.1] using hfoot.2
    · rw [h0]
      exact Entails.trans he (by sep_entail)

end CaseStudies.AlloyRlp.Proofs
