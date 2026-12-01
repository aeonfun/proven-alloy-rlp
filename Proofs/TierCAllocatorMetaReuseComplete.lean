module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorMetaRebuild

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Split the current concrete core using the exact *resulting* protected
remainder. This is the resource bridge from real promotion to full activation;
no protected ownership is lost or reconstructed from a permission equality. -/
theorem tierCAllocatorMeta_reuse_core_split {inflight : Nat} {γ : GhostName}
    {A : VerifiedLibraries.Mallocng.MallocngAddrs} {brkStart brk : BitVec 64}
    {liveCost peakCost : Nat} {st : MallocngSt}
    (hw : MallocngWFInflight inflight A.base brkStart brk liveCost peakCost st)
    (hinflight : inflight ≤ 7) (hinit : st.ctx.initDone = 1#32)
    (hfree : st.freeMetas = []) (hbump : st.bumpMetas = [])
    (hcount : st.ctx.availMetaAreaCount ≠ 0#64) :
    MallocngCoreStInflightA inflight γ A brkStart brk liveCost peakCost st =
      (st.ctx.availMetaAreas ↦ₙ List.replicate 4096 0#8) ∗
        tierCAllocatorMetaActivationMemory γ A st (tierCAllocatorMetaAfterReuse st brkStart brk) := by
  have ht := tierCAllocatorMetaAfterReuse_transition hw hinflight hinit hfree hbump hcount
  unfold MallocngCoreStInflightA tierCAllocatorMetaActivationMemory
  rw [pure_sepConj_of_true hw, ht.2.2.2.2.1]
  ac_rfl

/-- Complete real promotion and metadata activation from the current concrete
core through the actual caller CBZ, page linking, all stores, saved-register
restoration and RET. Conservation and dynamic upgrade coverage are proved
from that same call/model; every other allocator resource is retained.
No allocator premise is used. Genuine physical OOM is the original mprotect
outcome and can be discharged by the reviewed reserve during caller assembly. -/
theorem tierCAllocatorVm_meta_reuse_complete_accounted [RlpTierCHeapPlaced]
    (s0 saved : State) (inflight : Nat) (γ : GhostName) (brkStart : BitVec 64)
    (b : MallocngBudget) (ivs : List (BitVec 64 × Nat)) (st : MallocngSt)
    (hw : MallocngWFInflight inflight (nestedMpl.base 20) brkStart s0.brk b.liveCost b.peakCost st)
    (hi : MallocngCountIvsWF b ivs st)
    (hinflight : inflight ≤ 7) (hinit : st.ctx.initDone = 1#32)
    (hfree : st.freeMetas = []) (hbump : st.bumpMetas = [])
    (hcount : st.ctx.availMetaAreaCount ≠ 0#64)
    (hpc : s0.pc = tierCMetaReusePl25.base + 548#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem)
    (hx20 : s0.readReg64 .x20 = Obj.pageOf (nestedMpl.ρ "__malloc_context"))
    (hx21 : s0.readReg64 .x21 = st.ctx.availMetaAreas)
    (hx24 : s0.readReg64 .x24 = 4096#64) :
    let A := mallocngAddrsOfPlacement
      (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
    let after := tierCAllocatorMetaAfterReuse st brkStart s0.brk
    SepWP (tierCMetaReusePC25.rebase tierCMetaReusePl25.base (fun _ => none))
      (saved.readReg64 .lr) s0
      (MallocngCoreStInflightA inflight γ A brkStart s0.brk b.liveCost b.peakCost st ∗
        stackFrame s0 48 ∗ ((nestedMpl.ρ "__libc" + 48#64) ↦₆₄ 4096#64) ∗
        tierCAllocatorMetaSaved s0.sp saved)
      (fun sf Q => sf.readReg64 .x0 = st.ctx.availMetaAreas + 24#64 ∧
        sf.sp = s0.sp + 80#64 ∧ CalleeSavedPreserved (tierCAllocatorMetaRestored s0 saved) sf ∧
        MallocngProcPreserved s0 sf ∧ sf.brk = s0.brk ∧
        physPlusRw sf = physPlusRw s0 ∧ HeapRwUpgrade s0.mem sf.mem ivs ∧
        sf.mem.perm = (s0.mem.setPermNonFrozen st.ctx.availMetaAreas 4096 Perm.rw).perm ∧
        MallocngMappedDelta 0 0 s0.mem sf.mem ∧
        (Q ⊢ tierCAllocatorMetaSaved s0.sp saved ∗
          ((st.ctx.availMetaAreas + 24#64) ↦ₛ List.replicate 40 0#8) ∗
          MallocngCoreStInflightA (inflight + 1) γ A brkStart s0.brk b.liveCost b.peakCost after ∗
          stackFrame s0 48 ∗ ((nestedMpl.ρ "__libc" + 48#64) ↦₆₄ 4096#64)))
      (fun sf => (tierCAllocatorVmMprotectSpec nestedMpl st.ctx.availMetaAreas
        (List.replicate 4096 0#8) 4096).onOom () s0 sf) := by
  dsimp only
  let A := mallocngAddrsOfPlacement
    (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
  let after := tierCAllocatorMetaAfterReuse st brkStart s0.brk
  have hp := tierCAllocatorModel_available_page hw hcount
  have hwA : MallocngWFInflight inflight A.base brkStart s0.brk b.liveCost b.peakCost st := hw
  have hcall := SepWP.of_sameHooks
    (P := tierCMetaReusePC25.rebase tierCMetaReusePl25.base (fun _ => none))
    (Q := tierCVmPC25.rebase tierCVmPl25.base (fun _ => none))
    (by intro pc; simp only [tierCMetaReusePC25, tierCVmPC25,
      PlacedLib.externAt?_program_rebase_none]) rfl
    ((hcl 25 (by decide)).of_base_code rfl rfl)
    (tierCAllocatorVm_meta_mprotect_return s0 st.ctx.availMetaAreas
      (List.replicate 4096 0#8) (by simp) hpc hrun hsp hcl hx21 hx24 hp.2.2.1 hp.2.2.2.1)
  apply MultiPlacedLib.seq_codeLoaded (mid := tierCMetaReusePl25.base + 564#64) hcl
  refine SepWP.weaken_pre ?_ (heapVecU8_seq_frame hcall
    (F := tierCAllocatorMetaActivationMemory γ A st after ∗ tierCAllocatorMetaSaved s0.sp saved) ?_)
  · rw [tierCAllocatorMeta_reuse_core_split hwA hinflight hinit hfree hbump hcount]
    sep_entail
  · intro sm Q hpcm hrunm hpost
    change sm.pc = tierCMetaReusePl25.base + 564#64 at hpcm
    rcases hpost with ⟨hspm, hcsm, hent⟩
    apply SepWP.done hpcm hrunm
    intro hclm
    apply SepWP.weaken_pre (sepConj_mono_left hent)
    simp only [tierCAllocatorVmMprotectSpec, sepConj_assoc]
    apply SepWP.pure_elim
    rintro ⟨hprocm, hbrkm, hx0m, hdelta, hpermm, hphysm, hconservem⟩
    have hx0 : sm.readReg64 (.gpr 0#5) = 0#64 := hx0m
    have h20m : sm.readReg64 .x20 = Obj.pageOf (nestedMpl.ρ "__malloc_context") :=
      hcsm.2.1.trans hx20
    have h21m : sm.readReg64 .x21 = st.ctx.availMetaAreas := hcsm.2.2.1.trans hx21
    have hspAligned : sm.spAligned = true := by simpa only [State.spAligned, hspm] using hsp
    have hwM : MallocngWFInflight inflight (nestedMpl.base 20) brkStart sm.brk b.liveCost b.peakCost st := by
      rwa [hbrkm]
    have hcsPrefix : CalleeSavedPreserved (tierCAllocatorMetaRestored s0 saved)
        (tierCAllocatorMetaRestored sm saved) := by
      simpa [tierCAllocatorMetaRestored, CalleeSavedPreserved, arm64_norm] using
        (show sm.readReg64 .x25 = s0.readReg64 .x25 ∧
          sm.readReg64 .x26 = s0.readReg64 .x26 ∧ sm.readReg64 .x27 = s0.readReg64 .x27 ∧
          sm.readReg64 .x28 = s0.readReg64 .x28 ∧ calleeSavedVRegs sm = calleeSavedVRegs s0 from
          hcsm.2.2.2.2.2.2.1 |> fun h25 =>
            ⟨h25, hcsm.2.2.2.2.2.2.2.1, hcsm.2.2.2.2.2.2.2.2.1,
              hcsm.2.2.2.2.2.2.2.2.2.1, hcsm.2.2.2.2.2.2.2.2.2.2.2⟩)
    wp_step
    have hrebuild := SepWP.of_sameHooks
      (s := sm.setPC (tierCMetaReusePl25.base + 672#64))
      (P := tierCMetaReusePC25.rebase tierCMetaReusePl25.base (fun _ => none))
      (Q := tierCMetaActPC25.rebase tierCMetaActPl25.base (fun _ => none))
      (by intro pc; simp only [tierCMetaReusePC25, tierCMetaActPC25,
        PlacedLib.externAt?_program_rebase_none]) rfl
      ((hclm 25 (by decide)).of_base_code rfl rfl)
      (tierCAllocatorVm_meta_rebuild (sm.setPC (tierCMetaReusePl25.base + 672#64)) saved
        inflight γ brkStart b.liveCost b.peakCost st hwM hinflight hinit hfree hbump hcount
        (by simp only [arm64_norm]; rfl) (by simpa only [arm64_norm] using hrunm)
        hspAligned hclm h20m h21m)
    have hf := heapVecU8_frame hrebuild
      (F := stackFrame s0 48 ∗ ((nestedMpl.ρ "__libc" + 48#64) ↦₆₄ 4096#64))
    refine SepWP.weaken_pre ?_ (SepWP.mono hf ?_ (by wp_close_oom_default))
    · simp only [arm64_norm, hspm, hbrkm]
      sep_entail
    · intro sf Qf hpcf hrunf hf
      rcases hf with ⟨Qr, ⟨⟨h0f, hspf, hcsf, hprocf, hpermf, hphysf, hbrkf⟩, her⟩, heframe⟩
      have hconserve : physPlusRw sf = physPlusRw sm := by
        unfold physPlusRw
        rw [hphysf, rwBytes_congr (congrFun hpermf)]
        rfl
      have hup := tierCAllocatorModel_available_upgrade hw hi hcount hpermm
      have hupgrade : HeapRwUpgrade s0.mem sf.mem ivs := by
        intro a hmap hrw
        exact hup a hmap (by simpa only [hpermf, arm64_norm] using hrw)
      have hdeltaFinal : MallocngMappedDelta 0 0 s0.mem sf.mem := by
        obtain ⟨delta, hl, hs, hc⟩ := hdelta
        refine ⟨delta, hl, hs, fun a ha => hc a ?_⟩
        simpa only [hpermf, arm64_norm] using ha
      refine ⟨h0f, hspf.trans (by simp only [arm64_norm, hspm]),
        CalleeSavedPreserved.trans hcsPrefix hcsf,
        MallocngProcPreserved.trans hprocm hprocf, hbrkf.trans hbrkm,
        hconserve.trans hconservem, hupgrade, hpermf.trans hpermm, hdeltaFinal, ?_⟩
      apply Entails.trans heframe
      apply Entails.trans (sepConj_mono_left her)
      simp only [arm64_norm, hspm, hbrkm]
      sep_entail

/-- Forget the additional exact permission/delta evidence while retaining
all original concrete-core postconditions. -/
theorem tierCAllocatorVm_meta_reuse_complete [RlpTierCHeapPlaced]
    (s0 saved : State) (inflight : Nat) (γ : GhostName) (brkStart : BitVec 64)
    (b : MallocngBudget) (ivs : List (BitVec 64 × Nat)) (st : MallocngSt)
    (hw : MallocngWFInflight inflight (nestedMpl.base 20) brkStart s0.brk b.liveCost b.peakCost st)
    (hi : MallocngCountIvsWF b ivs st)
    (hinflight : inflight ≤ 7) (hinit : st.ctx.initDone = 1#32)
    (hfree : st.freeMetas = []) (hbump : st.bumpMetas = [])
    (hcount : st.ctx.availMetaAreaCount ≠ 0#64)
    (hpc : s0.pc = tierCMetaReusePl25.base + 548#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem)
    (hx20 : s0.readReg64 .x20 = Obj.pageOf (nestedMpl.ρ "__malloc_context"))
    (hx21 : s0.readReg64 .x21 = st.ctx.availMetaAreas)
    (hx24 : s0.readReg64 .x24 = 4096#64) :
    let A := mallocngAddrsOfPlacement
      (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
    let after := tierCAllocatorMetaAfterReuse st brkStart s0.brk
    SepWP (tierCMetaReusePC25.rebase tierCMetaReusePl25.base (fun _ => none))
      (saved.readReg64 .lr) s0
      (MallocngCoreStInflightA inflight γ A brkStart s0.brk b.liveCost b.peakCost st ∗
        stackFrame s0 48 ∗ ((nestedMpl.ρ "__libc" + 48#64) ↦₆₄ 4096#64) ∗
        tierCAllocatorMetaSaved s0.sp saved)
      (fun sf Q => sf.readReg64 .x0 = st.ctx.availMetaAreas + 24#64 ∧
        sf.sp = s0.sp + 80#64 ∧ CalleeSavedPreserved (tierCAllocatorMetaRestored s0 saved) sf ∧
        MallocngProcPreserved s0 sf ∧ sf.brk = s0.brk ∧
        physPlusRw sf = physPlusRw s0 ∧ HeapRwUpgrade s0.mem sf.mem ivs ∧
        (Q ⊢ tierCAllocatorMetaSaved s0.sp saved ∗
          ((st.ctx.availMetaAreas + 24#64) ↦ₛ List.replicate 40 0#8) ∗
          MallocngCoreStInflightA (inflight + 1) γ A brkStart s0.brk b.liveCost b.peakCost after ∗
          stackFrame s0 48 ∗ ((nestedMpl.ρ "__libc" + 48#64) ↦₆₄ 4096#64)))
      (fun sf => (tierCAllocatorVmMprotectSpec nestedMpl st.ctx.availMetaAreas
        (List.replicate 4096 0#8) 4096).onOom () s0 sf) := by
  refine SepWP.mono
    (tierCAllocatorVm_meta_reuse_complete_accounted s0 saved inflight γ brkStart b ivs st hw hi
      hinflight hinit hfree hbump hcount hpc hrun hsp hcl hx20 hx21 hx24)
    ?_ (by wp_close_oom_default)
  intro sf Q _ _ ⟨h0, hsp, hcs, hproc, hbrk, hconserve, hup, _, _, he⟩
  exact ⟨h0, hsp, hcs, hproc, hbrk, hconserve, hup, he⟩

/-- The full concrete-core promotion/activation call returns when its current
page reserve is available. No physical bound is inferred from VA coverage. -/
theorem tierCAllocatorVm_meta_reuse_complete_total [RlpTierCHeapPlaced]
    (s0 saved : State) (inflight : Nat) (γ : GhostName) (brkStart : BitVec 64)
    (b : MallocngBudget) (ivs : List (BitVec 64 × Nat)) (st : MallocngSt)
    (hw : MallocngWFInflight inflight (nestedMpl.base 20) brkStart s0.brk b.liveCost b.peakCost st)
    (hi : MallocngCountIvsWF b ivs st)
    (hinflight : inflight ≤ 7) (hinit : st.ctx.initDone = 1#32)
    (hfree : st.freeMetas = []) (hbump : st.bumpMetas = [])
    (hcount : st.ctx.availMetaAreaCount ≠ 0#64)
    (hpc : s0.pc = tierCMetaReusePl25.base + 548#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem)
    (hx20 : s0.readReg64 .x20 = Obj.pageOf (nestedMpl.ρ "__malloc_context"))
    (hx21 : s0.readReg64 .x21 = st.ctx.availMetaAreas)
    (hx24 : s0.readReg64 .x24 = 4096#64) (hreserve : 4096 ≤ s0.physMemAvail) :
    let A := mallocngAddrsOfPlacement
      (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
    let after := tierCAllocatorMetaAfterReuse st brkStart s0.brk
    SepWP (tierCMetaReusePC25.rebase tierCMetaReusePl25.base (fun _ => none))
      (saved.readReg64 .lr) s0
      (MallocngCoreStInflightA inflight γ A brkStart s0.brk b.liveCost b.peakCost st ∗
        stackFrame s0 48 ∗ ((nestedMpl.ρ "__libc" + 48#64) ↦₆₄ 4096#64) ∗
        tierCAllocatorMetaSaved s0.sp saved)
      (fun sf Q => sf.readReg64 .x0 = st.ctx.availMetaAreas + 24#64 ∧
        sf.sp = s0.sp + 80#64 ∧ CalleeSavedPreserved (tierCAllocatorMetaRestored s0 saved) sf ∧
        MallocngProcPreserved s0 sf ∧ sf.brk = s0.brk ∧
        physPlusRw sf = physPlusRw s0 ∧ HeapRwUpgrade s0.mem sf.mem ivs ∧
        (Q ⊢ tierCAllocatorMetaSaved s0.sp saved ∗
          ((st.ctx.availMetaAreas + 24#64) ↦ₛ List.replicate 40 0#8) ∗
          MallocngCoreStInflightA (inflight + 1) γ A brkStart s0.brk b.liveCost b.peakCost after ∗
          stackFrame s0 48 ∗ ((nestedMpl.ρ "__libc" + 48#64) ↦₆₄ 4096#64))) := by
  exact tierCAllocatorVm_mprotect_total nestedMpl st.ctx.availMetaAreas
    (List.replicate 4096 0#8) 4096 s0 hreserve
    (tierCAllocatorVm_meta_reuse_complete s0 saved inflight γ brkStart b ivs st hw hi
      hinflight hinit hfree hbump hcount hpc hrun hsp hcl hx20 hx21 hx24)

end CaseStudies.AlloyRlp.Proofs
