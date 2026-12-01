module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorMetaAvailable

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Original metadata entry through complete RET on the available-page path.
The core invariant supplies every dispatch counter/page fact, the real SVC
supplies conservation, and the exact new core plus carved zero slot and full
128-byte scratch are retained. This is a conditional internal allocator path,
not an input restriction or an additional premise of an item17 export. -/
theorem tierCAllocatorVm_meta_available_complete_accounted [RlpTierCHeapPlaced]
    (s0 : State) (inflight : Nat) (γ : GhostName) (brkStart : BitVec 64)
    (b : MallocngBudget) (ivs : List (BitVec 64 × Nat)) (st : MallocngSt)
    (hw : MallocngWFInflight inflight (nestedMpl.base 20) brkStart s0.brk b.liveCost b.peakCost st)
    (hi : MallocngCountIvsWF b ivs st)
    (hinflight : inflight ≤ 7) (hinit : st.ctx.initDone = 1#32)
    (hfree : st.freeMetas = []) (hbump : st.bumpMetas = [])
    (hcount : st.ctx.availMetaAreaCount ≠ 0#64)
    (hpc : s0.pc = tierCMetaAvailablePl25.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem) :
    let A := mallocngAddrsOfPlacement
      (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
    let after := tierCAllocatorMetaAfterReuse st brkStart s0.brk
    SepWP (tierCMetaAvailablePC25.rebase tierCMetaAvailablePl25.base (fun _ => none))
      (s0.readReg64 .lr) s0
      (stackFrame s0 128 ∗
        MallocngCoreStInflightA inflight γ A brkStart s0.brk b.liveCost b.peakCost st ∗
        ((nestedMpl.ρ "__libc" + 48#64) ↦₆₄ 4096#64))
      (fun sf Q => sf.readReg64 .x0 = st.ctx.availMetaAreas + 24#64 ∧
        sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧ MallocngProcPreserved s0 sf ∧
        sf.brk = s0.brk ∧ physPlusRw sf = physPlusRw s0 ∧ HeapRwUpgrade s0.mem sf.mem ivs ∧
        sf.mem.perm = (s0.mem.setPermNonFrozen st.ctx.availMetaAreas 4096 Perm.rw).perm ∧
        MallocngMappedDelta 0 0 s0.mem sf.mem ∧
        (Q ⊢ ((st.ctx.availMetaAreas + 24#64) ↦ₛ List.replicate 40 0#8) ∗
          MallocngCoreStInflightA (inflight + 1) γ A brkStart s0.brk b.liveCost b.peakCost after ∗
          stackFrame s0 128 ∗ ((nestedMpl.ρ "__libc" + 48#64) ↦₆₄ 4096#64)))
      (fun sf => (tierCAllocatorVmMprotectSpec nestedMpl st.ctx.availMetaAreas
        (List.replicate 4096 0#8) 4096).onOom () s0 sf) := by
  dsimp only
  have hpref := tierCAllocatorVm_meta_available_entry s0 inflight γ brkStart
    b.liveCost b.peakCost st hw hinit hfree hbump hcount hpc hrun hsp hcl
  dsimp only at hpref
  apply MultiPlacedLib.seq_codeLoaded (mid := tierCMetaAvailablePl25.base + 548#64) hcl
  refine SepWP.mono hpref ?_ (by wp_close_oom_default)
  intro sm Q hpcm hrunm hpost hclm
  rcases hpost with ⟨⟨_, h20m, h21m, h24m, hspm, hspam, hcsp, hprocm,
    hpermm, hphysm, hbrkm⟩, hent⟩
  have hwM : MallocngWFInflight inflight (nestedMpl.base 20) brkStart sm.brk b.liveCost b.peakCost st := by
    rwa [hbrkm]
  have hcsp' : CalleeSavedPreserved s0 (tierCAllocatorMetaRestored sm s0) := by
    rcases hcsp with ⟨h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, hfp, hv⟩
    exact ⟨h19.symm, h20.symm, h21.symm, h22.symm, h23.symm, h24.symm,
      h25.symm, h26.symm, h27.symm, h28.symm, hfp.symm, hv.symm⟩
  have hcall := SepWP.of_sameHooks (s := sm)
    (P := tierCMetaAvailablePC25.rebase tierCMetaAvailablePl25.base (fun _ => none))
    (Q := tierCMetaReusePC25.rebase tierCMetaReusePl25.base (fun _ => none))
    (by intro pc; simp only [tierCMetaAvailablePC25, tierCMetaReusePC25,
      PlacedLib.externAt?_program_rebase_none]) rfl
    ((hclm 25 (by decide)).of_base_code rfl rfl)
    (tierCAllocatorVm_meta_reuse_complete_accounted sm s0 inflight γ brkStart b ivs st hwM hi
      hinflight hinit hfree hbump hcount hpcm hrunm hspam hclm h20m h21m h24m)
  have hf := heapVecU8_frame hcall (F := memRegion (s0.sp - 16#64) 16)
  apply SepWP.weaken_pre hent
  refine SepWP.weaken_pre ?_ (SepWP.mono hf ?_ ?_)
  · simp only [hspm, hbrkm, stackFrame]
    rw [stackFrameAt_eq_memRegion (s0.sp - 80#64) 48 (by decide)]
    sep_entail
  · intro sf Qf hpcf hrunf hf
    rcases hf with ⟨Qr, ⟨h0f, hspf, hcsf, hprocf, hbrkf, hconservef, hupf, hpermf, hdeltaf, her⟩, heframe⟩
    have hspFinal : sf.sp = s0.sp := by rw [hspf, hspm]; bv_arith
    have hconserve : physPlusRw sm = physPlusRw s0 := by
      unfold physPlusRw
      rw [hphysm, rwBytes_congr (congrFun hpermm)]
    have hup : HeapRwUpgrade s0.mem sf.mem ivs := by
      intro a hmap hrw
      rw [← hpermm] at hmap
      rcases hupf a hmap hrw with hold | hin
      · exact Or.inl (by simpa only [hpermm] using hold)
      · exact Or.inr hin
    have hpermFinal : sf.mem.perm =
        (s0.mem.setPermNonFrozen st.ctx.availMetaAreas 4096 Perm.rw).perm := by
      rw [hpermf]
      funext a
      simp only [Memory.perm_setPermNonFrozen, hpermm]
    have hdeltaFinal : MallocngMappedDelta 0 0 s0.mem sf.mem := by
      obtain ⟨delta, hl, hs, hc⟩ := hdeltaf
      refine ⟨delta, hl, hs, fun a ha => ?_⟩
      rcases hc a ha with hold | hin
      · exact Or.inl (by simpa only [hpermm] using hold)
      · exact Or.inr hin
    refine ⟨h0f, hspFinal, CalleeSavedPreserved.trans hcsp' hcsf,
      MallocngProcPreserved.trans hprocm hprocf, hbrkf.trans hbrkm,
      hconservef.trans hconserve, hup, hpermFinal, hdeltaFinal, ?_⟩
    apply Entails.trans heframe
    apply Entails.trans (sepConj_mono_left her)
    simp only [hspm, hbrkm, tierCAllocatorMetaSaved, stackFrame]
    sep_entail
  · intro sf R hstatus hm
    simp only [tierCAllocatorVmMprotectSpec, satisfies_pure_sepConj] at hm ⊢
    rcases hm.1 with ⟨hfs, htr, hsig, hp, hd, hshort, hconserve⟩
    refine ⟨⟨hfs.trans hprocm.1, htr.trans hprocm.2.1,
      hsig.trans hprocm.2.2.2.2.2.2, ?_, ?_, hshort, ?_⟩, hm.2⟩
    · exact hp.trans hpermm
    · obtain ⟨delta, hl, hs, hc⟩ := hd
      refine ⟨delta, hl, hs, fun a ha => ?_⟩
      rcases hc a ha with hold | hin
      · exact Or.inl (by simpa only [hpermm] using hold)
      · exact Or.inr hin
    · simpa only [hphysm, rwBytes_congr (congrFun hpermm)] using hconserve

/-- Original concrete-core result, obtained by forgetting the stronger
exact permission/delta certificate of the same execution. -/
theorem tierCAllocatorVm_meta_available_complete [RlpTierCHeapPlaced]
    (s0 : State) (inflight : Nat) (γ : GhostName) (brkStart : BitVec 64)
    (b : MallocngBudget) (ivs : List (BitVec 64 × Nat)) (st : MallocngSt)
    (hw : MallocngWFInflight inflight (nestedMpl.base 20) brkStart s0.brk b.liveCost b.peakCost st)
    (hi : MallocngCountIvsWF b ivs st)
    (hinflight : inflight ≤ 7) (hinit : st.ctx.initDone = 1#32)
    (hfree : st.freeMetas = []) (hbump : st.bumpMetas = [])
    (hcount : st.ctx.availMetaAreaCount ≠ 0#64)
    (hpc : s0.pc = tierCMetaAvailablePl25.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem) :
    let A := mallocngAddrsOfPlacement
      (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
    let after := tierCAllocatorMetaAfterReuse st brkStart s0.brk
    SepWP (tierCMetaAvailablePC25.rebase tierCMetaAvailablePl25.base (fun _ => none))
      (s0.readReg64 .lr) s0
      (stackFrame s0 128 ∗
        MallocngCoreStInflightA inflight γ A brkStart s0.brk b.liveCost b.peakCost st ∗
        ((nestedMpl.ρ "__libc" + 48#64) ↦₆₄ 4096#64))
      (fun sf Q => sf.readReg64 .x0 = st.ctx.availMetaAreas + 24#64 ∧
        sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧ MallocngProcPreserved s0 sf ∧
        sf.brk = s0.brk ∧ physPlusRw sf = physPlusRw s0 ∧ HeapRwUpgrade s0.mem sf.mem ivs ∧
        (Q ⊢ ((st.ctx.availMetaAreas + 24#64) ↦ₛ List.replicate 40 0#8) ∗
          MallocngCoreStInflightA (inflight + 1) γ A brkStart s0.brk b.liveCost b.peakCost after ∗
          stackFrame s0 128 ∗ ((nestedMpl.ρ "__libc" + 48#64) ↦₆₄ 4096#64)))
      (fun sf => (tierCAllocatorVmMprotectSpec nestedMpl st.ctx.availMetaAreas
        (List.replicate 4096 0#8) 4096).onOom () s0 sf) := by
  refine SepWP.mono
    (tierCAllocatorVm_meta_available_complete_accounted s0 inflight γ brkStart b ivs st hw hi
      hinflight hinit hfree hbump hcount hpc hrun hsp hcl)
    ?_ (by wp_close_oom_default)
  intro sf Q _ _ ⟨h0, hsp, hcs, hproc, hbrk, hconserve, hup, _, _, he⟩
  exact ⟨h0, hsp, hcs, hproc, hbrk, hconserve, hup, he⟩

/-- Under a page-sized current physical reserve the complete original entry
path returns. The reserve excludes only the real SVC's terminal OOM; no
allocation-success or syscall-policy premise is introduced. -/
theorem tierCAllocatorVm_meta_available_complete_total [RlpTierCHeapPlaced]
    (s0 : State) (inflight : Nat) (γ : GhostName) (brkStart : BitVec 64)
    (b : MallocngBudget) (ivs : List (BitVec 64 × Nat)) (st : MallocngSt)
    (hw : MallocngWFInflight inflight (nestedMpl.base 20) brkStart s0.brk b.liveCost b.peakCost st)
    (hi : MallocngCountIvsWF b ivs st)
    (hinflight : inflight ≤ 7) (hinit : st.ctx.initDone = 1#32)
    (hfree : st.freeMetas = []) (hbump : st.bumpMetas = [])
    (hcount : st.ctx.availMetaAreaCount ≠ 0#64)
    (hpc : s0.pc = tierCMetaAvailablePl25.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem)
    (hreserve : 4096 ≤ s0.physMemAvail) :
    let A := mallocngAddrsOfPlacement
      (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
    let after := tierCAllocatorMetaAfterReuse st brkStart s0.brk
    SepWP (tierCMetaAvailablePC25.rebase tierCMetaAvailablePl25.base (fun _ => none))
      (s0.readReg64 .lr) s0
      (stackFrame s0 128 ∗
        MallocngCoreStInflightA inflight γ A brkStart s0.brk b.liveCost b.peakCost st ∗
        ((nestedMpl.ρ "__libc" + 48#64) ↦₆₄ 4096#64))
      (fun sf Q => sf.readReg64 .x0 = st.ctx.availMetaAreas + 24#64 ∧
        sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧ MallocngProcPreserved s0 sf ∧
        sf.brk = s0.brk ∧ physPlusRw sf = physPlusRw s0 ∧ HeapRwUpgrade s0.mem sf.mem ivs ∧
        (Q ⊢ ((st.ctx.availMetaAreas + 24#64) ↦ₛ List.replicate 40 0#8) ∗
          MallocngCoreStInflightA (inflight + 1) γ A brkStart s0.brk b.liveCost b.peakCost after ∗
          stackFrame s0 128 ∗ ((nestedMpl.ρ "__libc" + 48#64) ↦₆₄ 4096#64))) := by
  exact tierCAllocatorVm_mprotect_total nestedMpl st.ctx.availMetaAreas
    (List.replicate 4096 0#8) 4096 s0 hreserve
    (tierCAllocatorVm_meta_available_complete s0 inflight γ brkStart b ivs st hw hi
      hinflight hinit hfree hbump hcount hpc hrun hsp hcl)

end CaseStudies.AlloyRlp.Proofs
