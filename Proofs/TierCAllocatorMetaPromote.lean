module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorMetaSlowEntry
public import CaseStudies.AlloyRlp.Proofs.HeapVecU8GrowingLoop

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

/-- Both actual page-reuse edges compose with the real metadata mprotect
setup, standard SVC, wrapper and RET. The exact original-entry-to-call Steps
witness and unchanged VM fields remain available for physical accounting.
No allocation-success premise is used, and real terminal OOM is retained. -/
theorem tierCAllocatorVm_meta_reuse_promote [RlpTierCHeapPlaced] (s0 : State)
    (ap : BitVec 64) (bs : List (BitVec 8)) (hbs : bs.length = 4096)
    (off : Nat) (hoff : off = 528 ∨ off = 652)
    (hal : 4096 ∣ ap.toNat) (hfit : ap.toNat + 4096 ≤ 2^48)
    (hpc : s0.pc = tierCMetaReusePl25.base + BitVec.ofNat 64 off)
    (hrun : s0.status = .Running) (hsp : s0.spAligned = true)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem)
    (hctx : s0.readReg64 (if off = 528 then .x0 else .x1) = nestedMpl.ρ "__malloc_context")
    (hx24 : s0.readReg64 .x24 = 4096#64) :
    SepWP (tierCMetaReusePC25.rebase tierCMetaReusePl25.base (fun _ => none))
      (tierCMetaReusePl25.base + 564#64) s0
      (((nestedMpl.ρ "__malloc_context" + 72#64) ↦₆₄ ap) ∗
        (stackFrame s0 48 ∗ ((nestedMpl.ρ "__libc" + 48#64) ↦₆₄ 4096#64) ∗ (ap ↦ₙ bs)))
      (fun sf Q => ∃ sm : State,
        Steps (tierCMetaReusePC25.rebase tierCMetaReusePl25.base (fun _ => none)) s0 sm ∧
        sm.pc = tierCMetaReusePl25.base + 548#64 ∧ sm.status = .Running ∧
        sm.mem = s0.mem ∧ sm.physMemAvail = s0.physMemAvail ∧ sm.brk = s0.brk ∧
        MallocngProcPreserved s0 sm ∧ sf.sp = s0.sp ∧
        CalleeSavedPreserved (s0.writeReg64 .x21 ap) sf ∧
        (Q ⊢ (tierCAllocatorVmMprotectSpec nestedMpl ap bs 4096).post () sm sf ∗
          ((nestedMpl.ρ "__malloc_context" + 72#64) ↦₆₄ ap)))
      (fun sf => (tierCAllocatorVmMprotectSpec nestedMpl ap bs 4096).onOom () s0 sf) := by
  have hpref := heapVecU8_with_steps
    (tierCAllocatorVm_meta_reuse s0 ap off hoff hal hpc hrun hctx hx24)
  refine heapVecU8_seq_frame
    (SepWP.mono hpref (fun _ _ _ _ hp => hp) (by wp_close_oom_default)) ?_
  intro sm Q hpcm hrunm hp
  rcases hp with ⟨hsteps, ⟨h21, h0, hspm, hcsm, hprocm, hmem, hphys, hbrk⟩, hent⟩
  have hclm : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl sm.mem := by rwa [hmem]
  have hx24m : sm.readReg64 .x24 = 4096#64 := by
    have hc := hcsm.2.2.2.2.2.1
    simpa only [State.readReg64_writeReg64, Reg.x21, Reg.x24] using hc.trans hx24
  have hcall := tierCAllocatorVm_meta_mprotect_return sm ap bs hbs hpcm hrunm
    (by simpa only [State.spAligned, hspm] using hsp) hclm h21 hx24m hal hfit
  have hf := heapVecU8_frame hcall
    (F := ((nestedMpl.ρ "__malloc_context" + 72#64) ↦₆₄ ap))
  refine SepWP.weaken_pre (Entails.trans (sepConj_mono_left hent) ?_)
    (SepWP.mono hf ?_ ?_)
  · simp only [stackFrame, hspm]
    sep_entail
  · intro sf Qf hpcf hrunf hpost
    rcases hpost with ⟨Qc, ⟨hspf, hcsf, hQc⟩, hframe⟩
    exact ⟨sm, hsteps, hpcm, hrunm, hmem, hphys, hbrk, hprocm,
      hspf.trans hspm, CalleeSavedPreserved.trans hcsm hcsf,
      Entails.trans hframe (sepConj_mono_left hQc)⟩
  · intro sf R hstatus hm
    simp only [tierCAllocatorVmMprotectSpec, satisfies_pure_sepConj] at hm ⊢
    rcases hm.1 with ⟨hfs, htr, hsig, hp, hd, hshort, hc⟩
    refine ⟨⟨hfs.trans hprocm.1, htr.trans hprocm.2.1,
      hsig.trans hprocm.2.2.2.2.2.2, ?_, ?_, hshort, ?_⟩, hm.2⟩
    · simpa only [hmem] using hp
    · simpa only [hmem] using hd
    · simpa only [hmem, hphys] using hc

/-- Complete real page reuse/promotion and the original CBZ to metadata
initialization. The exact call post, owned page, context word and execution
witness are retained through the final caller instruction. -/
theorem tierCAllocatorVm_meta_reuse_promote_to_initialize [RlpTierCHeapPlaced] (s0 : State)
    (ap : BitVec 64) (bs : List (BitVec 8)) (hbs : bs.length = 4096)
    (off : Nat) (hoff : off = 528 ∨ off = 652)
    (hal : 4096 ∣ ap.toNat) (hfit : ap.toNat + 4096 ≤ 2^48)
    (hpc : s0.pc = tierCMetaReusePl25.base + BitVec.ofNat 64 off)
    (hrun : s0.status = .Running) (hsp : s0.spAligned = true)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem)
    (hctx : s0.readReg64 (if off = 528 then .x0 else .x1) = nestedMpl.ρ "__malloc_context")
    (hx24 : s0.readReg64 .x24 = 4096#64) :
    SepWP (tierCMetaReusePC25.rebase tierCMetaReusePl25.base (fun _ => none))
      (tierCMetaReusePl25.base + 672#64) s0
      (((nestedMpl.ρ "__malloc_context" + 72#64) ↦₆₄ ap) ∗
        (stackFrame s0 48 ∗ ((nestedMpl.ρ "__libc" + 48#64) ↦₆₄ 4096#64) ∗ (ap ↦ₙ bs)))
      (fun sf Q => ∃ sm : State,
        Steps (tierCMetaReusePC25.rebase tierCMetaReusePl25.base (fun _ => none)) s0 sm ∧
        sm.pc = tierCMetaReusePl25.base + 548#64 ∧ sm.status = .Running ∧
        sm.mem = s0.mem ∧ sm.physMemAvail = s0.physMemAvail ∧ sm.brk = s0.brk ∧
        MallocngProcPreserved s0 sm ∧ sf.sp = s0.sp ∧
        CalleeSavedPreserved (s0.writeReg64 .x21 ap) sf ∧
        (Q ⊢ (tierCAllocatorVmMprotectSpec nestedMpl ap bs 4096).post () sm sf ∗
          ((nestedMpl.ρ "__malloc_context" + 72#64) ↦₆₄ ap)))
      (fun sf => (tierCAllocatorVmMprotectSpec nestedMpl ap bs 4096).onOom () s0 sf) := by
  refine SepWP.seq
    (tierCAllocatorVm_meta_reuse_promote s0 ap bs hbs off hoff hal hfit hpc hrun hsp hcl hctx hx24) ?_
  intro sf Q hpcf hrunf hp
  rcases hp with ⟨sc, hsteps, hpcc, hrunc, hmem, hphys, hbrk, hprocc, hspf, hcsf, hent⟩
  apply SepWP.weaken_pre hent
  simp only [tierCAllocatorVmMprotectSpec, sepConj_assoc]
  apply SepWP.pure_elim
  rintro ⟨hproc, hb, h0, hd, hperm, hphy, hc⟩
  have hx0 : sf.readReg64 (.gpr 0#5) = 0#64 := h0
  wp_step
  apply SepWP.done (by simp [arm64_norm]) (by simp [arm64_norm, hrunf])
  refine ⟨sc, hsteps, hpcc, hrunc, hmem, hphys, hbrk, hprocc,
    by simpa only [arm64_norm] using hspf,
    by simpa only [CalleeSavedPreserved, arm64_norm] using hcsf, ?_⟩
  have hbase : MallocngProcPreserved sc (sf.setPC (tierCMetaReusePl25.base + 672#64)) ∧
      (sf.setPC (tierCMetaReusePl25.base + 672#64)).brk = sc.brk ∧
      (sf.setPC (tierCMetaReusePl25.base + 672#64)).readReg64 .x0 = 0#64 ∧
      MallocngMappedDelta 0 0 sc.mem sf.mem ∧
      sf.mem.perm = (sc.mem.setPermNonFrozen ap 4096 Perm.rw).perm ∧
      sf.physMemAvail = sc.physMemAvail - (4096 - sc.mem.countRw ap 4096) ∧
      sf.physMemAvail + rwBytes sf.mem = sc.physMemAvail + rwBytes sc.mem := by
    simpa only [MallocngProcPreserved, arm64_norm] using
      (show MallocngProcPreserved sc sf ∧ sf.brk = sc.brk ∧ sf.readReg64 .x0 = 0#64 ∧
        MallocngMappedDelta 0 0 sc.mem sf.mem ∧
        sf.mem.perm = (sc.mem.setPermNonFrozen ap 4096 Perm.rw).perm ∧
        sf.physMemAvail = sc.physMemAvail - (4096 - sc.mem.countRw ap 4096) ∧
        sf.physMemAvail + rwBytes sf.mem = sc.physMemAvail + rwBytes sc.mem from
        ⟨hproc, hb, h0, hd, hperm, hphy, hc⟩)
  apply Entails.trans (Entails.pure_right hbase (Entails.refl _))
  sep_entail

/-- The original composed reuse call returns under its local physical
page bound; the bound excludes precisely the genuine wrapper OOM alternative. -/
theorem tierCAllocatorVm_meta_reuse_promote_total [RlpTierCHeapPlaced] (s0 : State)
    (ap : BitVec 64) (bs : List (BitVec 8)) (hbs : bs.length = 4096)
    (off : Nat) (hoff : off = 528 ∨ off = 652)
    (hal : 4096 ∣ ap.toNat) (hfit : ap.toNat + 4096 ≤ 2^48)
    (hpc : s0.pc = tierCMetaReusePl25.base + BitVec.ofNat 64 off)
    (hrun : s0.status = .Running) (hsp : s0.spAligned = true)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem)
    (hctx : s0.readReg64 (if off = 528 then .x0 else .x1) = nestedMpl.ρ "__malloc_context")
    (hx24 : s0.readReg64 .x24 = 4096#64)
    (hreserve : 4096 ≤ s0.physMemAvail) :
    SepWP (tierCMetaReusePC25.rebase tierCMetaReusePl25.base (fun _ => none))
      (tierCMetaReusePl25.base + 564#64) s0
      (((nestedMpl.ρ "__malloc_context" + 72#64) ↦₆₄ ap) ∗
        (stackFrame s0 48 ∗ ((nestedMpl.ρ "__libc" + 48#64) ↦₆₄ 4096#64) ∗ (ap ↦ₙ bs)))
      (fun sf Q => ∃ sm : State,
        Steps (tierCMetaReusePC25.rebase tierCMetaReusePl25.base (fun _ => none)) s0 sm ∧
        sm.pc = tierCMetaReusePl25.base + 548#64 ∧ sm.status = .Running ∧
        sm.mem = s0.mem ∧ sm.physMemAvail = s0.physMemAvail ∧ sm.brk = s0.brk ∧
        MallocngProcPreserved s0 sm ∧ sf.sp = s0.sp ∧
        CalleeSavedPreserved (s0.writeReg64 .x21 ap) sf ∧
        (Q ⊢ (tierCAllocatorVmMprotectSpec nestedMpl ap bs 4096).post () sm sf ∗
          ((nestedMpl.ρ "__malloc_context" + 72#64) ↦₆₄ ap))) := by
  exact tierCAllocatorVm_mprotect_total nestedMpl ap bs 4096 s0 hreserve
    (tierCAllocatorVm_meta_reuse_promote s0 ap bs hbs off hoff hal hfit hpc hrun hsp hcl hctx hx24)

/-- The composed real page promotion conserves physical bytes from its
original reuse entry, and only bytes in the owned dynamic page may be
promoted. The interval obligation is internal to allocator-state ownership. -/
theorem tierCAllocatorVm_meta_reuse_promote_accounting
    (s0 sm sf : State) (mpl : MultiPlacement) (ap : BitVec 64)
    (bs : List (BitVec 8)) (R : SepProp) (ivs : List (BitVec 64 × Nat))
    (hmem : sm.mem = s0.mem) (hphys : sm.physMemAvail = s0.physMemAvail)
    (hcover : ∀ a, (a - ap).toNat < 4096 → MallocngInIntervals ivs a)
    (hm : sf.mem ⊨ (tierCAllocatorVmMprotectSpec mpl ap bs 4096).post () sm sf ∗ R) :
    physPlusRw sf = physPlusRw s0 ∧ HeapRwUpgrade s0.mem sf.mem ivs := by
  have hc := tierCAllocatorVm_mprotect_post_physical mpl ap bs 4096 sm sf R hm
  simp only [tierCAllocatorVmMprotectSpec, sepConj_assoc, satisfies_pure_sepConj] at hm
  rcases hm.1 with ⟨_, _, _, _, hp, _, _⟩
  constructor
  · simpa only [physPlusRw, hmem, hphys] using hc
  · intro a hmap hrw
    apply heapRwUpgrade_setPermNonFrozen s0.mem ap 4096 Perm.rw ivs hcover a hmap
    simpa only [hp, hmem] using hrw

end CaseStudies.AlloyRlp.Proofs
