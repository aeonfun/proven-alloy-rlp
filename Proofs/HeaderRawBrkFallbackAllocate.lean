module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawMetaReserveAllocate

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Complete actual brk-unavailable fallback: store the real sentinel,
reserve VA, update context, activate the first metadata page, and reach
+672. Numerical bounds come from the inflight invariant. The complete
reservation ownership and the caller's brk cell survive normal return;
both actual terminal OOM paths retain exact physical potential. -/
theorem raw_meta_brk_fallback_allocate [RlpRawPlaced] (s0 : State)
    (ctx prior priorArea tp : BitVec 64) (errnoVal : BitVec 32)
    {inflight : Nat} {base brkStart brk : BitVec 64}
    {liveCost peakCost peakCount : Nat} {st : MallocngSt}
    (hwf : MallocngWFInflight inflight base brkStart brk liveCost peakCost st)
    (hinflight : inflight ≤ 7) (hfree : st.freeMetas = [])
    (hbump : st.bumpMetas = []) (havail : st.availMetaPages = [])
    (hcount : totalLiveCount st ≤ peakCount)
    (hpc : s0.pc = rawPl25.base + 304#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (htp : s0.tpidrEl0 = tp)
    (hctx : s0.readReg64 .x20 + lo12Of (rawPl25.ρ "__malloc_context") = ctx)
    (hpage : s0.readReg64 .x24 = 4096#64)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl s0.mem) :
    let len := 4096 * 2 ^ (st.ctx.metaAllocShift.toNat + 1)
    let pages := 2#64 <<< (st.ctx.metaAllocShift.toNat % 64)
    SepWP (rawPC25.rebase rawPl25.base (fun _ => none)) (rawPl25.base + 672#64) s0
      ((((ctx + 40#64) ↦₆₄ 0#64) ∗ ((ctx + 920#64) ↦₆₄ prior)) ∗
        (((ctx + 48#64) ↦₆₄ st.ctx.metaAllocShift) ∗ ((ctx + 72#64) ↦₆₄ priorArea) ∗
          stackFrame s0 64 ∗ ((tp - 0xa4#64) ↦₃₂ errnoVal) ∗
          ((rawMpl.ρ "__libc" + 48#64) ↦₆₄ 4096#64)))
      (fun sf Q => ∃ mb : BitVec 64, sf.sp = s0.sp ∧ sf.brk = s0.brk ∧
        MallocngProcPreserved s0 sf ∧ sf.readReg64 .x20 = s0.readReg64 .x20 ∧
        sf.readReg64 .x21 = mb + 4096#64 ∧ sf.readReg64 .x24 = 4096#64 ∧
        physPlusRw s0 ≤ physPlusRw sf ∧ HeapRwUpgrade s0.mem sf.mem [] ∧
        alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl sf.mem ∧
        (Q ⊢ rawMetaReserveStorage ctx mb pages st.ctx.metaAllocShift tp errnoVal len s0 ∗
          ((ctx + 920#64) ↦₆₄ (-1#64))))
      (fun sf => ⌜physPlusRw sf = physPlusRw s0 ∧ HeapRwUpgrade s0.mem sf.mem [] ∧
        (sf.physMemAvail < 4096 ∨ ¬ MallocngHasGap sf.mem len) ∧ sf.physMemAvail = s0.physMemAvail⌝) := by
  dsimp only
  have hreq := raw_meta_brk_fallback_empty s0 ctx prior hpc hrun hctx hcl
  refine heapVecU8_seq_frame (SepWP.mono hreq (fun _ _ _ _ hp => hp)) ?_
  intro sm Q hpcm hrunm
    ⟨⟨hx20, hx23, hx22, hx24, hspm, hbrk, hperm, hphys, hpot, hproc, hclM⟩, hQ⟩
  apply SepWP.weaken_pre (Entails.trans (sepConj_mono_left hQ) (show
    (((ctx + 40#64) ↦₆₄ 0#64) ∗ ((ctx + 920#64) ↦₆₄ (-1#64))) ∗
      (((ctx + 48#64) ↦₆₄ st.ctx.metaAllocShift) ∗ ((ctx + 72#64) ↦₆₄ priorArea) ∗
        stackFrame s0 64 ∗ ((tp - 0xa4#64) ↦₃₂ errnoVal) ∗
        ((rawMpl.ρ "__libc" + 48#64) ↦₆₄ 4096#64)) ⊢
    (((ctx + 48#64) ↦₆₄ st.ctx.metaAllocShift) ∗
      (((ctx + 40#64) ↦₆₄ 0#64) ∗ ((ctx + 72#64) ↦₆₄ priorArea) ∗
        stackFrame sm 64 ∗ ((tp - 0xa4#64) ↦₃₂ errnoVal) ∗
        ((rawMpl.ρ "__libc" + 48#64) ↦₆₄ 4096#64))) ∗
      ((ctx + 920#64) ↦₆₄ (-1#64)) from by
        simp only [stackFrame, hspm]; sep_frame))
  have hspA : sm.spAligned = true := by simpa only [State.spAligned, hspm] using hsp
  have htpM : sm.tpidrEl0 = tp := hproc.2.2.1.trans htp
  have hcall := raw_meta_reserve_state_allocate sm ctx 0#64 priorArea tp errnoVal hwf
    hinflight hfree hbump havail hcount hpcm hrunm hspA htpM hx23 (hx24.trans hpage) hx22 hclM
  dsimp only at hcall
  have hcall' := SepWP.mono hcall (fun _ _ _ _ hp => hp)
    (oom' := fun sf => ⌜physPlusRw sf = physPlusRw s0 ∧ HeapRwUpgrade s0.mem sf.mem [] ∧
      (sf.physMemAvail < 4096 ∨ ¬ MallocngHasGap sf.mem
        (4096 * 2 ^ (st.ctx.metaAllocShift.toNat + 1))) ∧ sf.physMemAvail = s0.physMemAvail⌝) (by
          intro sf R _ hm
          rw [satisfies_pure_sepConj] at hm ⊢
          rcases hm with ⟨⟨hpotF, hup, hshort, hphysF⟩, hR⟩
          exact ⟨⟨hpotF.trans hpot, by simpa only [HeapRwUpgrade, hperm] using hup, hshort, hphysF.trans hphys⟩, hR⟩)
  refine heapVecU8_seq_frame hcall' ?_
  intro sf T hpcf hrunf
    ⟨mb, hspF, hbrkF, hprocF, hx20F, hx21F, hx24F, hpotF, hup, hclF, hT⟩
  have hproc0 : MallocngProcPreserved s0 sf := by
    rcases hproc with ⟨hf, ht, hp, hb, ho, hs, ha⟩
    simpa only [MallocngProcPreserved, hf, ht, hp, hb, ho, hs, ha] using hprocF
  apply SepWP.done hpcf hrunf
  refine ⟨mb, hspF.trans hspm, hbrkF.trans hbrk, hproc0, hx20F.trans hx20, hx21F, hx24F,
    by rwa [hpot] at hpotF, by simpa only [HeapRwUpgrade, hperm] using hup, hclF, ?_⟩
  simpa only [rawMetaReserveStorage, stackFrame, hspm] using
    (sepConj_mono_left (Q := ((ctx + 920#64) ↦₆₄ (-1#64))) hT)

/-- The actual initial-brk rejection comparison is included before the
complete fallback reservation and metadata activation through +672. -/
theorem raw_meta_brk_rejected_allocate [RlpRawPlaced] (s0 : State)
    (ctx prior priorArea tp : BitVec 64) (errnoVal : BitVec 32)
    {inflight : Nat} {base brkStart brk : BitVec 64}
    {liveCost peakCost peakCount : Nat} {st : MallocngSt}
    (hwf : MallocngWFInflight inflight base brkStart brk liveCost peakCost st)
    (hinflight : inflight ≤ 7) (hfree : st.freeMetas = [])
    (hbump : st.bumpMetas = []) (havail : st.availMetaPages = [])
    (hcount : totalLiveCount st ≤ peakCount)
    (hpc : s0.pc = rawPl25.base + 468#64) (hrun : s0.status = .Running)
    (hreject : s0.readReg64 .x22 ≠ s0.readReg64 .x0)
    (hsp : s0.spAligned = true) (htp : s0.tpidrEl0 = tp)
    (hctx : s0.readReg64 .x20 + lo12Of (rawPl25.ρ "__malloc_context") = ctx)
    (hpage : s0.readReg64 .x24 = 4096#64)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl s0.mem) :
    let len := 4096 * 2 ^ (st.ctx.metaAllocShift.toNat + 1)
    let pages := 2#64 <<< (st.ctx.metaAllocShift.toNat % 64)
    SepWP (rawPC25.rebase rawPl25.base (fun _ => none)) (rawPl25.base + 672#64) s0
      ((((ctx + 40#64) ↦₆₄ 0#64) ∗ ((ctx + 920#64) ↦₆₄ prior)) ∗
        (((ctx + 48#64) ↦₆₄ st.ctx.metaAllocShift) ∗ ((ctx + 72#64) ↦₆₄ priorArea) ∗
          stackFrame s0 64 ∗ ((tp - 0xa4#64) ↦₃₂ errnoVal) ∗
          ((rawMpl.ρ "__libc" + 48#64) ↦₆₄ 4096#64)))
      (fun sf Q => ∃ mb : BitVec 64, sf.sp = s0.sp ∧ sf.brk = s0.brk ∧
        MallocngProcPreserved s0 sf ∧ sf.readReg64 .x20 = s0.readReg64 .x20 ∧
        sf.readReg64 .x21 = mb + 4096#64 ∧ sf.readReg64 .x24 = 4096#64 ∧
        physPlusRw s0 ≤ physPlusRw sf ∧ HeapRwUpgrade s0.mem sf.mem [] ∧
        alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl sf.mem ∧
        (Q ⊢ rawMetaReserveStorage ctx mb pages st.ctx.metaAllocShift tp errnoVal len s0 ∗
          ((ctx + 920#64) ↦₆₄ (-1#64))))
      (fun sf => ⌜physPlusRw sf = physPlusRw s0 ∧ HeapRwUpgrade s0.mem sf.mem [] ∧
        (sf.physMemAvail < 4096 ∨ ¬ MallocngHasGap sf.mem len) ∧ sf.physMemAvail = s0.physMemAvail⌝) := by
  dsimp only
  have hreq := raw_meta_brk_initial_rejected s0 hpc hrun hreject
  rw [← emp_sepConj ((((ctx + 40#64) ↦₆₄ 0#64) ∗ ((ctx + 920#64) ↦₆₄ prior)) ∗
    (((ctx + 48#64) ↦₆₄ st.ctx.metaAllocShift) ∗ ((ctx + 72#64) ↦₆₄ priorArea) ∗
      stackFrame s0 64 ∗ ((tp - 0xa4#64) ↦₃₂ errnoVal) ∗
      ((rawMpl.ρ "__libc" + 48#64) ↦₆₄ 4096#64)))]
  refine heapVecU8_seq_frame (SepWP.mono hreq (fun _ _ _ _ hp => hp)) ?_
  intro sm Q hpcm hrunm ⟨⟨hspm, hmem, hbrk, hphys, hregs, hproc⟩, hQ⟩
  apply SepWP.weaken_pre (sepConj_mono_left hQ)
  rw [emp_sepConj]
  have hspA : sm.spAligned = true := by simpa only [State.spAligned, hspm] using hsp
  have htpM : sm.tpidrEl0 = tp := hproc.2.2.1.trans htp
  have hctxM : sm.readReg64 .x20 + lo12Of (rawPl25.ρ "__malloc_context") = ctx := by
    rw [hregs .x20]; exact hctx
  have hc : alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl sm.mem := by rwa [hmem]
  have hpot : physPlusRw sm = physPlusRw s0 := by simp only [physPlusRw, hmem, hphys]
  have hprocEq (sf : State) : MallocngProcPreserved sm sf = MallocngProcPreserved s0 sf := by
    rcases hproc with ⟨hf, ht, hp, hb, ho, hs, ha⟩
    simp only [MallocngProcPreserved, hf, ht, hp, hb, ho, hs, ha]
  have hcall := raw_meta_brk_fallback_allocate sm ctx prior priorArea tp errnoVal hwf
    hinflight hfree hbump havail hcount hpcm hrunm hspA htpM hctxM
    ((hregs .x24).trans hpage) hc
  dsimp only at hcall
  simpa only [hspm, hbrk, hregs, hmem, hphys, hprocEq, hpot, HeapRwUpgrade,
    rawMetaReserveStorage, stackFrame] using hcall

end CaseStudies.AlloyRlp.Proofs.Raw
