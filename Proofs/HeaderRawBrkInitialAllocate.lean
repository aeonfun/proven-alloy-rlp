module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawBrkFallbackAllocate

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Exact alternatives at the common metadata entry after initial brk
setup. Both retain all original caller storage and fresh mapping ownership. -/
def rawInitialMetaPost [RlpRawPlaced] (ctx priorArea tp : BitVec 64)
    (errnoVal : BitVec 32) (st : MallocngSt) (s0 sf : State) (Q : SepProp) : Prop :=
  sf.sp = s0.sp ∧ MallocngProcPreserved s0 sf ∧
    sf.readReg64 .x20 = s0.readReg64 .x20 ∧ sf.readReg64 .x24 = 4096#64 ∧
    physPlusRw s0 ≤ physPlusRw sf ∧ HeapRwUpgrade s0.mem sf.mem [] ∧
    alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl sf.mem ∧
    ((sf.brk = s0.brk + 8192#64 ∧ sf.physMemAvail = s0.physMemAvail - 4096 ∧
      sf.readReg64 .x21 = s0.brk + 4096#64 ∧
      (Q ⊢ rawInitialBrkStorage ctx st.ctx.metaAllocShift tp s0.brk errnoVal s0 ∗
        (((ctx + 72#64) ↦₆₄ priorArea) ∗ ((rawMpl.ρ "__libc" + 48#64) ↦₆₄ 4096#64)))) ∨
     (sf.brk = s0.brk ∧ ∃ mb : BitVec 64, sf.readReg64 .x21 = mb + 4096#64 ∧
      (Q ⊢ rawMetaReserveStorage ctx mb (2#64 <<< (st.ctx.metaAllocShift.toNat % 64))
        st.ctx.metaAllocShift tp errnoVal (4096 * 2 ^ (st.ctx.metaAllocShift.toNat + 1)) s0 ∗
        ((ctx + 920#64) ↦₆₄ (-1#64)))))

/-- Complete initial metadata brk setup reaches the common +672 entry
on both normal paths: accepted growth/decommit and rejected growth/full
mmap fallback/activation. Both actual terminal OOM paths are retained.
There is no allocation-success, policy or physical-accounting premise. -/
theorem raw_meta_brk_initial_allocate [RlpRawPlaced] (s0 : State)
    (ctx prior priorArea tp : BitVec 64) (errnoVal : BitVec 32)
    {inflight : Nat} {base : BitVec 64} {liveCost peakCost peakCount : Nat} {st : MallocngSt}
    (hwf : MallocngWFInflight inflight base s0.brkStart s0.brk liveCost peakCost st)
    (hinflight : inflight ≤ 7) (hfree : st.freeMetas = [])
    (hbump : st.bumpMetas = []) (havail : st.availMetaPages = [])
    (hcount : totalLiveCount st ≤ peakCount)
    (hpc : s0.pc = rawPl25.base + 424#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (htp : s0.tpidrEl0 = tp)
    (hctx : s0.readReg64 .x1 = ctx)
    (hctxPage : s0.readReg64 .x20 + lo12Of (rawPl25.ρ "__malloc_context") = ctx)
    (hpage : s0.readReg64 .x24 = 4096#64)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl s0.mem) :
    SepWP (rawPC25.rebase rawPl25.base (fun _ => none)) (rawPl25.base + 672#64) s0
      (((ctx + 920#64) ↦₆₄ prior) ∗
        (((ctx + 40#64) ↦₆₄ 0#64) ∗ ((ctx + 48#64) ↦₆₄ st.ctx.metaAllocShift) ∗
          ((ctx + 72#64) ↦₆₄ priorArea) ∗ stackFrame s0 64 ∗
          ((tp - 0xa4#64) ↦₃₂ errnoVal) ∗ ((rawMpl.ρ "__libc" + 48#64) ↦₆₄ 4096#64)))
      (rawInitialMetaPost ctx priorArea tp errnoVal st s0)
      (fun sf => ⌜physPlusRw sf = physPlusRw s0 ∧ HeapRwUpgrade s0.mem sf.mem [] ∧
        (sf.physMemAvail < 8192 ∨ ¬ MallocngHasGap sf.mem
          (4096 * 2 ^ (st.ctx.metaAllocShift.toNat + 1))) ∧ sf.physMemAvail = s0.physMemAvail⌝) := by
  have hreq := raw_meta_brk_initial_state_complete s0 ctx prior hwf hpc hrun hctx hpage hcl
  have hreq' := SepWP.mono hreq (fun _ _ _ _ hp => hp)
    (oom' := fun sf => ⌜physPlusRw sf = physPlusRw s0 ∧ HeapRwUpgrade s0.mem sf.mem [] ∧
      (sf.physMemAvail < 8192 ∨ ¬ MallocngHasGap sf.mem
        (4096 * 2 ^ (st.ctx.metaAllocShift.toNat + 1))) ∧ sf.physMemAvail = s0.physMemAvail⌝) (by
          intro sf R _ hm
          rw [satisfies_pure_sepConj] at hm ⊢
          rcases hm with ⟨⟨hperm, hphysF, hpot, hshort⟩, hR⟩
          exact ⟨⟨hpot, heapRwUpgrade_of_perm _ _ [] (fun a => congrFun hperm a),
            Or.inl hshort, hphysF⟩, hR⟩)
  refine heapVecU8_seq_frame hreq' ?_
  intro sm Q hpcm hrunm
    ⟨hspm, hproc, hx1, hx24, hx22, hpot, hup, hclM, hx20, hresult⟩
  have hspA : sm.spAligned = true := by simpa only [State.spAligned, hspm] using hsp
  have htpM : sm.tpidrEl0 = tp := hproc.2.2.1.trans htp
  have hctxM : sm.readReg64 .x20 + lo12Of (rawPl25.ρ "__malloc_context") = ctx := by
    rw [hx20]; exact hctxPage
  rcases hresult with ⟨hx0, hbrk, hphys, hperm, hfit, hbudget, hQ⟩ |
    ⟨hx0, hbrk, hphys, hperm, hQ⟩
  · apply SepWP.weaken_pre (Entails.trans (sepConj_mono_left hQ) (show
      (((s0.brk ↦ₛ List.replicate 8192 0#8) ∗ memMapped s0.brk 8192) ∗
        ((ctx + 920#64) ↦₆₄ s0.brk)) ∗
        (((ctx + 40#64) ↦₆₄ 0#64) ∗ ((ctx + 48#64) ↦₆₄ st.ctx.metaAllocShift) ∗
          ((ctx + 72#64) ↦₆₄ priorArea) ∗ stackFrame s0 64 ∗
          ((tp - 0xa4#64) ↦₃₂ errnoVal) ∗ ((rawMpl.ρ "__libc" + 48#64) ↦₆₄ 4096#64)) ⊢
      ((((ctx + 920#64) ↦₆₄ s0.brk) ∗ stackFrame sm 64 ∗
        ((tp - 0xa4#64) ↦₃₂ errnoVal) ∗ (s0.brk ↦ₛ List.replicate 4096 0#8) ∗
        memMapped s0.brk 4096) ∗ ((ctx + 40#64) ↦₆₄ 0#64)) ∗
      (((s0.brk + 4096#64) ↦ₛ List.replicate 4096 0#8) ∗
        memMapped (s0.brk + 4096#64) 4096 ∗ ((ctx + 48#64) ↦₆₄ st.ctx.metaAllocShift) ∗
        ((ctx + 72#64) ↦₆₄ priorArea) ∗ ((rawMpl.ρ "__libc" + 48#64) ↦₆₄ 4096#64)) from by
          rw [show (8192 : Nat) = 4096 + 4096 by rfl, pointsToBytes_replicate_split,
            memMapped_split _ 4096 4096 (by decide)]
          simp only [stackFrame, hspm]; sep_frame))
    have hmin : 65536 ≤ s0.brk.toNat := by
      have hb : 65536 ≤ s0.brkStart.toNat := hwf.brk_bounds.1
      have he := hwf.brk_bounds.2.2.2.1
      omega
    have hcall := raw_meta_brk_initial_accepted_finish sm ctx 0#64 s0.brk
      (s0.brk + 8192#64) tp errnoVal (List.replicate 4096 0#8) (by simp)
      hmin (Nat.dvd_of_mod_eq_zero hwf.brk_bounds.2.2.1) (by omega)
      hpcm hrunm hspA htpM hx1 hctxM hx24 hx22 hx0 hclM
    refine heapVecU8_seq_frame (SepWP.mono hcall (fun _ _ _ _ hp => hp)) ?_
    intro sf T hpcf hrunf
      ⟨⟨_, _, hx20F, hx21F, _, hx24F, hspF, hbrkF, hphysF, hpotF, hprocF, hclF, hsubset⟩, hT⟩
    have hproc0 : MallocngProcPreserved s0 sf := by
      rcases hproc with ⟨hf, ht, hp, hb, ho, hs, ha⟩
      simpa only [MallocngProcPreserved, hf, ht, hp, hb, ho, hs, ha] using hprocF
    apply SepWP.done hpcf hrunf
    refine ⟨hspF.trans hspm, hproc0, hx20F.trans hx20, hx24F, ?_,
      (fun a hm hr => hup a hm (hsubset a hr)), hclF, Or.inl ?_⟩
    · rw [hpotF, hpot]
      exact Nat.le_refl _
    · refine ⟨hbrkF.trans hbrk, by omega, by rw [hx21F]; bv_arith, ?_⟩
      apply Entails.trans (sepConj_mono_left hT)
      simp only [rawInitialBrkStorage, stackFrame, hspm]
      sep_frame
  · apply SepWP.weaken_pre (Entails.trans (sepConj_mono_left hQ) (show
      ((ctx + 920#64) ↦₆₄ s0.brk) ∗
        (((ctx + 40#64) ↦₆₄ 0#64) ∗ ((ctx + 48#64) ↦₆₄ st.ctx.metaAllocShift) ∗
          ((ctx + 72#64) ↦₆₄ priorArea) ∗ stackFrame s0 64 ∗
          ((tp - 0xa4#64) ↦₃₂ errnoVal) ∗ ((rawMpl.ρ "__libc" + 48#64) ↦₆₄ 4096#64)) ⊢
      ((((ctx + 40#64) ↦₆₄ 0#64) ∗ ((ctx + 920#64) ↦₆₄ s0.brk)) ∗
        (((ctx + 48#64) ↦₆₄ st.ctx.metaAllocShift) ∗ ((ctx + 72#64) ↦₆₄ priorArea) ∗
          stackFrame sm 64 ∗ ((tp - 0xa4#64) ↦₃₂ errnoVal) ∗
          ((rawMpl.ρ "__libc" + 48#64) ↦₆₄ 4096#64))) from by
            simp only [stackFrame, hspm]; sep_frame))
    have hreject : sm.readReg64 .x22 ≠ sm.readReg64 .x0 := by rw [hx22, hx0]; bv_arith
    have hcall := raw_meta_brk_rejected_allocate sm ctx s0.brk priorArea tp errnoVal hwf
      hinflight hfree hbump havail hcount hpcm hrunm hreject hspA htpM hctxM hx24 hclM
    refine SepWP.mono hcall ?_ ?_
    · intro sf T _ _ ⟨mb, hspF, hbrkF, hprocF, hx20F, hx21F, hx24F, hpotF, hupF, hclF, hT⟩
      have hproc0 : MallocngProcPreserved s0 sf := by
        rcases hproc with ⟨hf, ht, hp, hb, ho, hs, ha⟩
        simpa only [MallocngProcPreserved, hf, ht, hp, hb, ho, hs, ha] using hprocF
      refine ⟨hspF.trans hspm, hproc0, hx20F.trans hx20, hx24F, by rwa [hpot] at hpotF,
        by simpa only [HeapRwUpgrade, hperm] using hupF, hclF,
        Or.inr ⟨hbrkF.trans hbrk, mb, hx21F, ?_⟩⟩
      simpa only [rawMetaReserveStorage, stackFrame, hspm] using hT
    · intro sf R _ hm
      rw [satisfies_pure_sepConj] at hm ⊢
      rcases hm with ⟨⟨hpotF, hupF, hshort, hphysF⟩, hR⟩
      refine ⟨⟨hpotF.trans hpot, by simpa only [HeapRwUpgrade, hperm] using hupF, ?_, hphysF.trans hphys⟩, hR⟩
      rcases hshort with hshort | hgap
      · exact Or.inl (by omega)
      · exact Or.inr hgap

end CaseStudies.AlloyRlp.Proofs.Raw
