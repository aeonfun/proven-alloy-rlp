module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawBrkInitialFinish
import all ProofLib.SepLogic.WP.Defs

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Exact owned state after accepted initial growth, guard decommit and
common context stores. The second fresh page remains RW and transferable. -/
def rawInitialBrkStorage (ctx shift tp oldBrk : BitVec 64) (errnoVal : BitVec 32)
    (s0 : State) : SepProp :=
  (((ctx + 40#64) ↦₆₄ 1#64) ∗ ((ctx + 920#64) ↦₆₄ (oldBrk + 8192#64))) ∗
    stackFrame s0 64 ∗ ((tp - 0xa4#64) ↦₃₂ errnoVal) ∗
    (oldBrk ↦ₙ List.replicate 4096 0#8) ∗ memMapped oldBrk 4096 ∗
    ((oldBrk + 4096#64) ↦ₛ List.replicate 4096 0#8) ∗
    memMapped (oldBrk + 4096#64) 4096 ∗ ((ctx + 48#64) ↦₆₄ shift)

/-- The initial metadata brk path executes both real SVCs and its actual
result branch. Acceptance includes guard decommit and stores to +672;
collision rejection includes the complete mmap fallback through RET +368.
Terminal OOM is witnessed at the real growth or reservation SVC. No branch
success, syscall policy or physical conservation hypothesis is assumed. -/
theorem raw_meta_brk_initial_run [RlpRawPlaced] (s0 : State)
    (ctx prior tp : BitVec 64) (errnoVal : BitVec 32) (R : SepProp)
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
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl s0.mem)
    (hm : s0.mem ⊨ (((ctx + 920#64) ↦₆₄ prior) ∗
      (((ctx + 40#64) ↦₆₄ 0#64) ∗ ((ctx + 48#64) ↦₆₄ st.ctx.metaAllocShift) ∗
        stackFrame s0 64 ∗ ((tp - 0xa4#64) ↦₃₂ errnoVal))) ∗ R) :
    let len := 4096 * 2 ^ (st.ctx.metaAllocShift.toNat + 1)
    ∃ sf, Steps (rawPC25.rebase rawPl25.base (fun _ => none)) s0 sf ∧
      physPlusRw sf = physPlusRw s0 ∧ HeapRwUpgrade s0.mem sf.mem [] ∧
      ((sf.status = .Running ∧ sf.sp = s0.sp ∧
        ((sf.pc = rawPl25.base + 672#64 ∧ sf.brk = s0.brk + 8192#64 ∧
          sf.physMemAvail = s0.physMemAvail - 4096 ∧
          sf.readReg64 .x21 = s0.brk + 4096#64 ∧
          (sf.mem ⊨ rawInitialBrkStorage ctx st.ctx.metaAllocShift tp s0.brk errnoVal s0 ∗ R)) ∨
         (sf.pc = rawPl25.base + 368#64 ∧
          (sf.mem ⊨ (((rawAllocatorMmapReserveSpec tp errnoVal len).post () s0 sf ∗
            ((ctx + 48#64) ↦₆₄ st.ctx.metaAllocShift)) ∗
            (((ctx + 40#64) ↦₆₄ 0#64) ∗ ((ctx + 920#64) ↦₆₄ (-1#64)))) ∗ R)))) ∨
       (sf.status = .OutOfMemory ∧
        (sf.physMemAvail < 8192 ∨ ¬ MallocngHasGap sf.mem (pageAlignUp len)) ∧
        (sf.mem ⊨ R))) := by
  dsimp only
  let F := ((ctx + 40#64) ↦₆₄ 0#64) ∗ ((ctx + 48#64) ↦₆₄ st.ctx.metaAllocShift) ∗
    stackFrame s0 64 ∗ ((tp - 0xa4#64) ↦₃₂ errnoVal)
  have hgrow := raw_meta_brk_initial_state_complete s0 ctx prior hwf hpc hrun hctx hpage hcl
  unfold SepWP reaches_pc at hgrow
  obtain ⟨sm, hsteps, hnormal | hoom⟩ :=
    hgrow (F ∗ R) (by simpa only [F, sepConj_assoc] using hm) (hcl 25 (by decide))
  · rcases hnormal with ⟨hpcm, hrunm, Q, hQmem, hspm, hproc,
      hx1, hx24, hx22, hpot, hup, hclM, hx20, hresult⟩
    have hspA : sm.spAligned = true := by simpa only [State.spAligned, hspm] using hsp
    have htpM : sm.tpidrEl0 = tp := hproc.2.2.1.trans htp
    have hctxM : sm.readReg64 .x20 + lo12Of (rawPl25.ρ "__malloc_context") = ctx := by
      rw [hx20]; exact hctxPage
    rcases hresult with ⟨hx0, hbrk, hphys, hperm, hfit, hbudget, hQ⟩ |
      ⟨hx0, hbrk, hphys, hperm, hQ⟩
    · have hmin : 65536 ≤ s0.brk.toNat := by
        have h := hwf.brk_bounds
        have hb : 65536 ≤ s0.brkStart.toNat := h.1
        omega
      have hcall := raw_meta_brk_initial_accepted_finish sm ctx 0#64 s0.brk
        (s0.brk + 8192#64) tp errnoVal (List.replicate 4096 0#8)
        (by simp) hmin (Nat.dvd_of_mod_eq_zero hwf.brk_bounds.2.2.1)
        (by omega) hpcm hrunm hspA htpM hx1 hctxM hx24 hx22 hx0 hclM
      have hmpre : sm.mem ⊨
          ((((ctx + 920#64) ↦₆₄ s0.brk) ∗ stackFrame sm 64 ∗
            ((tp - 0xa4#64) ↦₃₂ errnoVal) ∗
            (s0.brk ↦ₛ List.replicate 4096 0#8) ∗ memMapped s0.brk 4096) ∗
            ((ctx + 40#64) ↦₆₄ 0#64)) ∗
          ((((s0.brk + 4096#64) ↦ₛ List.replicate 4096 0#8) ∗
            memMapped (s0.brk + 4096#64) 4096 ∗ ((ctx + 48#64) ↦₆₄ st.ctx.metaAllocShift)) ∗ R) := by
        apply Satisfies.mono (Entails.trans (sepConj_mono_left hQ) ?_) hQmem
        rw [show (8192 : Nat) = 4096 + 4096 by rfl,
          pointsToBytes_replicate_split, memMapped_split _ 4096 4096 (by decide)]
        simp only [F, stackFrame, hspm]
        sep_frame
      unfold SepWP reaches_pc at hcall
      obtain ⟨sf, htail, hout⟩ := hcall _ hmpre (hclM 25 (by decide))
      rcases hout with ⟨hpcf, hrunf, T, hTmem, hTf, hT⟩ | ⟨_, hfalse⟩
      · rcases hTf with ⟨_, _, _, hx21F, _, _, hspF, hbrkF, hphysF, hpotF, _, _, hsubset⟩
        refine ⟨sf, hsteps.trans htail, hpotF.trans hpot,
          (fun a hm hr => hup a hm (hsubset a hr)), Or.inl
          ⟨hrunf, hspF.trans hspm, Or.inl ⟨hpcf, hbrkF.trans hbrk, ?_, ?_, ?_⟩⟩⟩
        · omega
        · rw [hx21F]; bv_arith
        · apply Satisfies.mono (Entails.trans (sepConj_mono_left hT) ?_) hTmem
          simp only [rawInitialBrkStorage, stackFrame, hspm]
          sep_frame
      · exact (not_satisfies_false_sepConj hfalse).elim
    · have hreject : sm.readReg64 .x22 ≠ sm.readReg64 .x0 := by
        rw [hx22, hx0]; bv_arith
      have hcall := raw_meta_brk_rejected_reserve sm ctx s0.brk tp errnoVal hwf
        hinflight hfree hbump havail hcount hpcm hrunm hreject hspA htpM hctxM hx24 hclM
      dsimp only at hcall
      have hmpre : sm.mem ⊨
          (((((ctx + 40#64) ↦₆₄ 0#64) ∗ ((ctx + 920#64) ↦₆₄ s0.brk)) ∗
            ((ctx + 48#64) ↦₆₄ st.ctx.metaAllocShift) ∗ stackFrame sm 64 ∗
            ((tp - 0xa4#64) ↦₃₂ errnoVal))) ∗ R := by
        apply Satisfies.mono (Entails.trans (sepConj_mono_left hQ) ?_) hQmem
        simp only [F, stackFrame, hspm]
        sep_frame
      obtain ⟨hpost, _⟩ := raw_mmap_reserve_entry_congr s0 sm tp errnoVal
        (4096 * 2 ^ (st.ctx.metaAllocShift.toNat + 1)) hspm hbrk hperm hphys hproc
      unfold SepWP reaches_pc at hcall
      obtain ⟨sf, htail, hout⟩ := hcall R hmpre (hclM 25 (by decide))
      rcases hout with ⟨hpcf, hrunf, T, hTmem, hspF, hpotF, hT⟩ | ⟨hstatus, hOom⟩
      · have hmem := Satisfies.mono (sepConj_mono_left hT) hTmem
        have hres := hmem
        simp only [rawAllocatorMmapReserveSpec, sepExists_sepConj_left] at hres
        rw [satisfies_sepExists] at hres
        obtain ⟨mb, hres⟩ := hres
        simp only [sepConj_assoc, satisfies_pure_sepConj] at hres
        rcases hres.1 with ⟨_, _, _, _, _, _, _, _, hpermF, _⟩
        have hupF : HeapRwUpgrade s0.mem sf.mem [] := by
          apply raw_rw_upgrade_of_subset
          intro a hr
          rw [← hperm]
          exact raw_rw_subset_reserve sm.mem mb
            (pageAlignUp (4096 * 2 ^ (st.ctx.metaAllocShift.toNat + 1))) a
            (by rwa [← hpermF])
        refine ⟨sf, hsteps.trans htail, hpotF.trans hpot, hupF,
          Or.inl ⟨hrunf, hspF.trans hspm, Or.inr ⟨hpcf, ?_⟩⟩⟩
        simpa only [hpost sf] using hmem
      · simp only [sepConj_assoc, satisfies_pure_sepConj, rawAllocatorMmapReserveSpec] at hOom
        have hupF : HeapRwUpgrade s0.mem sf.mem [] :=
          heapRwUpgrade_of_perm _ _ [] (fun a => congrFun
            (hOom.2.1.2.2.2.1.trans hperm) a)
        exact ⟨sf, hsteps.trans htail, hOom.1.trans hpot, hupF,
          Or.inr ⟨hstatus, Or.inr hOom.2.1.2.2.2.2.2.2, hOom.2.2⟩⟩
  · simp only [satisfies_pure_sepConj] at hoom
    rcases hoom with ⟨hstatus, ⟨hperm, _, hpot, hshort⟩, hmem⟩
    exact ⟨sm, hsteps, hpot, heapRwUpgrade_of_perm _ _ [] (fun a => congrFun hperm a), Or.inr ⟨hstatus, Or.inl hshort, Satisfies.drop_left hmem⟩⟩

end CaseStudies.AlloyRlp.Proofs.Raw
