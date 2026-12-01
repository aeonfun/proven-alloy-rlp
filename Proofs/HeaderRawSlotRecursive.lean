module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawSlotSingletonNested

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
set_option Elab.async false

/-- Exhaustive actual entry dispatch and group construction, using the
induction hypothesis solely at smaller parent depths. All branch guards
come from the original owned core. -/
theorem raw_slot_recursive_step [RlpRawPlaced] (sc : Nat)
    (hRec : ∀ pSc, pSc < 48 → allocSlotDepthBound pSc < allocSlotDepthBound sc → RawSlotRecursiveStmt pSc) :
    RawSlotRecursiveStmt sc := by
  intro req inflight hsc hReq hInflight γ tp liveCost peakCost peakCount st hCount
    s0 hpc hrun hsp htp hw0 hx1 hcl
  let A := rawAllocatorAddrs rawMpl
  let Core := MallocngCoreStInflightA inflight γ A s0.brkStart s0.brk liveCost peakCost st
  let Pre := stackFrame s0 ((allocSlotDepthBound sc + 1) * 96 + 224) ∗
    MallocngRoTablesA A ∗ Core ∗ MallocngRuntime A tp
  change SepWP _ _ _ Pre _ _
  have hPre : Pre = Core ∗ (stackFrame s0 ((allocSlotDepthBound sc + 1) * 96 + 224) ∗
      MallocngRoTablesA A ∗ MallocngRuntime A tp) := by dsimp only [Pre]; ac_rfl
  rw [hPre]
  apply sepWP_coreSt_wf
  intro hwf
  apply SepWP.weaken_pre (Entails.of_eq hPre.symm)
  have hAct : sc < st.ctx.active.length := by rw [hwf.ctx_lens.1]; exact hsc
  have hList : sc < st.activeLists.length := by rw [hwf.ctx_lens.2.2.2.2.2]; exact hsc
  have hBound : 4096 + allocSlotPlacedByteBound sc peakCount ≤ rawSlotPhysicalBound sc peakCount := by
    unfold rawSlotPhysicalBound
    have hm := Nat.mul_le_mul_right 4096 (show 1 ≤ allocSlotDepthBound sc + 1 by omega)
    omega
  by_cases hRoot : ∀ hu : sc < st.ctx.usageByClass.length,
      2048 < Cost.cntSel sc (st.ctx.usageByClass[sc]'hu).toNat * slotStride sc + 16
  · refine SepWP.mono (raw_slot_root_case_return hsc hReq hInflight hCount hRoot
      s0 hpc hrun hsp htp hw0 hx1 hcl) ?_ ?_
    · rintro sf Q _ _ ⟨⟨hs, hcs, hc, hp, hr, hf⟩, hQ⟩
      refine ⟨⟨hs, hcs, hc, hp, by omega, by omega⟩, Entails.trans hQ ?_⟩
      exact Entails.sepExists_intro
        (if sf.brk = s0.brk then emp else memMapped s0.brk (if st.ctx.initDone = 0#32 then 8192 else 4096))
    · intro sf R _ ho
      rw [satisfies_pure_sepConj] at ho ⊢
      exact ⟨.root ho.1, ho.2⟩
  have hNested : ∀ hu : sc < st.ctx.usageByClass.length,
      Cost.cntSel sc (st.ctx.usageByClass[sc]'hu).toNat * slotStride sc + 16 ≤ 2048 := by
    intro hu
    apply Classical.byContradiction
    intro hn
    apply hRoot
    intro hi
    exact Nat.lt_of_not_ge hn
  have hExisting
      (he : SepWP (rawPC26.rebase rawPl26.base (fun _ => none)) (s0.readReg64 .lr) s0 Pre
        (fun sf Q => RawSlotPureStatePres s0 sf ∧
          (Q ⊢ rawSlotFullPostProp sc req inflight γ tp s0.brkStart liveCost peakCost peakCount st s0 sf) ∧
          sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf)) :
      SepWP (rawPC26.rebase rawPl26.base (fun _ => none)) (s0.readReg64 .lr) s0 Pre
        (sepPostState (RawSlotRecursiveStable sc peakCount s0)
          (rawSlotRecursivePost sc req inflight γ tp s0.brkStart liveCost peakCost peakCount st s0))
        (fun sf => ⌜RawSlotRecursiveOom st s0 sf sc peakCount⌝) := by
    have he' := SepWP.mono he (fun _ _ _ _ h => h)
      (oom' := fun sf => ⌜RawSlotRecursiveOom st s0 sf sc peakCount⌝) (by intro sf R _ ho; simp at ho)
    refine SepWP.mono_frozen (Φ := alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl)
      (fun _ _ h hf => h.of_keepsFrozen hf) hcl he' ?_
    rintro sf Q _ _ hclf ⟨hp, hQ, hsp_f, hcs⟩
    have hrw : rwBytes sf.mem = rwBytes s0.mem := rwBytes_congr (fun a => congrFun hp.2.2 a)
    have hpot : physPlusRw sf = physPlusRw s0 := by simp only [physPlusRw, hrw, hp.2.1]
    refine ⟨⟨hsp_f, hcs, hclf, Nat.le_of_eq hpot.symm, ?_, ?_⟩, Entails.trans hQ ?_⟩
    · rw [hrw]
      exact Nat.le_add_right _ _
    · rw [hp.2.1]
      exact Nat.le_add_right _ _
    apply Entails.trans (Q := rawSlotFullPostProp sc req inflight γ tp s0.brkStart liveCost peakCost peakCount st s0 sf ∗ emp)
    · exact Entails.of_eq (sepConj_emp _).symm
    · exact Entails.sepExists_intro emp
  by_cases hZero : st.ctx.active[sc]'hAct = 0#64
  · exact raw_slot_null_nested_return hsc hReq hInflight hCount (fun _ => hZero) hNested hRec
      s0 hpc hrun hsp htp hw0 hx1 hcl
  · obtain ⟨g, hg, hMeta, hScEq, _⟩ := active_head_group_of_nonzero hwf hAct hList hZero
    have hHead : ∀ h : sc < st.ctx.active.length, st.ctx.active[sc]'h = g.metaPtr := fun _ => hMeta.symm
    by_cases hAv : g.availMask = 0#32
    · by_cases hSlow : g.freedMask ≠ 0#32 ∨ g.next ≠ g.metaPtr
      · exact hExisting (raw_slot_slow_return hsc hReq hg hScEq hHead hAv hSlow
          s0 hpc hrun hsp hw0 hx1 hcl)
      · have hFr : g.freedMask = 0#32 := by
          apply Classical.byContradiction; intro hn; exact hSlow (Or.inl hn)
        have hNx : g.next = g.metaPtr := by
          apply Classical.byContradiction; intro hn; exact hSlow (Or.inr hn)
        exact raw_slot_singleton_nested_return hsc hReq hInflight hCount hg hScEq hHead hAv hFr hNx hNested hRec
          s0 hpc hrun hsp htp hw0 hx1 hcl
    · exact hExisting (raw_slot_available_return hsc hReq hg hScEq hHead hAv
        s0 hpc hrun hsp hw0 hx1 hcl)

/-- Complete actual recursive alloc_slot for every heap, class and request
in its internal calling convention. Depth induction discharges the local
recursive-call premise; no allocator or recursive-callee assumption remains.
The reviewed decoder's false-OOM obligation remains to be discharged. -/
theorem raw_slot_recursive_return [RlpRawPlaced] (sc : Nat) : RawSlotRecursiveStmt sc := by
  have h : ∀ d, ∀ sc, allocSlotDepthBound sc = d → RawSlotRecursiveStmt sc := by
    intro d
    induction d using Nat.strongRecOn with
    | ind d ih =>
      intro sc hd
      apply raw_slot_recursive_step sc
      intro pSc hpSc hDepth
      exact ih (allocSlotDepthBound pSc) (by omega) pSc rfl
  exact h (allocSlotDepthBound sc) sc rfl

end CaseStudies.AlloyRlp.Proofs.Raw
