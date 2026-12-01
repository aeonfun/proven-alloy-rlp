module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawSlotSingletonRoot
public import CaseStudies.AlloyRlp.Proofs.HeaderRawSlotSlowReturn

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
set_option Elab.async false

/-- All original alloc_slot entry branches for a class whose actual count
model selects root construction. Availability, slow dequeuing, null head and
singleton exhaustion are all decided from the owned heap, not assumed by
the caller. Nested construction remains the separate induction step. -/
theorem raw_slot_root_case_return [RlpRawPlaced]
    {sc req inflight : Nat} (hsc : sc < 48) (hReq : req ≤ nominalSlotCap sc)
    {γ : GhostName} {tp : BitVec 64} {liveCost peakCost peakCount : Nat} {st : MallocngSt}
    (hInflight : inflight + allocSlotDepthBound sc ≤ 6) (hCount : totalLiveCount st ≤ peakCount)
    (hRoot : ∀ hu : sc < st.ctx.usageByClass.length,
      2048 < Cost.cntSel sc (st.ctx.usageByClass[sc]'hu).toNat * slotStride sc + 16)
    (s0 : State) (hpc : s0.pc = rawPl26.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (htp : s0.tpidrEl0 = tp)
    (hw0 : (s0.readReg32 .x0).toNat = sc) (hx1 : (s0.readReg64 .x1).toNat = req)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl s0.mem) :
    SepWP (rawPC26.rebase rawPl26.base (fun _ => none)) (s0.readReg64 .lr) s0
      (stackFrame s0 ((allocSlotDepthBound sc + 1) * 96 + 224) ∗
       MallocngRoTablesA (rawAllocatorAddrs rawMpl) ∗
       MallocngCoreStInflightA inflight γ (rawAllocatorAddrs rawMpl)
         s0.brkStart s0.brk liveCost peakCost st ∗ MallocngRuntime (rawAllocatorAddrs rawMpl) tp)
      (sepPostState (fun sf => sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧
        alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl sf.mem ∧ physPlusRw s0 ≤ physPlusRw sf ∧
        rwBytes sf.mem ≤ rwBytes s0.mem + 4096 + allocSlotPlacedByteBound sc peakCount ∧
        s0.physMemAvail ≤ sf.physMemAvail + 4096 + allocSlotPlacedByteBound sc peakCount)
        (fun sf => rawSlotFullPostProp sc req inflight γ tp s0.brkStart liveCost peakCost peakCount st s0 sf ∗
          (if sf.brk = s0.brk then emp else
            memMapped s0.brk (if st.ctx.initDone = 0#32 then 8192 else 4096))))
      (fun sf => ⌜RawSlotGroupRootOom st s0 sf sc peakCount⌝) := by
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
  have hExisting
      (he : SepWP (rawPC26.rebase rawPl26.base (fun _ => none)) (s0.readReg64 .lr) s0 Pre
        (fun sf Q => RawSlotPureStatePres s0 sf ∧
          (Q ⊢ rawSlotFullPostProp sc req inflight γ tp s0.brkStart liveCost peakCost peakCount st s0 sf) ∧
          sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf)) :
      SepWP (rawPC26.rebase rawPl26.base (fun _ => none)) (s0.readReg64 .lr) s0 Pre
        (sepPostState (fun sf => sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧
          alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl sf.mem ∧ physPlusRw s0 ≤ physPlusRw sf ∧
          rwBytes sf.mem ≤ rwBytes s0.mem + 4096 + allocSlotPlacedByteBound sc peakCount ∧
          s0.physMemAvail ≤ sf.physMemAvail + 4096 + allocSlotPlacedByteBound sc peakCount)
          (fun sf => rawSlotFullPostProp sc req inflight γ tp s0.brkStart liveCost peakCost peakCount st s0 sf ∗
            (if sf.brk = s0.brk then emp else
              memMapped s0.brk (if st.ctx.initDone = 0#32 then 8192 else 4096))))
        (fun sf => ⌜RawSlotGroupRootOom st s0 sf sc peakCount⌝) := by
    have he' := SepWP.mono he (fun _ _ _ _ h => h)
      (oom' := fun sf => ⌜RawSlotGroupRootOom st s0 sf sc peakCount⌝)
      (by intro sf R _ ho; simp at ho)
    refine SepWP.mono_frozen (Φ := alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl)
      (fun _ _ h hf => h.of_keepsFrozen hf) hcl he' ?_
    rintro sf Q _ _ hclf ⟨hp, hQ, hsp_f, hcs⟩
    have hrw : rwBytes sf.mem = rwBytes s0.mem := rwBytes_congr (fun a => congrFun hp.2.2 a)
    have hpot : physPlusRw sf = physPlusRw s0 := by simp only [physPlusRw, hrw, hp.2.1]
    refine ⟨⟨hsp_f, hcs, hclf, by omega, by omega, by have := hp.2.1; omega⟩, ?_⟩
    simpa only [hp.1.2.1, ite_true, sepConj_emp] using hQ
  by_cases hZero : st.ctx.active[sc]'hAct = 0#64
  · exact raw_slot_null_root_return hsc hReq hInflight hCount (fun _ => hZero) hRoot
      s0 hpc hrun hsp htp hw0 hx1 hcl
  · obtain ⟨g, hg, hMeta, hScEq, _⟩ := active_head_group_of_nonzero hwf hAct hList hZero
    have hHead : ∀ h : sc < st.ctx.active.length, st.ctx.active[sc]'h = g.metaPtr := fun _ => hMeta.symm
    by_cases hAv : g.availMask = 0#32
    · by_cases hSlow : g.freedMask ≠ 0#32 ∨ g.next ≠ g.metaPtr
      · exact hExisting (raw_slot_slow_return hsc hReq hg hScEq hHead hAv hSlow
          s0 hpc hrun hsp hw0 hx1 hcl)
      · have hFr : g.freedMask = 0#32 := by
          apply Classical.byContradiction
          intro hn
          exact hSlow (Or.inl hn)
        have hNx : g.next = g.metaPtr := by
          apply Classical.byContradiction
          intro hn
          exact hSlow (Or.inr hn)
        exact raw_slot_singleton_root_return hsc hReq hInflight hCount hg hScEq hHead hAv hFr hNx hRoot
          s0 hpc hrun hsp htp hw0 hx1 hcl
    · exact hExisting (raw_slot_available_return hsc hReq hg hScEq hHead hAv
        s0 hpc hrun hsp hw0 hx1 hcl)

end CaseStudies.AlloyRlp.Proofs.Raw
