module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawLazyDispatch
public import CaseStudies.AlloyRlp.Proofs.HeaderRawMetaReserveSaved

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs
open VerifiedLibraries.Mallocng.Proofs.AllocMetaFullH

set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Exact context and caller ownership after lazy init and the common slow
prologue. No intermediate initialized allocator invariant is asserted. -/
def rawLazySlowStorage [RlpRawPlaced] (γ : GhostName) (st : MallocngSt)
    (entry : State) (sec : BitVec 64) : SepProp :=
  rawMetaSavedRegs (entry.sp - 80#64) entry ∗ memRegion (entry.sp - 16#64) 16 ∗
    CtxCells (rawPl25.ρ "__malloc_context") {st.ctx with secret := sec, initDone := 1#32} ∗
    ((rawPl25.ρ "__libc" + 8#64) ↦₆₄ st.auxvPtr) ∗
    ((rawPl25.ρ "__libc" + 48#64) ↦₆₄ 4096#64) ∗
    MallocngAuxvState γ st.auxvPtr st.auxvSnap

def rawLazySlowStable [RlpRawPlaced] (entry sf : State) : Prop :=
  sf.sp = entry.sp - 80#64 ∧
    sf.readReg64 .x1 = rawPl25.ρ "__malloc_context" ∧ sf.readReg64 .x2 = 0#64 ∧
    sf.readReg64 .x20 + lo12Of (rawPl25.ρ "__malloc_context") =
      rawPl25.ρ "__malloc_context" ∧ sf.readReg64 .x24 = 4096#64 ∧
    Cs25Preserved entry sf ∧ MallocngProcPreserved entry sf ∧ sf.brk = entry.brk ∧
    sf.mem.perm = entry.mem.perm ∧ sf.physMemAvail = entry.physMemAvail ∧
    physPlusRw sf = physPlusRw entry ∧ HeapRwUpgrade entry.mem sf.mem [] ∧
    alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl sf.mem

/-- Actual function entry, complete auxv/memcpy lazy initialization and
common slow prologue through +260. Every empty-list/count fact comes from
the original inflight invariant; every saved-register value comes from
the actual entry and initialization trace. -/
theorem raw_meta_lazy_slow_state_entry [RlpRawPlaced] (s0 : State) (st : MallocngSt)
    {inflight liveCost peakCost : Nat} {base brkStart brk : BitVec 64}
    (hwf : MallocngWFInflight inflight base brkStart brk liveCost peakCost st)
    (hzero : st.ctx.initDone = 0#32) (γ : GhostName)
    (hpc : s0.pc = rawPl25.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl s0.mem) :
    SepWP (rawPC25.rebase rawPl25.base (fun _ => none)) (rawPl25.base + 260#64) s0
      (CtxCells (rawPl25.ρ "__malloc_context") st.ctx ∗ stackFrame s0 80 ∗
        ((rawPl25.ρ "__libc" + 8#64) ↦₆₄ st.auxvPtr) ∗
        MallocngAuxvState γ st.auxvPtr st.auxvSnap ∗
        ((rawPl25.ρ "__libc" + 48#64) ↦₆₄ 4096#64))
      (sepPost (rawLazySlowStable s0)
        (∃∗ sec : BitVec 64, rawLazySlowStorage γ st s0 sec)) := by
  have he := (hwf.initZero_wf hzero).1
  have hfree : st.ctx.freeMetaHead = 0#64 := by rw [he]; rfl
  have hbump : st.ctx.availMetaCount = 0#64 := by rw [he]; rfl
  have hpages : st.ctx.availMetaAreaCount = 0#64 := by rw [he]; rfl
  refine SepWP.bind_sepPost
    (raw_meta_lazy_state_entry s0 st.ctx hzero γ st.auxvPtr st.auxvSnap hpc hrun hsp hcl)
    (F := ((rawPl25.ρ "__libc" + 48#64) ↦₆₄ 4096#64)) (by sep_entail) ?_
  intro sm hpcm hrunm
    ⟨hspm, hctx, hcs, hproc, hbrk, hperm, hphys, hpot, _, hclM⟩
  simp only [sepExists_sepConj_left]
  apply SepWP.exists_elim
  intro sec
  unfold rawLazyStateStorage
  have hspA : sm.spAligned = true := by
    simpa only [State.spAligned, hspm] using spAligned_sub s0.sp 80#64 hsp
  have hs : memRegion (s0.sp - 48#64) 48 =
      memRegion (sm.sp + 32#64) 32 ∗ memRegion (s0.sp - 16#64) 16 := by
    rw [show (48 : Nat) = 32 + 16 by rfl, memRegion_split _ 32 16 (by decide)]
    rw [hspm]
    congr 1 <;> congr 1 <;> bv_arith
  rw [hs]
  have hrest : CtxCells (rawPl25.ρ "__malloc_context")
      {st.ctx with secret := sec, initDone := 1#32} =
      (rawPl25.ρ "__malloc_context" ↦₆₄ sec) ∗
      ((rawPl25.ρ "__malloc_context" + 8#64) ↦₃₂ 1#32) ∗
      ((rawPl25.ρ "__malloc_context" + 12#64) ↦₃₂ st.ctx.mmapCounter) ∗
      ((rawPl25.ρ "__malloc_context" + 16#64) ↦₆₄ 0#64) ∗
      ((rawPl25.ρ "__malloc_context" + 24#64) ↦₆₄ st.ctx.availMeta) ∗
      ((rawPl25.ρ "__malloc_context" + 32#64) ↦₆₄ 0#64) ∗
      ((rawPl25.ρ "__malloc_context" + 40#64) ↦₆₄ 0#64) ∗
      ((rawPl25.ρ "__malloc_context" + 48#64) ↦₆₄ st.ctx.metaAllocShift) ∗
      ((rawPl25.ρ "__malloc_context" + 56#64) ↦₆₄ st.ctx.metaAreaHead) ∗
      ((rawPl25.ρ "__malloc_context" + 64#64) ↦₆₄ st.ctx.metaAreaTail) ∗
      ((rawPl25.ρ "__malloc_context" + 72#64) ↦₆₄ st.ctx.availMetaAreas) ∗
      ((rawPl25.ρ "__malloc_context" + 80#64) ↦ₛ ctxMiddleBytes st.ctx) ∗
      ((rawPl25.ρ "__malloc_context" + 920#64) ↦₆₄ st.ctx.brk) := by
    simp only [CtxCells, hfree, hbump, hpages, ctxMiddleBytes]
  rw [hrest]
  refine SepWP.done_sepPost
    (raw_meta_after_init_slow sm (rawPl25.ρ "__malloc_context") 0#64
      hpcm hrunm hspA hctx hclM)
    (F := rawMetaFastSaved (s0.sp - 80#64) s0 ∗ memRegion (s0.sp - 16#64) 16 ∗
      (rawPl25.ρ "__malloc_context" ↦₆₄ sec) ∗
      ((rawPl25.ρ "__malloc_context" + 8#64) ↦₃₂ 1#32) ∗
      ((rawPl25.ρ "__malloc_context" + 12#64) ↦₃₂ st.ctx.mmapCounter) ∗
      ((rawPl25.ρ "__malloc_context" + 24#64) ↦₆₄ st.ctx.availMeta) ∗
      ((rawPl25.ρ "__malloc_context" + 48#64) ↦₆₄ st.ctx.metaAllocShift) ∗
      ((rawPl25.ρ "__malloc_context" + 56#64) ↦₆₄ st.ctx.metaAreaHead) ∗
      ((rawPl25.ρ "__malloc_context" + 64#64) ↦₆₄ st.ctx.metaAreaTail) ∗
      ((rawPl25.ρ "__malloc_context" + 72#64) ↦₆₄ st.ctx.availMetaAreas) ∗
      ((rawPl25.ρ "__malloc_context" + 80#64) ↦ₛ ctxMiddleBytes st.ctx) ∗
      ((rawPl25.ρ "__malloc_context" + 920#64) ↦₆₄ st.ctx.brk) ∗
      ((rawPl25.ρ "__libc" + 8#64) ↦₆₄ st.auxvPtr) ∗
      MallocngAuxvState γ st.auxvPtr st.auxvSnap)
    (by sep_entail) ?_ ?_
  · intro sf _ _
      ⟨hspF, h1F, h2F, h20F, h24F, hcsF, hprocF, hbrkF, hpermF, hphysF,
        hpotF, _, hclF⟩
    refine ⟨hspF.trans hspm, h1F, h2F, by rwa [h20F], h24F,
      raw_meta_cs25_trans hcs.2.2.2.2 hcsF, ?_, hbrkF.trans hbrk,
      hpermF.trans hperm, hphysF.trans hphys, hpotF.trans hpot,
      heapRwUpgrade_of_perm _ _ [] (fun a => congrFun (hpermF.trans hperm) a), hclF⟩
    rcases hproc with ⟨hf, ht, hp, hb, ho, hy, ha⟩
    simpa only [MallocngProcPreserved, hf, ht, hp, hb, ho, hy, ha] using hprocF
  · apply Entails.sepExists_right sec
    unfold rawLazySlowStorage
    rw [hrest]
    simp only [rawMetaSavedRegs, rawMetaFastSaved, hspm,
      hcs.1, hcs.2.1, hcs.2.2.1, hcs.2.2.2.1]
    have ha32 : s0.sp - 80#64 + 32#64 = s0.sp - 48#64 := by bv_arith
    have ha40 : s0.sp - 80#64 + 40#64 = s0.sp - 40#64 := by bv_arith
    have ha48 : s0.sp - 80#64 + 48#64 = s0.sp - 32#64 := by bv_arith
    have ha56 : s0.sp - 80#64 + 56#64 = s0.sp - 24#64 := by bv_arith
    simp only [ha32, ha40, ha48, ha56]
    sep_entail

end CaseStudies.AlloyRlp.Proofs.Raw
