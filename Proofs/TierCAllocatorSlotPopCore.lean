module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorSlotPop
public import VerifiedLibraries.Mallocng.Proofs.PlacedAllocSlotStage1
import VerifiedLibraries.Mallocng.Proofs.PlacedAllocSlotStage2

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib ProofLib.SepLogic
open VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
set_option Elab.async false

/-- The concrete state after the actual available-slot metadata write. -/
def tierCSlotClaimedState (st : MallocngSt) (g : GroupDesc) : MallocngSt :=
  let idx := ctz32DeBruijn g.availMask
  let av := g.availMask - ((-g.availMask) &&& g.availMask)
  let g' := mkReplaceSlotGroup g idx av .claimed
  mkReplaceSlotSt st g idx av .claimed (writeBytesToMap st.byteVal g.metaPtr g'.metaBytes) st.liveMap

/-- Actual bit-pop and full RET rebuild the complete concrete heap, with one
claimed slot and unchanged current roots, costs, live map and metadata count.
The pure absorption lemma does not assume any machine-code loading theorem. -/
theorem tierCAllocatorVm_slot_pop_core [RlpTierCHeapPlaced]
    (inflight sc req : Nat) (γ : GhostName) (brkStart : BitVec 64)
    (liveCost peakCost : Nat) (st : MallocngSt) (g : GroupDesc)
    (s : State) (sp0 r29 ret r21 r22 r23 r24 r25 r26 : BitVec 64) (F : SepProp)
    (hwf : MallocngWFInflight inflight tierCEnframeStoreAddrs.base brkStart s.brk liveCost peakCost st)
    (hg : g ∈ st.groups) (hsc : sc < 48) (hGsc : g.sc = sc)
    (hReq : req ≤ nominalSlotCap sc) (hAvNe : g.availMask ≠ 0#32)
    (hHead : ∀ h1 : sc < st.ctx.active.length, st.ctx.active[sc]'h1 = g.metaPtr)
    (hpc : s.pc = tierCSlotPopPl26.base + 520#64) (hrun : s.status = .Running)
    (hsp : s.sp = sp0 - 96#64) (hal : s.spAligned = true)
    (h0 : s.readReg32 .x0 = g.availMask) (h2 : s.readReg64 .x2 = g.metaPtr) :
    let st1 := tierCSlotClaimedState st g
    let idx := ctz32DeBruijn g.availMask
    SepWP (tierCSlotPopPC26.rebase tierCSlotPopPl26.base (fun _ => none)) ret s
      (tierCSlotSaved8 sp0 r29 ret r21 r22 r23 r24 r25 r26 ∗
       MallocngRoTablesA tierCEnframeStoreAddrs ∗
       MallocngCoreStInflightA inflight γ tierCEnframeStoreAddrs brkStart s.brk liveCost peakCost st ∗ F)
      (fun sf Q => (sf.sp = sp0 ∧ sf.brk = s.brk ∧
        sf.mem.perm = s.mem.perm ∧ sf.physMemAvail = s.physMemAvail ∧
        MallocngProcPreserved s sf ∧
        sf.readReg64 .x0 = BitVec.ofNat 64 (ctz32DeBruijn g.availMask) ∧
        sf.readReg64 .x19 = s.readReg64 .x19 ∧ sf.readReg64 .x20 = s.readReg64 .x20 ∧
        sf.readReg64 .x21 = r21 ∧ sf.readReg64 .x22 = r22 ∧
        sf.readReg64 .x23 = r23 ∧ sf.readReg64 .x24 = r24 ∧
        sf.readReg64 .x25 = r25 ∧ sf.readReg64 .x26 = r26 ∧
        sf.readReg64 .x27 = s.readReg64 .x27 ∧ sf.readReg64 .x28 = s.readReg64 .x28 ∧
        sf.readReg64 .x29 = r29 ∧ sf.readReg64 .lr = ret ∧
        calleeSavedVRegs sf = calleeSavedVRegs s) ∧
        AllocSlotStPres sc st st1 ∧ idx < 32 ∧
        MallocngWFInflight (inflight + 1) tierCEnframeStoreAddrs.base brkStart sf.brk liveCost peakCost st1 ∧
        (∃ g1 ∈ st1.groups, ∃ hAct : sc < st1.ctx.active.length, ∃ hIdx : idx < g1.slots.length,
          g1.sc = sc ∧ req + 4 ≤ g1.stride ∧
          g1.metaPtr = st1.ctx.active[sc]'hAct ∧ g1.slots[idx]'hIdx = .claimed ∧ g1.isMmapped = false) ∧
        (Q ⊢ tierCSlotSaved8 sp0 r29 ret r21 r22 r23 r24 r25 r26 ∗
          MallocngRoTablesA tierCEnframeStoreAddrs ∗
          MallocngCoreStInflightA (inflight + 1) γ tierCEnframeStoreAddrs brkStart sf.brk liveCost peakCost st1 ∗ F)) := by
  dsimp only
  obtain ⟨hIdx, hIdx32, hNotMm, hMetaLen, hCnt, hDyn, hwf1, hg1, hBmFoc, hBmAbs, hProt, hMap⟩ :=
    claimFreeAvailInflight_absorb hwf hg hAvNe
  have hEff := claimFreeAvail_effCost_eq hwf hg hAvNe
  have hStride := req_add_four_le_stride_of_avail hwf hg hGsc hsc hReq hAvNe
  let idx := ctz32DeBruijn g.availMask
  let av := g.availMask - ((-g.availMask) &&& g.availMask)
  let g1 := mkReplaceSlotGroup g idx av .claimed
  let st1 := tierCSlotClaimedState st g
  let tail := (tierCEnframeStoreAddrs.ctx ↦ₛ st.ctx.toBytes) ∗
    ByteMap st.masterDom (fun a => OwnedRwByte st a ∧ ¬ InRegion g.metaPtr 40 a) st.byteVal ∗
    ProtNoneByteMap st.masterDom (OwnedProtNoneByte st) st.byteVal ∗
    MappedSet st.masterDom (OwnedMappedByte st) ∗ MallocngCoreFixedA γ tierCEnframeStoreAddrs st
  let other := (tierCEnframeStoreAddrs.sizeClasses ↦ᵣ mallocngSizeClassBytes) ∗
    (tierCEnframeStoreAddrs.debruijnAlloc ↦ᵣ mallocngDebruijn32Table) ∗
    (tierCEnframeStoreAddrs.medCntTab ↦ᵣ mallocngMedCntTabBytes) ∗
    (tierCEnframeStoreAddrs.smallCntTab ↦ᵣ mallocngSmallCntTabBytes)
  have hRo : MallocngRoTablesA tierCEnframeStoreAddrs =
      ((tierCEnframeStoreAddrs.debruijnFree ↦ᵣ mallocngDebruijn32Table) ∗ other) := by
    dsimp only [other, MallocngRoTablesA, MallocngRoTablesAt]; ac_rfl
  have hCore : MallocngCoreStInflightA inflight γ tierCEnframeStoreAddrs brkStart s.brk liveCost peakCost st =
      ((g.metaPtr ↦ₛ g.metaBytes) ∗ tail) := by
    rw [coreSt_eq_parts hwf, hBmFoc]; dsimp only [tail]; ac_rfl
  have hPre : (tierCSlotSaved8 sp0 r29 ret r21 r22 r23 r24 r25 r26 ∗
      MallocngRoTablesA tierCEnframeStoreAddrs ∗
      MallocngCoreStInflightA inflight γ tierCEnframeStoreAddrs brkStart s.brk liveCost peakCost st ∗ F) =
      ((tierCSlotSaved8 sp0 r29 ret r21 r22 r23 r24 r25 r26 ∗
        (g.metaPtr ↦ₛ g.metaBytes) ∗ (tierCEnframeStoreAddrs.debruijnFree ↦ᵣ mallocngDebruijn32Table)) ∗
        (tail ∗ other ∗ F)) := by
    rw [hCore, hRo]; ac_rfl
  rw [hPre]
  refine heapVecU8_seq_frame (tierCAllocatorVm_slot_pop s g.metaPtr sp0 r29 ret r21 r22 r23 r24 r25 r26
    g.metaBytes g.availMask (by simp [GroupDesc.metaBytes]) hAvNe hpc hrun hsp hal h0 h2) ?_
  intro sf Qf hpcf hrunf ⟨hsf, he⟩
  apply SepWP.done hpcf hrunf
  have hWfF : MallocngWFInflight (inflight + 1) tierCEnframeStoreAddrs.base brkStart sf.brk liveCost peakCost st1 :=
    hsf.2.1.symm ▸ hwf1
  have hCoreF : MallocngCoreStInflightA (inflight + 1) γ tierCEnframeStoreAddrs brkStart sf.brk liveCost peakCost st1 =
      ((g.metaPtr ↦ₛ g1.metaBytes) ∗ tail) := by
    rw [coreSt_eq_parts hWfF]
    change ((tierCEnframeStoreAddrs.ctx ↦ₛ st.ctx.toBytes) ∗
      ByteMap st1.masterDom (OwnedRwByte st1) st1.byteVal ∗
      ProtNoneByteMap st1.masterDom (OwnedProtNoneByte st1) st1.byteVal ∗
      MappedSet st1.masterDom (OwnedMappedByte st1) ∗ MallocngCoreFixedA γ tierCEnframeStoreAddrs st) = _
    change ((g.metaPtr ↦ₛ g1.metaBytes) ∗
      ByteMap st.masterDom (fun a => OwnedRwByte st a ∧ ¬ InRegion g.metaPtr 40 a) st.byteVal) =
      ByteMap st1.masterDom (OwnedRwByte st1) st1.byteVal at hBmAbs
    change ProtNoneByteMap st.masterDom (OwnedProtNoneByte st) st.byteVal =
      ProtNoneByteMap st1.masterDom (OwnedProtNoneByte st1) st1.byteVal at hProt
    change MappedSet st.masterDom (OwnedMappedByte st) =
      MappedSet st1.masterDom (OwnedMappedByte st1) at hMap
    rw [← hBmAbs, ← hProt, ← hMap]; dsimp only [tail]; ac_rfl
  have hAct : sc < st1.ctx.active.length := by
    change sc < st.ctx.active.length; rw [hwf.ctx_lens.1]; exact hsc
  have hIdx' : idx < g1.slots.length := by simpa [g1, mkReplaceSlotGroup] using hIdx
  refine ⟨hsf, ⟨rfl, rfl, hEff, hCnt, rfl, hDyn, rfl, fun _ _ _ _ => rfl,
    groupsGrpMono_map_ite hg g.metaPtr rfl (Nat.le_refl _)⟩, hIdx32, hWfF,
    ⟨g1, hg1, hAct, hIdx', hGsc, hStride, (hHead hAct).symm,
      by simp [g1, mkReplaceSlotGroup, idx], hNotMm⟩, ?_⟩
  refine Entails.trans (sepConj_mono_left he) (Entails.of_eq ?_)
  rw [hCoreF, hRo]
  have hWrite := (metaBytes_ops g idx av .claimed).2.2.2.2.2.2
  rw [show ByteSlice.write32 g.metaBytes 24 av = g1.metaBytes from hWrite]
  ac_rfl

end CaseStudies.AlloyRlp.Proofs
