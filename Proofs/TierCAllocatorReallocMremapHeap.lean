module
public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorReallocMremapDispatch

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.TierCReallocMremap
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs
open CaseStudies.AlloyRlp.Proofs.TierCRealloc
set_option maxHeartbeats 2000000
set_option Elab.async false

/- Package-local spatial extraction and failed-MAYMOVE restoration derived
from stock PlacedReallocStage3Entry. The restored user bytes remain complete
so actual memcpy and free use the original initialized and arbitrary suffix. -/
private theorem entails_pure_of_pair {A B C Q : SepProp} {φ : Prop}
    (hAB : A ∗ B ⊢ ⌜φ⌝ ∗ A ∗ B) (h : φ → (A ∗ B ∗ C ⊢ Q)) : A ∗ B ∗ C ⊢ Q := by
  refine Entails.trans (Entails.of_eq (sepConj_assoc A B C).symm) ?_
  refine Entails.trans (sepConj_mono_left hAB) ?_
  refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ C)) ?_
  refine Entails.pure_left fun hφ => ?_
  exact Entails.trans (Entails.of_eq (sepConj_assoc A B C)) (h hφ)

theorem extract_owned_mremap [RlpTierCHeapPlaced]
    (γ : GhostName) (tp brkStart : BitVec 64) (bgt : MallocngBudget) (ivs0 : List (BitVec 64 × Nat))
    (s0 : State) {st : MallocngSt}
    (hwf : MallocngWF tierCEnframeStoreAddrs.base brkStart s0.brk bgt.liveCost bgt.peakCost st)
    {g : GroupDesc} (hg : g ∈ st.groups) (hIdx0 : 0 < g.slots.length)
    {p : BitVec 64} {oldSz oldEff al : Nat} (origBs tailBs : List (BitVec 8))
    (hUserLen : (origBs ++ tailBs).length = oldSz)
    (hSlot0 : g.slots[0]'hIdx0 = .liveUser p oldSz oldEff)
    (hSc63 : g.sc = 63)
    (sp1 : BitVec 64) (Frame : SepProp) :
    (TierCRealloc.ReallocSavedLo s0 sp1 ∗ TierCRealloc.ReallocSavedHi s0 sp1 ∗ stackFrameAt sp1 720 ∗
     MallocngRoTablesAt tierCEnframeStoreAddrs ∗ (tierCEnframeStoreAddrs.ctx ↦ₛ st.ctx.toBytes) ∗
     ByteMap st.masterDom (OwnedRwByte st) st.byteVal ∗
     MallocngReadRest γ tierCEnframeStoreAddrs tp brkStart s0.brk bgt ivs0 st ∗
     MallocngTightBlock γ p oldSz al ∗ (p ↦ₛ (origBs ++ tailBs)) ∗ Frame) ⊢
      ⌜st.liveMap.ov p ≤ al - 16⌝ ∗
      ∃∗ errnoVal : BitVec 32,
        (g.mem ↦ₛ mkSc63OldMapBs st.byteVal g p oldSz (origBs ++ tailBs)) ∗
        ((g.metaPtr ↦ₛ g.metaBytes) ∗
         memMapped g.mem (g.maplen * 4096) ∗ ((tp - 0xa4#64) ↦₃₂ errnoVal) ∗
         ReallocMremapFrame tierCEnframeStoreAddrs tp st g ∗
         TierCRealloc.ReallocSavedLo s0 sp1 ∗ TierCRealloc.ReallocSavedHi s0 sp1 ∗ stackFrameAt sp1 720 ∗
         MallocngRoTablesAt tierCEnframeStoreAddrs ∗ (tierCEnframeStoreAddrs.ctx ↦ₛ st.ctx.toBytes) ∗
         MallocngLiveAuth γ st.liveMap ∗ (tierCEnframeStoreAddrs.lock ↦₃₂ 0#32) ∗
         (tierCEnframeStoreAddrs.replaced ↦₃₂ 0#32) ∗ (tierCEnframeStoreAddrs.aaReplaced ↦₃₂ 0#32) ∗
         ((tierCEnframeStoreAddrs.libc + 8#64) ↦₆₄ st.auxvPtr) ∗ MallocngAuxvState γ st.auxvPtr st.auxvSnap ∗
         ProtNoneByteMap st.masterDom (OwnedProtNoneByte st) st.byteVal ∗
         MallocngTightBlock γ p oldSz al ∗ Frame) := by
  unfold MallocngReadRest
  have hExt := reallocMremap_extract tierCEnframeStoreAddrs tp hwf hg hIdx0 (origBs ++ tailBs)
    hUserLen hSlot0 hSc63
  refine Entails.trans (Q :=
      ⌜MallocngCountIvsWF bgt ivs0 st ∧
        MallocngWF tierCEnframeStoreAddrs.base brkStart s0.brk bgt.liveCost bgt.peakCost st⌝ ∗
      ((ByteMap st.masterDom (OwnedRwByte st) st.byteVal ∗
        MappedSet st.masterDom (OwnedMappedByte st) ∗
        MallocngRuntime tierCEnframeStoreAddrs tp ∗ (p ↦ₛ (origBs ++ tailBs))) ∗
       (TierCRealloc.ReallocSavedLo s0 sp1 ∗ TierCRealloc.ReallocSavedHi s0 sp1 ∗ stackFrameAt sp1 720 ∗
        MallocngRoTablesAt tierCEnframeStoreAddrs ∗ (tierCEnframeStoreAddrs.ctx ↦ₛ st.ctx.toBytes) ∗
        MallocngLiveAuth γ st.liveMap ∗ (tierCEnframeStoreAddrs.lock ↦₃₂ 0#32) ∗
        (tierCEnframeStoreAddrs.replaced ↦₃₂ 0#32) ∗ (tierCEnframeStoreAddrs.aaReplaced ↦₃₂ 0#32) ∗
        ((tierCEnframeStoreAddrs.libc + 8#64) ↦₆₄ st.auxvPtr) ∗ MallocngAuxvState γ st.auxvPtr st.auxvSnap ∗
        ProtNoneByteMap st.masterDom (OwnedProtNoneByte st) st.byteVal ∗
        MallocngTightBlock γ p oldSz al ∗ Frame)))
    (Entails.of_eq (by
      generalize (MallocngRoTablesAt tierCEnframeStoreAddrs) = PRo
      generalize (MallocngRuntime tierCEnframeStoreAddrs tp) = PRt
      generalize (MallocngAuxvState γ st.auxvPtr st.auxvSnap) = PAu
      ac_rfl)) ?_
  refine Entails.pure_left fun _ => ?_
  refine Entails.trans (Q := MallocngLiveAuth γ st.liveMap ∗ MallocngTightBlock γ p oldSz al ∗
      (ByteMap st.masterDom (OwnedRwByte st) st.byteVal ∗
        MappedSet st.masterDom (OwnedMappedByte st) ∗
        MallocngRuntime tierCEnframeStoreAddrs tp ∗ (p ↦ₛ (origBs ++ tailBs))) ∗
      (TierCRealloc.ReallocSavedLo s0 sp1 ∗ TierCRealloc.ReallocSavedHi s0 sp1 ∗ stackFrameAt sp1 720 ∗
        MallocngRoTablesAt tierCEnframeStoreAddrs ∗ (tierCEnframeStoreAddrs.ctx ↦ₛ st.ctx.toBytes) ∗
        (tierCEnframeStoreAddrs.lock ↦₃₂ 0#32) ∗
        (tierCEnframeStoreAddrs.replaced ↦₃₂ 0#32) ∗ (tierCEnframeStoreAddrs.aaReplaced ↦₃₂ 0#32) ∗
        ((tierCEnframeStoreAddrs.libc + 8#64) ↦₆₄ st.auxvPtr) ∗ MallocngAuxvState γ st.auxvPtr st.auxvSnap ∗
        ProtNoneByteMap st.masterDom (OwnedProtNoneByte st) st.byteVal ∗ Frame))
    (Entails.of_eq (by
      generalize (MallocngRoTablesAt tierCEnframeStoreAddrs) = PRo
      generalize (MallocngRuntime tierCEnframeStoreAddrs tp) = PRt
      generalize (MallocngAuxvState γ st.auxvPtr st.auxvSnap) = PAu
      ac_rfl)) ?_
  refine entails_pure_of_pair (mallocngTightBlock_lookup γ st.liveMap p oldSz al)
    fun ⟨_, _, hOv⟩ => Entails.pure_right hOv ?_
  refine Entails.trans (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left hExt))) ?_
  simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  refine Entails.sepExists_mono fun errnoVal => Entails.of_eq ?_
  generalize (MallocngRoTablesAt tierCEnframeStoreAddrs) = PRo
  generalize (ReallocMremapFrame tierCEnframeStoreAddrs tp st g) = PFr
  generalize (MallocngAuxvState γ st.auxvPtr st.auxvSnap) = PAu
  ac_rfl

theorem restore_failed_mremap_env [RlpTierCHeapPlaced]
    (γ : GhostName) (tp brkStart : BitVec 64) (bgt : MallocngBudget) (ivs0 : List (BitVec 64 × Nat))
    (s0 s : State) {st : MallocngSt}
    (hCount : MallocngCountIvsWF bgt ivs0 st)
    (hwf : MallocngWF tierCEnframeStoreAddrs.base brkStart s0.brk bgt.liveCost bgt.peakCost st)
    {g : GroupDesc} (hg : g ∈ st.groups) (hIdx0 : 0 < g.slots.length)
    {p : BitVec 64} {oldSz oldEff al : Nat} (origBs tailBs : List (BitVec 8))
    (hUserLen : (origBs ++ tailBs).length = oldSz)
    (hSlot0 : g.slots[0]'hIdx0 = .liveUser p oldSz oldEff)
    (hSc63 : g.sc = 63)
    (hbrk : s.brk = s0.brk) (htp : s.tpidrEl0 = tp) (hbrks : s.brkStart = brkStart)
    (sp1 : BitVec 64) (Frame : SepProp) :
    (TierCRealloc.ReallocSavedLo s0 sp1 ∗ TierCRealloc.ReallocSavedHi s0 sp1 ∗ stackFrameAt sp1 720 ∗
     ((tp - 0xa4#64) ↦₃₂ 12#32) ∗
     (g.mem ↦ₛ mkSc63OldMapBs st.byteVal g p oldSz (origBs ++ tailBs)) ∗
     memMapped g.mem (g.maplen * 4096) ∗
     (g.metaPtr ↦ₛ g.metaBytes) ∗
     MallocngRoTablesAt tierCEnframeStoreAddrs ∗ (tierCEnframeStoreAddrs.ctx ↦ₛ st.ctx.toBytes) ∗
     ReallocMremapFrame tierCEnframeStoreAddrs tp st g ∗
     MallocngLiveAuth γ st.liveMap ∗ (tierCEnframeStoreAddrs.lock ↦₃₂ 0#32) ∗
     (tierCEnframeStoreAddrs.replaced ↦₃₂ 0#32) ∗ (tierCEnframeStoreAddrs.aaReplaced ↦₃₂ 0#32) ∗
     ((tierCEnframeStoreAddrs.libc + 8#64) ↦₆₄ st.auxvPtr) ∗ MallocngAuxvState γ st.auxvPtr st.auxvSnap ∗
     ProtNoneByteMap st.masterDom (OwnedProtNoneByte st) st.byteVal ∗
     MallocngTightBlock γ p oldSz al ∗ Frame) ⊢
      (TierCRealloc.ReallocSavedLo s0 sp1 ∗ TierCRealloc.ReallocSavedHi s0 sp1 ∗ stackFrameAt sp1 720 ∗
       MallocngEnv mallocngIface γ tierCEnframeStoreAddrs tp brkStart bgt ivs0 s ∗
       MallocngTightBlock γ p oldSz al ∗
       (p ↦ₛ (origBs ++ tailBs)) ∗
       Frame) := by
  have hUn := reallocMremap_unextract γ tierCEnframeStoreAddrs tp brkStart s0.brk bgt ivs0
    hCount hwf hg hIdx0 (origBs ++ tailBs) hUserLen hSlot0 hSc63 12#32
  have hEnv : mallocngIface.MallocngHeap γ tierCEnframeStoreAddrs tp brkStart s0.brk bgt ivs0 ⊢
      MallocngEnv mallocngIface γ tierCEnframeStoreAddrs tp brkStart bgt ivs0 s := by
    unfold MallocngEnv
    rw [hbrk]; exact Entails.pure_right ⟨htp, hbrks⟩ (Entails.refl _)
  refine sepConj_mono_right (sepConj_mono_right (sepConj_mono_right ?_))
  refine Entails.trans (Q :=
      (MallocngRoTablesAt tierCEnframeStoreAddrs ∗ (tierCEnframeStoreAddrs.ctx ↦ₛ st.ctx.toBytes) ∗
       (g.metaPtr ↦ₛ g.metaBytes) ∗
       (g.mem ↦ₛ mkSc63OldMapBs st.byteVal g p oldSz (origBs ++ tailBs)) ∗
       memMapped g.mem (g.maplen * 4096) ∗
       ((tp - 0xa4#64) ↦₃₂ 12#32) ∗
       ReallocMremapFrame tierCEnframeStoreAddrs tp st g ∗
       MallocngLiveAuth γ st.liveMap ∗ (tierCEnframeStoreAddrs.lock ↦₃₂ 0#32) ∗
       (tierCEnframeStoreAddrs.replaced ↦₃₂ 0#32) ∗ (tierCEnframeStoreAddrs.aaReplaced ↦₃₂ 0#32) ∗
       ((tierCEnframeStoreAddrs.libc + 8#64) ↦₆₄ st.auxvPtr) ∗ MallocngAuxvState γ st.auxvPtr st.auxvSnap ∗
       ProtNoneByteMap st.masterDom (OwnedProtNoneByte st) st.byteVal) ∗
      MallocngTightBlock γ p oldSz al ∗ Frame)
    (Entails.of_eq (by
      show _ = _ ∗ MallocngTightBlock γ p oldSz al ∗ Frame
      generalize (MallocngRoTablesAt tierCEnframeStoreAddrs) = PRo
      generalize (ReallocMremapFrame tierCEnframeStoreAddrs tp st g) = PFr
      generalize (MallocngAuxvState γ st.auxvPtr st.auxvSnap) = PAu
      ac_rfl)) ?_
  refine Entails.trans (sepConj_mono_left hUn) ?_
  refine Entails.trans (sepConj_mono_left (sepConj_mono_left hEnv)) ?_
  exact Entails.of_eq (by
    generalize (MallocngEnv mallocngIface γ tierCEnframeStoreAddrs tp brkStart bgt ivs0 s) = PEnv
    ac_rfl)


end CaseStudies.AlloyRlp.Proofs.TierCReallocMremap
