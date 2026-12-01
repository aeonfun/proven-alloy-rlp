module

public import CaseStudies.AlloyRlp.Spec.AllocatorInterface
public import CaseStudies.AlloyRlp.Proofs.AllocatorModelWfEquivalence
import all CaseStudies.AlloyRlp.Spec.AllocatorModel.Common
import all CaseStudies.AlloyRlp.Spec.AllocatorModel.Defs
import all VerifiedLibraries.Mallocng.Proofs.Common
import all VerifiedLibraries.Mallocng.Proofs.Cells
import all VerifiedLibraries.Mallocng.Proofs.GhostToken
import all ProofLib.SepLogic
import all Arm64.Trusted.Spec.SepLogic

@[expose] public section
namespace CaseStudies.AlloyRlp.AllocatorModel
open Arm64 ProofLib VerifiedLibraries.Mallocng

theorem byteMap_upstream (st : VerifiedLibraries.Mallocng.Proofs.MallocngSt) :
    ByteMap (MallocngSt.fromUpstream st).masterDom
      (OwnedRwByte (MallocngSt.fromUpstream st)) (MallocngSt.fromUpstream st).byteVal =
    VerifiedLibraries.Mallocng.Proofs.ByteMap st.masterDom
      (VerifiedLibraries.Mallocng.Proofs.OwnedRwByte st) st.byteVal := by
  rw [ByteMap_upstream]
  unfold VerifiedLibraries.Mallocng.Proofs.ByteMap
  apply VerifiedLibraries.Mallocng.Proofs.SetSep_congr
  · intro a _; exact OwnedRwByte_upstream st a
  · intros; rfl

theorem protNoneByteMap_upstream (st : VerifiedLibraries.Mallocng.Proofs.MallocngSt) :
    ProtNoneByteMap (MallocngSt.fromUpstream st).masterDom
      (OwnedProtNoneByte (MallocngSt.fromUpstream st)) (MallocngSt.fromUpstream st).byteVal =
    VerifiedLibraries.Mallocng.Proofs.ProtNoneByteMap st.masterDom
      (VerifiedLibraries.Mallocng.Proofs.OwnedProtNoneByte st) st.byteVal := by
  rw [ProtNoneByteMap_upstream]
  unfold VerifiedLibraries.Mallocng.Proofs.ProtNoneByteMap
  apply VerifiedLibraries.Mallocng.Proofs.SetSep_congr
  · intro a _; exact OwnedProtNoneByte_upstream st a
  · intros; rfl

theorem mappedSet_upstream (st : VerifiedLibraries.Mallocng.Proofs.MallocngSt) :
    MappedSet (MallocngSt.fromUpstream st).masterDom (OwnedMappedByte (MallocngSt.fromUpstream st)) =
    VerifiedLibraries.Mallocng.Proofs.MappedSet st.masterDom
      (VerifiedLibraries.Mallocng.Proofs.OwnedMappedByte st) := by
  rw [MappedSet_upstream]
  unfold VerifiedLibraries.Mallocng.Proofs.MappedSet
  apply VerifiedLibraries.Mallocng.Proofs.SetSep_congr
  · intro a _; exact OwnedMappedByte_upstream st a
  · intros; rfl

theorem coreSt_upstream (inflight : Nat) (γ : GhostName) (A : MallocngAddrs)
    (brkStart brk : BitVec 64) (liveCost peakCost : Nat)
    (st : VerifiedLibraries.Mallocng.Proofs.MallocngSt) :
    MallocngCoreStInflightA inflight γ A brkStart brk liveCost peakCost (MallocngSt.fromUpstream st) =
      VerifiedLibraries.Mallocng.Proofs.MallocngCoreStInflightA
        inflight γ A brkStart brk liveCost peakCost st := by
  unfold MallocngCoreStInflightA VerifiedLibraries.Mallocng.Proofs.MallocngCoreStInflightA
  rw [byteMap_upstream, protNoneByteMap_upstream, mappedSet_upstream]
  simp only [MallocngWFInflight_upstream, MallocngSt.fromUpstream_ctx,
    MallocngSt.fromUpstream_liveMap, MallocngSt.fromUpstream_auxvPtr,
    MallocngSt.fromUpstream_auxvSnap, CtxFields.toBytes_upstream,
    MallocngLiveAuth_upstream, MallocngAuxvState_upstream]

theorem sepExists_reindex {α β : Type} (f : α → β) (g : β → α)
    (hgf : ∀ a, g (f a) = a) (P : α → SepProp) (Q : β → SepProp)
    (hPQ : ∀ b, P (g b) = Q b) :
    (∃∗ a, P a) = (∃∗ b, Q b) := by
  unfold SepProp.sepExists
  congr 1
  funext heap
  apply propext
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨f a, ?_⟩
    have heq := hPQ (f a)
    rw [hgf] at heq
    change (Q (f a)).holds heap
    rw [← heq]
    exact ha
  · rintro ⟨b, hb⟩
    refine ⟨g b, ?_⟩
    change (P (g b)).holds heap
    rw [hPQ]
    exact hb

theorem coreImpl_upstream : MallocngCoreImpl = VerifiedLibraries.Mallocng.Proofs.MallocngCoreImpl := by
  funext γ A brkStart brk b ivs
  unfold MallocngCoreImpl VerifiedLibraries.Mallocng.Proofs.MallocngCoreImpl
  rw [MallocngRoTablesA_upstream]
  congr 1
  apply sepExists_reindex MallocngSt.toUpstream MallocngSt.fromUpstream
    MallocngSt.fromUpstream_toUpstream
  intro st
  simp only [MallocngCountIvsWF_upstream, MallocngCoreStA,
    VerifiedLibraries.Mallocng.Proofs.MallocngCoreStA, coreSt_upstream]

theorem heapImpl_upstream : MallocngHeapImpl = VerifiedLibraries.Mallocng.Proofs.MallocngHeapImpl := by
  unfold MallocngHeapImpl VerifiedLibraries.Mallocng.Proofs.MallocngHeapImpl
  rw [coreImpl_upstream]

theorem mallocngIface_upstream : mallocngIface = VerifiedLibraries.Mallocng.Proofs.mallocngIface := by
  unfold mallocngIface VerifiedLibraries.Mallocng.Proofs.mallocngIface
  simp only [heapImpl_upstream, coreImpl_upstream, MallocngBlockToken_upstream]

end CaseStudies.AlloyRlp.AllocatorModel

namespace CaseStudies.AlloyRlp.Proofs

/-- Whole-interface equality, including its heap/core predicates and block ownership.
The nominal model records are related by the proved inverse field conversions. -/
theorem allocatorInterface_upstream :
    CaseStudies.AlloyRlp.mallocngIface = VerifiedLibraries.Mallocng.Proofs.mallocngIface :=
  AllocatorModel.mallocngIface_upstream

end CaseStudies.AlloyRlp.Proofs
