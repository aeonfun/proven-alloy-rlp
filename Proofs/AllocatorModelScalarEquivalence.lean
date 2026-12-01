module

public import CaseStudies.AlloyRlp.Proofs.AllocatorModelEquivalence
public import CaseStudies.AlloyRlp.Proofs.AllocatorPrimitives
import all ProofLib.SepLogic
import all ProofLib.SepLogic.Bytes
import all ProofLib.SepLogic.Defs
import all VerifiedLibraries.Mallocng.Proofs.SizeClasses
import all CaseStudies.AlloyRlp.Spec.AllocatorModel.SizeClasses
import all VerifiedLibraries.Mallocng.Proofs.GhostToken
import all CaseStudies.AlloyRlp.Spec.AllocatorModel.GhostToken
import all VerifiedLibraries.Mallocng.Proofs.Cells
import all CaseStudies.AlloyRlp.Spec.AllocatorModel.Cells
import all VerifiedLibraries.Mallocng.Proofs.Defs
import all CaseStudies.AlloyRlp.Spec.AllocatorModel.Defs
import all VerifiedLibraries.Mallocng.Proofs.Cost.GroupTable
import all CaseStudies.AlloyRlp.Spec.AllocatorModel.CostGroupTable
import all VerifiedLibraries.Mallocng.Proofs.Common
import all CaseStudies.AlloyRlp.Spec.AllocatorModel.Common

@[expose] public section
namespace CaseStudies.AlloyRlp.AllocatorModel

@[simp] theorem sizeClassUnits_upstream : sizeClassUnits = VerifiedLibraries.Mallocng.Proofs.sizeClassUnits := rfl

@[simp] theorem medCntTabBytes_upstream : medCntTabBytes = VerifiedLibraries.Mallocng.Proofs.medCntTabBytes := rfl

@[simp] theorem smallCntTabBytes_upstream : smallCntTabBytes = VerifiedLibraries.Mallocng.Proofs.smallCntTabBytes := rfl

@[simp] theorem sizeClass_upstream : sizeClass = VerifiedLibraries.Mallocng.Proofs.sizeClass := rfl

@[simp] theorem slotStride_upstream : slotStride = VerifiedLibraries.Mallocng.Proofs.slotStride := rfl

@[simp] theorem nominalSlotCap_upstream : nominalSlotCap = VerifiedLibraries.Mallocng.Proofs.nominalSlotCap := rfl

@[simp] theorem natPair_upstream : natPair = VerifiedLibraries.Mallocng.Proofs.natPair := rfl

@[simp] theorem natUnpair_upstream : natUnpair = VerifiedLibraries.Mallocng.Proofs.natUnpair := by
  funext n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [natUnpair, VerifiedLibraries.Mallocng.Proofs.natUnpair]
    split
    · rfl
    · split
      · rw [ih (n / 2) (by omega)]
      · rfl

@[simp] theorem liveGhost_upstream : liveGhost = VerifiedLibraries.Mallocng.Proofs.liveGhost := by
  unfold liveGhost VerifiedLibraries.Mallocng.Proofs.liveGhost
  simp only [natUnpair_upstream]

@[simp] theorem auxvGhost_upstream : auxvGhost = VerifiedLibraries.Mallocng.Proofs.auxvGhost := by
  unfold auxvGhost VerifiedLibraries.Mallocng.Proofs.auxvGhost
  simp only [natUnpair_upstream]

@[simp] theorem MallocngBlockWf_upstream : MallocngBlockWf = VerifiedLibraries.Mallocng.Proofs.MallocngBlockWf := rfl

@[simp] theorem MallocngBlockTokenK_upstream : MallocngBlockTokenK = VerifiedLibraries.Mallocng.Proofs.MallocngBlockTokenK := by
  unfold MallocngBlockTokenK VerifiedLibraries.Mallocng.Proofs.MallocngBlockTokenK
  simp only [liveGhost_upstream, natPair_upstream, CaseStudies.AlloyRlp.Proofs.allocator_ghostMapElem_eq]

@[simp] theorem MallocngBlockToken_upstream : MallocngBlockToken = VerifiedLibraries.Mallocng.Proofs.MallocngBlockToken := by
  unfold MallocngBlockToken VerifiedLibraries.Mallocng.Proofs.MallocngBlockToken
  simp only [MallocngBlockTokenK_upstream]

@[simp] theorem MallocngAuxvSnap_upstream : MallocngAuxvSnap = VerifiedLibraries.Mallocng.Proofs.MallocngAuxvSnap := rfl

@[simp] theorem encodePairList_upstream : encodePairList = VerifiedLibraries.Mallocng.Proofs.encodePairList := by
  funext xs
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [encodePairList, VerifiedLibraries.Mallocng.Proofs.encodePairList, ih, natPair_upstream]

@[simp] theorem encodeAuxvSnap_upstream : encodeAuxvSnap = VerifiedLibraries.Mallocng.Proofs.encodeAuxvSnap := by
  unfold encodeAuxvSnap VerifiedLibraries.Mallocng.Proofs.encodeAuxvSnap
  simp only [encodePairList_upstream, natPair_upstream]

@[simp] theorem BigSep_upstream : @BigSep = @VerifiedLibraries.Mallocng.Proofs.BigSep := by
  funext α f xs
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [BigSep, VerifiedLibraries.Mallocng.Proofs.BigSep, ih]

@[simp] theorem SetSep_upstream : @SetSep = @VerifiedLibraries.Mallocng.Proofs.SetSep := by
  unfold SetSep VerifiedLibraries.Mallocng.Proofs.SetSep
  rw [BigSep_upstream]

@[simp] theorem rangeAddrs_upstream : rangeAddrs = VerifiedLibraries.Mallocng.Proofs.rangeAddrs := rfl

@[simp] theorem readBytesFromMap_upstream : readBytesFromMap = VerifiedLibraries.Mallocng.Proofs.readBytesFromMap := rfl

@[simp] theorem ByteMap_upstream : ByteMap = VerifiedLibraries.Mallocng.Proofs.ByteMap := by
  unfold ByteMap VerifiedLibraries.Mallocng.Proofs.ByteMap
  simp only [SetSep_upstream]

@[simp] theorem ProtNoneByteMap_upstream : ProtNoneByteMap = VerifiedLibraries.Mallocng.Proofs.ProtNoneByteMap := by
  unfold ProtNoneByteMap VerifiedLibraries.Mallocng.Proofs.ProtNoneByteMap
  simp only [SetSep_upstream]

@[simp] theorem MappedSet_upstream : MappedSet = VerifiedLibraries.Mallocng.Proofs.MappedSet := by
  unfold MappedSet VerifiedLibraries.Mallocng.Proofs.MappedSet
  simp only [SetSep_upstream, CaseStudies.AlloyRlp.Proofs.allocator_memMapped_eq]

@[simp] theorem CircularDllWf_upstream : CircularDllWf = VerifiedLibraries.Mallocng.Proofs.CircularDllWf := rfl

@[simp] theorem Cost.smallCnt_upstream : Cost.smallCnt = VerifiedLibraries.Mallocng.Proofs.Cost.smallCnt := rfl

@[simp] theorem Cost.medCnt_upstream : Cost.medCnt = VerifiedLibraries.Mallocng.Proofs.Cost.medCnt := rfl

@[simp] theorem Cost.halveUsage_upstream : Cost.halveUsage = VerifiedLibraries.Mallocng.Proofs.Cost.halveUsage := by
  funext f u c
  induction f generalizing u c with
  | zero => rfl
  | succ f ih => simp only [Cost.halveUsage, VerifiedLibraries.Mallocng.Proofs.Cost.halveUsage, ih]

@[simp] theorem Cost.halveSize_upstream : Cost.halveSize = VerifiedLibraries.Mallocng.Proofs.Cost.halveSize := by
  funext f size c
  induction f generalizing size c with
  | zero => rfl
  | succ f ih => simp only [Cost.halveSize, VerifiedLibraries.Mallocng.Proofs.Cost.halveSize, ih]

@[simp] theorem Cost.cntRaw_upstream : Cost.cntRaw = VerifiedLibraries.Mallocng.Proofs.Cost.cntRaw := rfl

@[simp] theorem Cost.cntBump_upstream : Cost.cntBump = VerifiedLibraries.Mallocng.Proofs.Cost.cntBump := rfl

@[simp] theorem Cost.cntSel_upstream : Cost.cntSel = VerifiedLibraries.Mallocng.Proofs.Cost.cntSel := rfl

@[simp] theorem Cost.reduceCnt_upstream : Cost.reduceCnt = VerifiedLibraries.Mallocng.Proofs.Cost.reduceCnt := rfl

@[simp] theorem Cost.rootBytesAt_upstream : Cost.rootBytesAt = VerifiedLibraries.Mallocng.Proofs.Cost.rootBytesAt := rfl

@[simp] theorem Cost.grpMax_upstream : Cost.grpMax = VerifiedLibraries.Mallocng.Proofs.Cost.grpMax := by
  funext sc U
  induction U with
  | zero => rfl
  | succ U ih => simp only [Cost.grpMax, VerifiedLibraries.Mallocng.Proofs.Cost.grpMax, ih, Cost.rootBytesAt_upstream]

@[simp] theorem PairwiseDisjointRegions_upstream : PairwiseDisjointRegions = VerifiedLibraries.Mallocng.Proofs.PairwiseDisjointRegions := by
  funext xs
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [PairwiseDisjointRegions, VerifiedLibraries.Mallocng.Proofs.PairwiseDisjointRegions, ih]

@[simp] theorem MallocngAuxvConcreteWf_upstream : MallocngAuxvConcreteWf = VerifiedLibraries.Mallocng.Proofs.MallocngAuxvConcreteWf := rfl

@[simp] theorem MallocngAuxvAuthMap_upstream : MallocngAuxvAuthMap = VerifiedLibraries.Mallocng.Proofs.MallocngAuxvAuthMap := by
  funext p snap
  cases snap <;> simp only [MallocngAuxvAuthMap, VerifiedLibraries.Mallocng.Proofs.MallocngAuxvAuthMap, encodeAuxvSnap_upstream]

@[simp] theorem MallocngAuxvState_upstream : MallocngAuxvState = VerifiedLibraries.Mallocng.Proofs.MallocngAuxvState := by
  funext γ p snap
  rcases snap with _ | ⟨pre, rand, suf, nv, sec⟩ <;>
    simp only [MallocngAuxvState, VerifiedLibraries.Mallocng.Proofs.MallocngAuxvState,
      auxvGhost_upstream, MallocngAuxvAuthMap_upstream, MallocngAuxvConcreteWf_upstream, CaseStudies.AlloyRlp.Proofs.allocator_ghostMapAuth_eq]

@[simp] theorem MallocngRoTablesA_upstream : MallocngRoTablesA = VerifiedLibraries.Mallocng.Proofs.MallocngRoTablesA := rfl

end CaseStudies.AlloyRlp.AllocatorModel
