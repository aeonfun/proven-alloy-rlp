module

public import CaseStudies.AlloyRlp.Proofs.AllocatorModelScalarEquivalence
import all VerifiedLibraries.Mallocng.Proofs.Common
import all VerifiedLibraries.Mallocng.Proofs.Defs
import all VerifiedLibraries.Mallocng.Proofs.GhostToken
import all VerifiedLibraries.Mallocng.Proofs.Cells
import all VerifiedLibraries.Mallocng.Proofs.SizeClasses
import all VerifiedLibraries.Mallocng.Proofs.Cost.GroupTable
import all CaseStudies.AlloyRlp.Spec.AllocatorModel.Common
import all CaseStudies.AlloyRlp.Spec.AllocatorModel.Defs
import all CaseStudies.AlloyRlp.Spec.AllocatorModel.GhostToken
import all CaseStudies.AlloyRlp.Spec.AllocatorModel.Cells
import all CaseStudies.AlloyRlp.Spec.AllocatorModel.SizeClasses
import all CaseStudies.AlloyRlp.Spec.AllocatorModel.CostGroupTable

@[expose] public section
namespace CaseStudies.AlloyRlp.AllocatorModel
open Arm64 ProofLib VerifiedLibraries.Mallocng
attribute [local simp] CaseStudies.AlloyRlp.Proofs.allocator_unpack64_eq CaseStudies.AlloyRlp.Proofs.allocator_unpack32_eq CaseStudies.AlloyRlp.Proofs.allocator_ghostMapAuth_eq


@[simp] theorem CtxFields.toBytes_upstream (x : VerifiedLibraries.Mallocng.Proofs.CtxFields)  :
    CtxFields.toBytes (CtxFields.fromUpstream x) = VerifiedLibraries.Mallocng.Proofs.CtxFields.toBytes x := by
  simp! [CtxFields.toBytes, VerifiedLibraries.Mallocng.Proofs.CtxFields.toBytes]

@[simp] theorem MallocngLiveMap.enc_upstream (x : VerifiedLibraries.Mallocng.Proofs.MallocngLiveMap)  :
    MallocngLiveMap.enc (MallocngLiveMap.fromUpstream x) = VerifiedLibraries.Mallocng.Proofs.MallocngLiveMap.enc x := by
  rfl

@[simp] theorem MallocngLiveAuth_upstream (x : VerifiedLibraries.Mallocng.Proofs.MallocngLiveMap) (γ : GhostName) :
    MallocngLiveAuth γ (MallocngLiveMap.fromUpstream x) = VerifiedLibraries.Mallocng.Proofs.MallocngLiveAuth γ x := by
  simp! [MallocngLiveAuth, VerifiedLibraries.Mallocng.Proofs.MallocngLiveAuth]

@[simp] theorem MetaAreaDesc.slotAddr_upstream (x : VerifiedLibraries.Mallocng.Proofs.MetaAreaDesc) (k : Nat) :
    MetaAreaDesc.slotAddr (MetaAreaDesc.fromUpstream x) k = VerifiedLibraries.Mallocng.Proofs.MetaAreaDesc.slotAddr x k := by
  simp! [MetaAreaDesc.slotAddr, VerifiedLibraries.Mallocng.Proofs.MetaAreaDesc.slotAddr]

@[simp] theorem FreeMetaDesc.toBytes_upstream (x : VerifiedLibraries.Mallocng.Proofs.FreeMetaDesc)  :
    FreeMetaDesc.toBytes (FreeMetaDesc.fromUpstream x) = VerifiedLibraries.Mallocng.Proofs.FreeMetaDesc.toBytes x := by
  simp! [FreeMetaDesc.toBytes, VerifiedLibraries.Mallocng.Proofs.FreeMetaDesc.toBytes]

@[simp] theorem GroupDesc.cnt_upstream (x : VerifiedLibraries.Mallocng.Proofs.GroupDesc)  :
    GroupDesc.cnt (GroupDesc.fromUpstream x) = VerifiedLibraries.Mallocng.Proofs.GroupDesc.cnt x := by
  simp! [GroupDesc.cnt, VerifiedLibraries.Mallocng.Proofs.GroupDesc.cnt]

@[simp] theorem GroupDesc.stride_upstream (x : VerifiedLibraries.Mallocng.Proofs.GroupDesc)  :
    GroupDesc.stride (GroupDesc.fromUpstream x) = VerifiedLibraries.Mallocng.Proofs.GroupDesc.stride x := by
  rfl

@[simp] theorem GroupDesc.storage_upstream (x : VerifiedLibraries.Mallocng.Proofs.GroupDesc)  :
    GroupDesc.storage (GroupDesc.fromUpstream x) = VerifiedLibraries.Mallocng.Proofs.GroupDesc.storage x := by
  simp! [GroupDesc.storage, VerifiedLibraries.Mallocng.Proofs.GroupDesc.storage]

@[simp] theorem GroupDesc.slotStart_upstream (x : VerifiedLibraries.Mallocng.Proofs.GroupDesc) (idx : Nat) :
    GroupDesc.slotStart (GroupDesc.fromUpstream x) idx = VerifiedLibraries.Mallocng.Proofs.GroupDesc.slotStart x idx := by
  simp! [GroupDesc.slotStart, VerifiedLibraries.Mallocng.Proofs.GroupDesc.slotStart]

@[simp] theorem GroupDesc.slotEnd_upstream (x : VerifiedLibraries.Mallocng.Proofs.GroupDesc) (idx : Nat) :
    GroupDesc.slotEnd (GroupDesc.fromUpstream x) idx = VerifiedLibraries.Mallocng.Proofs.GroupDesc.slotEnd x idx := by
  simp! [GroupDesc.slotEnd, VerifiedLibraries.Mallocng.Proofs.GroupDesc.slotEnd]

@[simp] theorem GroupDesc.totalBytes_upstream (x : VerifiedLibraries.Mallocng.Proofs.GroupDesc)  :
    GroupDesc.totalBytes (GroupDesc.fromUpstream x) = VerifiedLibraries.Mallocng.Proofs.GroupDesc.totalBytes x := by
  simp! [GroupDesc.totalBytes, VerifiedLibraries.Mallocng.Proofs.GroupDesc.totalBytes]
  all_goals rfl

@[simp] theorem GroupDesc.activeIdx_upstream (x : VerifiedLibraries.Mallocng.Proofs.GroupDesc)  :
    GroupDesc.activeIdx (GroupDesc.fromUpstream x) = VerifiedLibraries.Mallocng.Proofs.GroupDesc.activeIdx x := by
  simp! [GroupDesc.activeIdx, VerifiedLibraries.Mallocng.Proofs.GroupDesc.activeIdx]

@[simp] theorem GroupDesc.packedWord_upstream (x : VerifiedLibraries.Mallocng.Proofs.GroupDesc)  :
    GroupDesc.packedWord (GroupDesc.fromUpstream x) = VerifiedLibraries.Mallocng.Proofs.GroupDesc.packedWord x := by
  simp! [GroupDesc.packedWord, VerifiedLibraries.Mallocng.Proofs.GroupDesc.packedWord]

@[simp] theorem GroupDesc.metaBytes_upstream (x : VerifiedLibraries.Mallocng.Proofs.GroupDesc)  :
    GroupDesc.metaBytes (GroupDesc.fromUpstream x) = VerifiedLibraries.Mallocng.Proofs.GroupDesc.metaBytes x := by
  simp! [GroupDesc.metaBytes, VerifiedLibraries.Mallocng.Proofs.GroupDesc.metaBytes]

@[simp] theorem emptyCtxFields_upstream : emptyCtxFields = CtxFields.fromUpstream VerifiedLibraries.Mallocng.Proofs.emptyCtxFields := rfl

@[simp] theorem slotEffCost_upstream (x : VerifiedLibraries.Mallocng.Proofs.SlotState) :
    slotEffCost (SlotState.fromUpstream x) = VerifiedLibraries.Mallocng.Proofs.slotEffCost x := by
  cases x <;> rfl

@[simp] theorem SlotState.isFree_upstream (x : VerifiedLibraries.Mallocng.Proofs.SlotState) :
    SlotState.isFree (SlotState.fromUpstream x) = VerifiedLibraries.Mallocng.Proofs.SlotState.isFree x := by
  cases x <;> rfl

@[simp] theorem SlotState.isClaimed_upstream (x : VerifiedLibraries.Mallocng.Proofs.SlotState) :
    SlotState.isClaimed (SlotState.fromUpstream x) = VerifiedLibraries.Mallocng.Proofs.SlotState.isClaimed x := by
  cases x <;> rfl

@[simp] theorem slotLiveCount_upstream (x : VerifiedLibraries.Mallocng.Proofs.SlotState) :
    slotLiveCount (SlotState.fromUpstream x) = VerifiedLibraries.Mallocng.Proofs.slotLiveCount x := by
  cases x <;> rfl

@[simp] theorem SlotState.fromUpstream_eq_freeAvail (x : VerifiedLibraries.Mallocng.Proofs.SlotState) :
    fromUpstream x = .freeAvail ↔ x = .freeAvail := by
  cases x <;> simp [fromUpstream]

@[simp] theorem SlotState.fromUpstream_eq_freeInactive (x : VerifiedLibraries.Mallocng.Proofs.SlotState) :
    fromUpstream x = .freeInactive ↔ x = .freeInactive := by
  cases x <;> simp [fromUpstream]

@[simp] theorem SlotState.fromUpstream_eq_claimed (x : VerifiedLibraries.Mallocng.Proofs.SlotState) :
    fromUpstream x = .claimed ↔ x = .claimed := by
  cases x <;> simp [fromUpstream]

@[simp] theorem SlotState.fromUpstream_eq_liveUser (x : VerifiedLibraries.Mallocng.Proofs.SlotState) (p : BitVec 64) (n k : Nat) :
    fromUpstream x = .liveUser p n k ↔ x = .liveUser p n k := by
  cases x <;> simp [fromUpstream]

@[simp] theorem SlotState.fromUpstream_eq_liveNested (x : VerifiedLibraries.Mallocng.Proofs.SlotState) (p : BitVec 64) :
    fromUpstream x = .liveNested p ↔ x = .liveNested p := by
  cases x <;> simp [fromUpstream]

@[simp] theorem GroupDesc.isEmpty_upstream (x : VerifiedLibraries.Mallocng.Proofs.GroupDesc) :
    GroupDesc.isEmpty (GroupDesc.fromUpstream x) = VerifiedLibraries.Mallocng.Proofs.GroupDesc.isEmpty x := by
  simp! [GroupDesc.isEmpty, VerifiedLibraries.Mallocng.Proofs.GroupDesc.isEmpty, Function.comp_def]

@[simp] theorem totalLiveEffCost_upstream (st : VerifiedLibraries.Mallocng.Proofs.MallocngSt) :
    totalLiveEffCost (MallocngSt.fromUpstream st) = VerifiedLibraries.Mallocng.Proofs.totalLiveEffCost st := by
  simp! [totalLiveEffCost, VerifiedLibraries.Mallocng.Proofs.totalLiveEffCost, List.map_map, List.filter_map, List.flatMap_map, Function.comp_def]

@[simp] theorem totalClaimedSlots_upstream (st : VerifiedLibraries.Mallocng.Proofs.MallocngSt) :
    totalClaimedSlots (MallocngSt.fromUpstream st) = VerifiedLibraries.Mallocng.Proofs.totalClaimedSlots st := by
  simp! [totalClaimedSlots, VerifiedLibraries.Mallocng.Proofs.totalClaimedSlots, List.map_map, List.filter_map, List.flatMap_map, Function.comp_def]

@[simp] theorem totalLiveCount_upstream (st : VerifiedLibraries.Mallocng.Proofs.MallocngSt) :
    totalLiveCount (MallocngSt.fromUpstream st) = VerifiedLibraries.Mallocng.Proofs.totalLiveCount st := by
  simp! [totalLiveCount, VerifiedLibraries.Mallocng.Proofs.totalLiveCount, List.map_map, List.filter_map, List.flatMap_map, Function.comp_def]

@[simp] theorem dynamicRootRegions_upstream (st : VerifiedLibraries.Mallocng.Proofs.MallocngSt) :
    dynamicRootRegions (MallocngSt.fromUpstream st) = VerifiedLibraries.Mallocng.Proofs.dynamicRootRegions st := by
  simp! [dynamicRootRegions, VerifiedLibraries.Mallocng.Proofs.dynamicRootRegions, List.map_map, List.filter_map, List.flatMap_map, Function.comp_def]
  all_goals rfl

@[simp] theorem MetaAreaDesc.slotAddr_fun_upstream (x : VerifiedLibraries.Mallocng.Proofs.MetaAreaDesc) :
    (fromUpstream x).slotAddr = x.slotAddr := funext (slotAddr_upstream x)

@[simp] theorem allMetaSlots_upstream (st : VerifiedLibraries.Mallocng.Proofs.MallocngSt) :
    allMetaSlots (MallocngSt.fromUpstream st) = VerifiedLibraries.Mallocng.Proofs.allMetaSlots st := by
  simp! [allMetaSlots, VerifiedLibraries.Mallocng.Proofs.allMetaSlots, List.map_map, List.filter_map, List.flatMap_map, Function.comp_def]

end CaseStudies.AlloyRlp.AllocatorModel
