module

public import VerifiedLibraries.Mallocng.Proofs.Common
public import CaseStudies.AlloyRlp.Spec.AllocatorModel.Common
import all CaseStudies.AlloyRlp.Spec.AllocatorModel.Common
import all CaseStudies.AlloyRlp.Spec.AllocatorModel.CostGroupTable
import all CaseStudies.AlloyRlp.Spec.AllocatorModel.Defs
import all CaseStudies.AlloyRlp.Spec.AllocatorModel.Cells
import all CaseStudies.AlloyRlp.Spec.AllocatorModel.GhostToken
import all CaseStudies.AlloyRlp.Spec.AllocatorModel.SizeClasses
import all VerifiedLibraries.Mallocng.Proofs.Common
import all VerifiedLibraries.Mallocng.Proofs.Cost.GroupTable
import all VerifiedLibraries.Mallocng.Proofs.Defs
import all VerifiedLibraries.Mallocng.Proofs.Cells
import all VerifiedLibraries.Mallocng.Proofs.GhostToken
import all VerifiedLibraries.Mallocng.Proofs.SizeClasses
import CaseStudies.AlloyRlp.Proofs.AllocatorPrimitives

@[expose] public section
namespace CaseStudies.AlloyRlp.AllocatorModel
open Arm64 ProofLib VerifiedLibraries.Mallocng

/- Nominal record copies use explicit inverse conversions. No state or
   invariant field is discarded. The interface equality is proved below. -/

def MallocngLiveMap.toUpstream (x : MallocngLiveMap) : VerifiedLibraries.Mallocng.Proofs.MallocngLiveMap where
  req := x.req
  ov := x.ov

@[simp] theorem MallocngLiveMap.toUpstream_req (x : MallocngLiveMap) :
    (toUpstream x).req = x.req := rfl

@[simp] theorem MallocngLiveMap.toUpstream_ov (x : MallocngLiveMap) :
    (toUpstream x).ov = x.ov := rfl

def MallocngLiveMap.fromUpstream (x : VerifiedLibraries.Mallocng.Proofs.MallocngLiveMap) : MallocngLiveMap where
  req := x.req
  ov := x.ov

@[simp] theorem MallocngLiveMap.fromUpstream_req (x : VerifiedLibraries.Mallocng.Proofs.MallocngLiveMap) :
    (fromUpstream x).req = x.req := rfl

@[simp] theorem MallocngLiveMap.fromUpstream_ov (x : VerifiedLibraries.Mallocng.Proofs.MallocngLiveMap) :
    (fromUpstream x).ov = x.ov := rfl

@[simp] theorem MallocngLiveMap.toUpstream_fromUpstream (x : VerifiedLibraries.Mallocng.Proofs.MallocngLiveMap) :
    toUpstream (fromUpstream x) = x := by
  cases x
  all_goals simp [toUpstream, fromUpstream, List.map_map, Function.comp_def]

@[simp] theorem MallocngLiveMap.fromUpstream_toUpstream (x : MallocngLiveMap) :
    fromUpstream (toUpstream x) = x := by
  cases x
  all_goals simp [fromUpstream, toUpstream, List.map_map, Function.comp_def]

@[simp] theorem MallocngLiveMap.fromUpstream_inj (x y : VerifiedLibraries.Mallocng.Proofs.MallocngLiveMap) :
    fromUpstream x = fromUpstream y ↔ x = y := by
  constructor
  · intro h
    have := congrArg toUpstream h
    simpa only [toUpstream_fromUpstream] using this
  · exact congrArg fromUpstream

def CtxFields.toUpstream (x : CtxFields) : VerifiedLibraries.Mallocng.Proofs.CtxFields where
  secret := x.secret
  initDone := x.initDone
  mmapCounter := x.mmapCounter
  freeMetaHead := x.freeMetaHead
  availMeta := x.availMeta
  availMetaCount := x.availMetaCount
  availMetaAreaCount := x.availMetaAreaCount
  metaAllocShift := x.metaAllocShift
  metaAreaHead := x.metaAreaHead
  metaAreaTail := x.metaAreaTail
  availMetaAreas := x.availMetaAreas
  active := x.active
  usageByClass := x.usageByClass
  unmapSeq := x.unmapSeq
  bounces := x.bounces
  seq := x.seq
  seqPad := x.seqPad
  brk := x.brk

@[simp] theorem CtxFields.toUpstream_secret (x : CtxFields) :
    (toUpstream x).secret = x.secret := rfl

@[simp] theorem CtxFields.toUpstream_initDone (x : CtxFields) :
    (toUpstream x).initDone = x.initDone := rfl

@[simp] theorem CtxFields.toUpstream_mmapCounter (x : CtxFields) :
    (toUpstream x).mmapCounter = x.mmapCounter := rfl

@[simp] theorem CtxFields.toUpstream_freeMetaHead (x : CtxFields) :
    (toUpstream x).freeMetaHead = x.freeMetaHead := rfl

@[simp] theorem CtxFields.toUpstream_availMeta (x : CtxFields) :
    (toUpstream x).availMeta = x.availMeta := rfl

@[simp] theorem CtxFields.toUpstream_availMetaCount (x : CtxFields) :
    (toUpstream x).availMetaCount = x.availMetaCount := rfl

@[simp] theorem CtxFields.toUpstream_availMetaAreaCount (x : CtxFields) :
    (toUpstream x).availMetaAreaCount = x.availMetaAreaCount := rfl

@[simp] theorem CtxFields.toUpstream_metaAllocShift (x : CtxFields) :
    (toUpstream x).metaAllocShift = x.metaAllocShift := rfl

@[simp] theorem CtxFields.toUpstream_metaAreaHead (x : CtxFields) :
    (toUpstream x).metaAreaHead = x.metaAreaHead := rfl

@[simp] theorem CtxFields.toUpstream_metaAreaTail (x : CtxFields) :
    (toUpstream x).metaAreaTail = x.metaAreaTail := rfl

@[simp] theorem CtxFields.toUpstream_availMetaAreas (x : CtxFields) :
    (toUpstream x).availMetaAreas = x.availMetaAreas := rfl

@[simp] theorem CtxFields.toUpstream_active (x : CtxFields) :
    (toUpstream x).active = x.active := rfl

@[simp] theorem CtxFields.toUpstream_usageByClass (x : CtxFields) :
    (toUpstream x).usageByClass = x.usageByClass := rfl

@[simp] theorem CtxFields.toUpstream_unmapSeq (x : CtxFields) :
    (toUpstream x).unmapSeq = x.unmapSeq := rfl

@[simp] theorem CtxFields.toUpstream_bounces (x : CtxFields) :
    (toUpstream x).bounces = x.bounces := rfl

@[simp] theorem CtxFields.toUpstream_seq (x : CtxFields) :
    (toUpstream x).seq = x.seq := rfl

@[simp] theorem CtxFields.toUpstream_seqPad (x : CtxFields) :
    (toUpstream x).seqPad = x.seqPad := rfl

@[simp] theorem CtxFields.toUpstream_brk (x : CtxFields) :
    (toUpstream x).brk = x.brk := rfl

def CtxFields.fromUpstream (x : VerifiedLibraries.Mallocng.Proofs.CtxFields) : CtxFields where
  secret := x.secret
  initDone := x.initDone
  mmapCounter := x.mmapCounter
  freeMetaHead := x.freeMetaHead
  availMeta := x.availMeta
  availMetaCount := x.availMetaCount
  availMetaAreaCount := x.availMetaAreaCount
  metaAllocShift := x.metaAllocShift
  metaAreaHead := x.metaAreaHead
  metaAreaTail := x.metaAreaTail
  availMetaAreas := x.availMetaAreas
  active := x.active
  usageByClass := x.usageByClass
  unmapSeq := x.unmapSeq
  bounces := x.bounces
  seq := x.seq
  seqPad := x.seqPad
  brk := x.brk

@[simp] theorem CtxFields.fromUpstream_secret (x : VerifiedLibraries.Mallocng.Proofs.CtxFields) :
    (fromUpstream x).secret = x.secret := rfl

@[simp] theorem CtxFields.fromUpstream_initDone (x : VerifiedLibraries.Mallocng.Proofs.CtxFields) :
    (fromUpstream x).initDone = x.initDone := rfl

@[simp] theorem CtxFields.fromUpstream_mmapCounter (x : VerifiedLibraries.Mallocng.Proofs.CtxFields) :
    (fromUpstream x).mmapCounter = x.mmapCounter := rfl

@[simp] theorem CtxFields.fromUpstream_freeMetaHead (x : VerifiedLibraries.Mallocng.Proofs.CtxFields) :
    (fromUpstream x).freeMetaHead = x.freeMetaHead := rfl

@[simp] theorem CtxFields.fromUpstream_availMeta (x : VerifiedLibraries.Mallocng.Proofs.CtxFields) :
    (fromUpstream x).availMeta = x.availMeta := rfl

@[simp] theorem CtxFields.fromUpstream_availMetaCount (x : VerifiedLibraries.Mallocng.Proofs.CtxFields) :
    (fromUpstream x).availMetaCount = x.availMetaCount := rfl

@[simp] theorem CtxFields.fromUpstream_availMetaAreaCount (x : VerifiedLibraries.Mallocng.Proofs.CtxFields) :
    (fromUpstream x).availMetaAreaCount = x.availMetaAreaCount := rfl

@[simp] theorem CtxFields.fromUpstream_metaAllocShift (x : VerifiedLibraries.Mallocng.Proofs.CtxFields) :
    (fromUpstream x).metaAllocShift = x.metaAllocShift := rfl

@[simp] theorem CtxFields.fromUpstream_metaAreaHead (x : VerifiedLibraries.Mallocng.Proofs.CtxFields) :
    (fromUpstream x).metaAreaHead = x.metaAreaHead := rfl

@[simp] theorem CtxFields.fromUpstream_metaAreaTail (x : VerifiedLibraries.Mallocng.Proofs.CtxFields) :
    (fromUpstream x).metaAreaTail = x.metaAreaTail := rfl

@[simp] theorem CtxFields.fromUpstream_availMetaAreas (x : VerifiedLibraries.Mallocng.Proofs.CtxFields) :
    (fromUpstream x).availMetaAreas = x.availMetaAreas := rfl

@[simp] theorem CtxFields.fromUpstream_active (x : VerifiedLibraries.Mallocng.Proofs.CtxFields) :
    (fromUpstream x).active = x.active := rfl

@[simp] theorem CtxFields.fromUpstream_usageByClass (x : VerifiedLibraries.Mallocng.Proofs.CtxFields) :
    (fromUpstream x).usageByClass = x.usageByClass := rfl

@[simp] theorem CtxFields.fromUpstream_unmapSeq (x : VerifiedLibraries.Mallocng.Proofs.CtxFields) :
    (fromUpstream x).unmapSeq = x.unmapSeq := rfl

@[simp] theorem CtxFields.fromUpstream_bounces (x : VerifiedLibraries.Mallocng.Proofs.CtxFields) :
    (fromUpstream x).bounces = x.bounces := rfl

@[simp] theorem CtxFields.fromUpstream_seq (x : VerifiedLibraries.Mallocng.Proofs.CtxFields) :
    (fromUpstream x).seq = x.seq := rfl

@[simp] theorem CtxFields.fromUpstream_seqPad (x : VerifiedLibraries.Mallocng.Proofs.CtxFields) :
    (fromUpstream x).seqPad = x.seqPad := rfl

@[simp] theorem CtxFields.fromUpstream_brk (x : VerifiedLibraries.Mallocng.Proofs.CtxFields) :
    (fromUpstream x).brk = x.brk := rfl

@[simp] theorem CtxFields.toUpstream_fromUpstream (x : VerifiedLibraries.Mallocng.Proofs.CtxFields) :
    toUpstream (fromUpstream x) = x := by
  cases x
  all_goals simp [toUpstream, fromUpstream, List.map_map, Function.comp_def]

@[simp] theorem CtxFields.fromUpstream_toUpstream (x : CtxFields) :
    fromUpstream (toUpstream x) = x := by
  cases x
  all_goals simp [fromUpstream, toUpstream, List.map_map, Function.comp_def]

@[simp] theorem CtxFields.fromUpstream_inj (x y : VerifiedLibraries.Mallocng.Proofs.CtxFields) :
    fromUpstream x = fromUpstream y ↔ x = y := by
  constructor
  · intro h
    have := congrArg toUpstream h
    simpa only [toUpstream_fromUpstream] using this
  · exact congrArg fromUpstream

def SlotState.toUpstream : SlotState → VerifiedLibraries.Mallocng.Proofs.SlotState
  | .freeAvail => .freeAvail
  | .freeInactive => .freeInactive
  | .claimed => .claimed
  | .liveNested p => .liveNested p
  | .liveUser p n k => .liveUser p n k

def SlotState.fromUpstream : VerifiedLibraries.Mallocng.Proofs.SlotState → SlotState
  | .freeAvail => .freeAvail
  | .freeInactive => .freeInactive
  | .claimed => .claimed
  | .liveNested p => .liveNested p
  | .liveUser p n k => .liveUser p n k

@[simp] theorem SlotState.toUpstream_fromUpstream (x : VerifiedLibraries.Mallocng.Proofs.SlotState) :
    toUpstream (fromUpstream x) = x := by
  cases x
  all_goals simp [toUpstream, fromUpstream, List.map_map, Function.comp_def]

@[simp] theorem SlotState.fromUpstream_toUpstream (x : SlotState) :
    fromUpstream (toUpstream x) = x := by
  cases x
  all_goals simp [fromUpstream, toUpstream, List.map_map, Function.comp_def]

@[simp] theorem SlotState.fromUpstream_inj (x y : VerifiedLibraries.Mallocng.Proofs.SlotState) :
    fromUpstream x = fromUpstream y ↔ x = y := by
  constructor
  · intro h
    have := congrArg toUpstream h
    simpa only [toUpstream_fromUpstream] using this
  · exact congrArg fromUpstream

def GroupDesc.toUpstream (x : GroupDesc) : VerifiedLibraries.Mallocng.Proofs.GroupDesc where
  metaPtr := x.metaPtr
  prev := x.prev
  next := x.next
  mem := x.mem
  availMask := x.availMask
  freedMask := x.freedMask
  lastIdx := x.lastIdx
  sc := x.sc
  maplen := x.maplen
  activeByte := x.activeByte
  parentMeta := x.parentMeta
  nestedCap := x.nestedCap
  slots := x.slots.map SlotState.toUpstream
  freshZero := x.freshZero

@[simp] theorem GroupDesc.toUpstream_metaPtr (x : GroupDesc) :
    (toUpstream x).metaPtr = x.metaPtr := rfl

@[simp] theorem GroupDesc.toUpstream_prev (x : GroupDesc) :
    (toUpstream x).prev = x.prev := rfl

@[simp] theorem GroupDesc.toUpstream_next (x : GroupDesc) :
    (toUpstream x).next = x.next := rfl

@[simp] theorem GroupDesc.toUpstream_mem (x : GroupDesc) :
    (toUpstream x).mem = x.mem := rfl

@[simp] theorem GroupDesc.toUpstream_availMask (x : GroupDesc) :
    (toUpstream x).availMask = x.availMask := rfl

@[simp] theorem GroupDesc.toUpstream_freedMask (x : GroupDesc) :
    (toUpstream x).freedMask = x.freedMask := rfl

@[simp] theorem GroupDesc.toUpstream_lastIdx (x : GroupDesc) :
    (toUpstream x).lastIdx = x.lastIdx := rfl

@[simp] theorem GroupDesc.toUpstream_sc (x : GroupDesc) :
    (toUpstream x).sc = x.sc := rfl

@[simp] theorem GroupDesc.toUpstream_maplen (x : GroupDesc) :
    (toUpstream x).maplen = x.maplen := rfl

@[simp] theorem GroupDesc.toUpstream_activeByte (x : GroupDesc) :
    (toUpstream x).activeByte = x.activeByte := rfl

@[simp] theorem GroupDesc.toUpstream_parentMeta (x : GroupDesc) :
    (toUpstream x).parentMeta = x.parentMeta := rfl

@[simp] theorem GroupDesc.toUpstream_nestedCap (x : GroupDesc) :
    (toUpstream x).nestedCap = x.nestedCap := rfl

@[simp] theorem GroupDesc.toUpstream_slots (x : GroupDesc) :
    (toUpstream x).slots = x.slots.map SlotState.toUpstream := rfl

@[simp] theorem GroupDesc.toUpstream_freshZero (x : GroupDesc) :
    (toUpstream x).freshZero = x.freshZero := rfl

def GroupDesc.fromUpstream (x : VerifiedLibraries.Mallocng.Proofs.GroupDesc) : GroupDesc where
  metaPtr := x.metaPtr
  prev := x.prev
  next := x.next
  mem := x.mem
  availMask := x.availMask
  freedMask := x.freedMask
  lastIdx := x.lastIdx
  sc := x.sc
  maplen := x.maplen
  activeByte := x.activeByte
  parentMeta := x.parentMeta
  nestedCap := x.nestedCap
  slots := x.slots.map SlotState.fromUpstream
  freshZero := x.freshZero

@[simp] theorem GroupDesc.fromUpstream_metaPtr (x : VerifiedLibraries.Mallocng.Proofs.GroupDesc) :
    (fromUpstream x).metaPtr = x.metaPtr := rfl

@[simp] theorem GroupDesc.fromUpstream_prev (x : VerifiedLibraries.Mallocng.Proofs.GroupDesc) :
    (fromUpstream x).prev = x.prev := rfl

@[simp] theorem GroupDesc.fromUpstream_next (x : VerifiedLibraries.Mallocng.Proofs.GroupDesc) :
    (fromUpstream x).next = x.next := rfl

@[simp] theorem GroupDesc.fromUpstream_mem (x : VerifiedLibraries.Mallocng.Proofs.GroupDesc) :
    (fromUpstream x).mem = x.mem := rfl

@[simp] theorem GroupDesc.fromUpstream_availMask (x : VerifiedLibraries.Mallocng.Proofs.GroupDesc) :
    (fromUpstream x).availMask = x.availMask := rfl

@[simp] theorem GroupDesc.fromUpstream_freedMask (x : VerifiedLibraries.Mallocng.Proofs.GroupDesc) :
    (fromUpstream x).freedMask = x.freedMask := rfl

@[simp] theorem GroupDesc.fromUpstream_lastIdx (x : VerifiedLibraries.Mallocng.Proofs.GroupDesc) :
    (fromUpstream x).lastIdx = x.lastIdx := rfl

@[simp] theorem GroupDesc.fromUpstream_sc (x : VerifiedLibraries.Mallocng.Proofs.GroupDesc) :
    (fromUpstream x).sc = x.sc := rfl

@[simp] theorem GroupDesc.fromUpstream_maplen (x : VerifiedLibraries.Mallocng.Proofs.GroupDesc) :
    (fromUpstream x).maplen = x.maplen := rfl

@[simp] theorem GroupDesc.fromUpstream_activeByte (x : VerifiedLibraries.Mallocng.Proofs.GroupDesc) :
    (fromUpstream x).activeByte = x.activeByte := rfl

@[simp] theorem GroupDesc.fromUpstream_parentMeta (x : VerifiedLibraries.Mallocng.Proofs.GroupDesc) :
    (fromUpstream x).parentMeta = x.parentMeta := rfl

@[simp] theorem GroupDesc.fromUpstream_nestedCap (x : VerifiedLibraries.Mallocng.Proofs.GroupDesc) :
    (fromUpstream x).nestedCap = x.nestedCap := rfl

@[simp] theorem GroupDesc.fromUpstream_slots (x : VerifiedLibraries.Mallocng.Proofs.GroupDesc) :
    (fromUpstream x).slots = x.slots.map SlotState.fromUpstream := rfl

@[simp] theorem GroupDesc.fromUpstream_freshZero (x : VerifiedLibraries.Mallocng.Proofs.GroupDesc) :
    (fromUpstream x).freshZero = x.freshZero := rfl

@[simp] theorem GroupDesc.toUpstream_fromUpstream (x : VerifiedLibraries.Mallocng.Proofs.GroupDesc) :
    toUpstream (fromUpstream x) = x := by
  cases x
  all_goals simp [toUpstream, fromUpstream, List.map_map, Function.comp_def]

@[simp] theorem GroupDesc.fromUpstream_toUpstream (x : GroupDesc) :
    fromUpstream (toUpstream x) = x := by
  cases x
  all_goals simp [fromUpstream, toUpstream, List.map_map, Function.comp_def]

@[simp] theorem GroupDesc.fromUpstream_inj (x y : VerifiedLibraries.Mallocng.Proofs.GroupDesc) :
    fromUpstream x = fromUpstream y ↔ x = y := by
  constructor
  · intro h
    have := congrArg toUpstream h
    simpa only [toUpstream_fromUpstream] using this
  · exact congrArg fromUpstream

def MetaAreaDesc.toUpstream (x : MetaAreaDesc) : VerifiedLibraries.Mallocng.Proofs.MetaAreaDesc where
  base := x.base
  next := x.next

@[simp] theorem MetaAreaDesc.toUpstream_base (x : MetaAreaDesc) :
    (toUpstream x).base = x.base := rfl

@[simp] theorem MetaAreaDesc.toUpstream_next (x : MetaAreaDesc) :
    (toUpstream x).next = x.next := rfl

def MetaAreaDesc.fromUpstream (x : VerifiedLibraries.Mallocng.Proofs.MetaAreaDesc) : MetaAreaDesc where
  base := x.base
  next := x.next

@[simp] theorem MetaAreaDesc.fromUpstream_base (x : VerifiedLibraries.Mallocng.Proofs.MetaAreaDesc) :
    (fromUpstream x).base = x.base := rfl

@[simp] theorem MetaAreaDesc.fromUpstream_next (x : VerifiedLibraries.Mallocng.Proofs.MetaAreaDesc) :
    (fromUpstream x).next = x.next := rfl

@[simp] theorem MetaAreaDesc.toUpstream_fromUpstream (x : VerifiedLibraries.Mallocng.Proofs.MetaAreaDesc) :
    toUpstream (fromUpstream x) = x := by
  cases x
  all_goals simp [toUpstream, fromUpstream, List.map_map, Function.comp_def]

@[simp] theorem MetaAreaDesc.fromUpstream_toUpstream (x : MetaAreaDesc) :
    fromUpstream (toUpstream x) = x := by
  cases x
  all_goals simp [fromUpstream, toUpstream, List.map_map, Function.comp_def]

@[simp] theorem MetaAreaDesc.fromUpstream_inj (x y : VerifiedLibraries.Mallocng.Proofs.MetaAreaDesc) :
    fromUpstream x = fromUpstream y ↔ x = y := by
  constructor
  · intro h
    have := congrArg toUpstream h
    simpa only [toUpstream_fromUpstream] using this
  · exact congrArg fromUpstream

def FreeMetaDesc.toUpstream (x : FreeMetaDesc) : VerifiedLibraries.Mallocng.Proofs.FreeMetaDesc where
  ptr := x.ptr
  prev := x.prev
  next := x.next

@[simp] theorem FreeMetaDesc.toUpstream_ptr (x : FreeMetaDesc) :
    (toUpstream x).ptr = x.ptr := rfl

@[simp] theorem FreeMetaDesc.toUpstream_prev (x : FreeMetaDesc) :
    (toUpstream x).prev = x.prev := rfl

@[simp] theorem FreeMetaDesc.toUpstream_next (x : FreeMetaDesc) :
    (toUpstream x).next = x.next := rfl

def FreeMetaDesc.fromUpstream (x : VerifiedLibraries.Mallocng.Proofs.FreeMetaDesc) : FreeMetaDesc where
  ptr := x.ptr
  prev := x.prev
  next := x.next

@[simp] theorem FreeMetaDesc.fromUpstream_ptr (x : VerifiedLibraries.Mallocng.Proofs.FreeMetaDesc) :
    (fromUpstream x).ptr = x.ptr := rfl

@[simp] theorem FreeMetaDesc.fromUpstream_prev (x : VerifiedLibraries.Mallocng.Proofs.FreeMetaDesc) :
    (fromUpstream x).prev = x.prev := rfl

@[simp] theorem FreeMetaDesc.fromUpstream_next (x : VerifiedLibraries.Mallocng.Proofs.FreeMetaDesc) :
    (fromUpstream x).next = x.next := rfl

@[simp] theorem FreeMetaDesc.toUpstream_fromUpstream (x : VerifiedLibraries.Mallocng.Proofs.FreeMetaDesc) :
    toUpstream (fromUpstream x) = x := by
  cases x
  all_goals simp [toUpstream, fromUpstream, List.map_map, Function.comp_def]

@[simp] theorem FreeMetaDesc.fromUpstream_toUpstream (x : FreeMetaDesc) :
    fromUpstream (toUpstream x) = x := by
  cases x
  all_goals simp [fromUpstream, toUpstream, List.map_map, Function.comp_def]

@[simp] theorem FreeMetaDesc.fromUpstream_inj (x y : VerifiedLibraries.Mallocng.Proofs.FreeMetaDesc) :
    fromUpstream x = fromUpstream y ↔ x = y := by
  constructor
  · intro h
    have := congrArg toUpstream h
    simpa only [toUpstream_fromUpstream] using this
  · exact congrArg fromUpstream

def MallocngSt.toUpstream (x : MallocngSt) : VerifiedLibraries.Mallocng.Proofs.MallocngSt where
  ctx := CtxFields.toUpstream x.ctx
  auxvPtr := x.auxvPtr
  auxvSnap := x.auxvSnap
  metaAreas := x.metaAreas.map MetaAreaDesc.toUpstream
  mmapMetaAreas := x.mmapMetaAreas
  guardPages := x.guardPages
  mmapGuardPages := x.mmapGuardPages
  availMetaPages := x.availMetaPages
  freeMetas := x.freeMetas.map FreeMetaDesc.toUpstream
  bumpMetas := x.bumpMetas
  reservedMetas := x.reservedMetas
  groups := x.groups.map GroupDesc.toUpstream
  activeLists := x.activeLists
  masterDom := x.masterDom
  byteVal := x.byteVal
  liveMap := MallocngLiveMap.toUpstream x.liveMap

@[simp] theorem MallocngSt.toUpstream_ctx (x : MallocngSt) :
    (toUpstream x).ctx = CtxFields.toUpstream x.ctx := rfl

@[simp] theorem MallocngSt.toUpstream_auxvPtr (x : MallocngSt) :
    (toUpstream x).auxvPtr = x.auxvPtr := rfl

@[simp] theorem MallocngSt.toUpstream_auxvSnap (x : MallocngSt) :
    (toUpstream x).auxvSnap = x.auxvSnap := rfl

@[simp] theorem MallocngSt.toUpstream_metaAreas (x : MallocngSt) :
    (toUpstream x).metaAreas = x.metaAreas.map MetaAreaDesc.toUpstream := rfl

@[simp] theorem MallocngSt.toUpstream_mmapMetaAreas (x : MallocngSt) :
    (toUpstream x).mmapMetaAreas = x.mmapMetaAreas := rfl

@[simp] theorem MallocngSt.toUpstream_guardPages (x : MallocngSt) :
    (toUpstream x).guardPages = x.guardPages := rfl

@[simp] theorem MallocngSt.toUpstream_mmapGuardPages (x : MallocngSt) :
    (toUpstream x).mmapGuardPages = x.mmapGuardPages := rfl

@[simp] theorem MallocngSt.toUpstream_availMetaPages (x : MallocngSt) :
    (toUpstream x).availMetaPages = x.availMetaPages := rfl

@[simp] theorem MallocngSt.toUpstream_freeMetas (x : MallocngSt) :
    (toUpstream x).freeMetas = x.freeMetas.map FreeMetaDesc.toUpstream := rfl

@[simp] theorem MallocngSt.toUpstream_bumpMetas (x : MallocngSt) :
    (toUpstream x).bumpMetas = x.bumpMetas := rfl

@[simp] theorem MallocngSt.toUpstream_reservedMetas (x : MallocngSt) :
    (toUpstream x).reservedMetas = x.reservedMetas := rfl

@[simp] theorem MallocngSt.toUpstream_groups (x : MallocngSt) :
    (toUpstream x).groups = x.groups.map GroupDesc.toUpstream := rfl

@[simp] theorem MallocngSt.toUpstream_activeLists (x : MallocngSt) :
    (toUpstream x).activeLists = x.activeLists := rfl

@[simp] theorem MallocngSt.toUpstream_masterDom (x : MallocngSt) :
    (toUpstream x).masterDom = x.masterDom := rfl

@[simp] theorem MallocngSt.toUpstream_byteVal (x : MallocngSt) :
    (toUpstream x).byteVal = x.byteVal := rfl

@[simp] theorem MallocngSt.toUpstream_liveMap (x : MallocngSt) :
    (toUpstream x).liveMap = MallocngLiveMap.toUpstream x.liveMap := rfl

def MallocngSt.fromUpstream (x : VerifiedLibraries.Mallocng.Proofs.MallocngSt) : MallocngSt where
  ctx := CtxFields.fromUpstream x.ctx
  auxvPtr := x.auxvPtr
  auxvSnap := x.auxvSnap
  metaAreas := x.metaAreas.map MetaAreaDesc.fromUpstream
  mmapMetaAreas := x.mmapMetaAreas
  guardPages := x.guardPages
  mmapGuardPages := x.mmapGuardPages
  availMetaPages := x.availMetaPages
  freeMetas := x.freeMetas.map FreeMetaDesc.fromUpstream
  bumpMetas := x.bumpMetas
  reservedMetas := x.reservedMetas
  groups := x.groups.map GroupDesc.fromUpstream
  activeLists := x.activeLists
  masterDom := x.masterDom
  byteVal := x.byteVal
  liveMap := MallocngLiveMap.fromUpstream x.liveMap

@[simp] theorem MallocngSt.fromUpstream_ctx (x : VerifiedLibraries.Mallocng.Proofs.MallocngSt) :
    (fromUpstream x).ctx = CtxFields.fromUpstream x.ctx := rfl

@[simp] theorem MallocngSt.fromUpstream_auxvPtr (x : VerifiedLibraries.Mallocng.Proofs.MallocngSt) :
    (fromUpstream x).auxvPtr = x.auxvPtr := rfl

@[simp] theorem MallocngSt.fromUpstream_auxvSnap (x : VerifiedLibraries.Mallocng.Proofs.MallocngSt) :
    (fromUpstream x).auxvSnap = x.auxvSnap := rfl

@[simp] theorem MallocngSt.fromUpstream_metaAreas (x : VerifiedLibraries.Mallocng.Proofs.MallocngSt) :
    (fromUpstream x).metaAreas = x.metaAreas.map MetaAreaDesc.fromUpstream := rfl

@[simp] theorem MallocngSt.fromUpstream_mmapMetaAreas (x : VerifiedLibraries.Mallocng.Proofs.MallocngSt) :
    (fromUpstream x).mmapMetaAreas = x.mmapMetaAreas := rfl

@[simp] theorem MallocngSt.fromUpstream_guardPages (x : VerifiedLibraries.Mallocng.Proofs.MallocngSt) :
    (fromUpstream x).guardPages = x.guardPages := rfl

@[simp] theorem MallocngSt.fromUpstream_mmapGuardPages (x : VerifiedLibraries.Mallocng.Proofs.MallocngSt) :
    (fromUpstream x).mmapGuardPages = x.mmapGuardPages := rfl

@[simp] theorem MallocngSt.fromUpstream_availMetaPages (x : VerifiedLibraries.Mallocng.Proofs.MallocngSt) :
    (fromUpstream x).availMetaPages = x.availMetaPages := rfl

@[simp] theorem MallocngSt.fromUpstream_freeMetas (x : VerifiedLibraries.Mallocng.Proofs.MallocngSt) :
    (fromUpstream x).freeMetas = x.freeMetas.map FreeMetaDesc.fromUpstream := rfl

@[simp] theorem MallocngSt.fromUpstream_bumpMetas (x : VerifiedLibraries.Mallocng.Proofs.MallocngSt) :
    (fromUpstream x).bumpMetas = x.bumpMetas := rfl

@[simp] theorem MallocngSt.fromUpstream_reservedMetas (x : VerifiedLibraries.Mallocng.Proofs.MallocngSt) :
    (fromUpstream x).reservedMetas = x.reservedMetas := rfl

@[simp] theorem MallocngSt.fromUpstream_groups (x : VerifiedLibraries.Mallocng.Proofs.MallocngSt) :
    (fromUpstream x).groups = x.groups.map GroupDesc.fromUpstream := rfl

@[simp] theorem MallocngSt.fromUpstream_activeLists (x : VerifiedLibraries.Mallocng.Proofs.MallocngSt) :
    (fromUpstream x).activeLists = x.activeLists := rfl

@[simp] theorem MallocngSt.fromUpstream_masterDom (x : VerifiedLibraries.Mallocng.Proofs.MallocngSt) :
    (fromUpstream x).masterDom = x.masterDom := rfl

@[simp] theorem MallocngSt.fromUpstream_byteVal (x : VerifiedLibraries.Mallocng.Proofs.MallocngSt) :
    (fromUpstream x).byteVal = x.byteVal := rfl

@[simp] theorem MallocngSt.fromUpstream_liveMap (x : VerifiedLibraries.Mallocng.Proofs.MallocngSt) :
    (fromUpstream x).liveMap = MallocngLiveMap.fromUpstream x.liveMap := rfl

@[simp] theorem MallocngSt.toUpstream_fromUpstream (x : VerifiedLibraries.Mallocng.Proofs.MallocngSt) :
    toUpstream (fromUpstream x) = x := by
  cases x
  all_goals simp [toUpstream, fromUpstream, List.map_map, Function.comp_def]

@[simp] theorem MallocngSt.fromUpstream_toUpstream (x : MallocngSt) :
    fromUpstream (toUpstream x) = x := by
  cases x
  all_goals simp [fromUpstream, toUpstream, List.map_map, Function.comp_def]

@[simp] theorem MallocngSt.fromUpstream_inj (x y : VerifiedLibraries.Mallocng.Proofs.MallocngSt) :
    fromUpstream x = fromUpstream y ↔ x = y := by
  constructor
  · intro h
    have := congrArg toUpstream h
    simpa only [toUpstream_fromUpstream] using this
  · exact congrArg fromUpstream

end CaseStudies.AlloyRlp.AllocatorModel
