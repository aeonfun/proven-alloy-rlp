module

public import VerifiedLibraries.Mallocng.Proofs.Common

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open VerifiedLibraries.Mallocng.Proofs

/-- Allocator caller state that actual metadata allocation never changes.
Lazy initialization may update secret/init/brk and every source may update
metadata bookkeeping, while all allocation-class, bounce/sequence and auxv
caller data are preserved exactly. This is an internal execution invariant. -/
structure TierCAllocatorMetaCallerPreserved (before after : MallocngSt) : Prop where
  mmapCounter : after.ctx.mmapCounter = before.ctx.mmapCounter
  active : after.ctx.active = before.ctx.active
  usageByClass : after.ctx.usageByClass = before.ctx.usageByClass
  unmapSeq : after.ctx.unmapSeq = before.ctx.unmapSeq
  bounces : after.ctx.bounces = before.ctx.bounces
  seq : after.ctx.seq = before.ctx.seq
  seqPad : after.ctx.seqPad = before.ctx.seqPad
  activeLists : after.activeLists = before.activeLists
  auxvPtr : after.auxvPtr = before.auxvPtr
  auxvSnap : after.auxvSnap = before.auxvSnap

theorem TierCAllocatorMetaCallerPreserved.refl (st : MallocngSt) :
    TierCAllocatorMetaCallerPreserved st st := by constructor <;> rfl

theorem TierCAllocatorMetaCallerPreserved.trans {s0 sm sf : MallocngSt}
    (h : TierCAllocatorMetaCallerPreserved s0 sm)
    (h' : TierCAllocatorMetaCallerPreserved sm sf) :
    TierCAllocatorMetaCallerPreserved s0 sf := by
  exact ⟨h'.1.trans h.1, h'.2.trans h.2, h'.3.trans h.3, h'.4.trans h.4,
    h'.5.trans h.5, h'.6.trans h.6, h'.7.trans h.7, h'.8.trans h.8,
    h'.9.trans h.9, h'.10.trans h.10⟩

end CaseStudies.AlloyRlp.Proofs
