module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorMetaLazyFallback
public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorMetaTransition

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

set_option maxHeartbeats 2000000
set_option Elab.async false

/-- Exact concrete successor of lazy brk growth, guard decommit and activation. -/
def tierCAllocatorMetaAfterLazy (st : MallocngSt) (brkStart secret : BitVec 64) : MallocngSt :=
  let ap := brkStart + 4096#64
  { st with
    ctx := { st.ctx with secret := secret, initDone := 1#32, availMeta := ap + 64#64, availMetaCount := 100#64, metaAreaHead := ap, metaAreaTail := ap, availMetaAreas := ap + 4096#64, brk := brkStart + 8192#64 }
    metaAreas := [{ base := ap, next := 0#64 }]
    guardPages := [brkStart]
    bumpMetas := (List.range 100).map
      (fun j => ({ base := ap, next := 0#64 } : MetaAreaDesc).slotAddr (1 + j))
    reservedMetas := (ap + 24#64) :: st.reservedMetas
    masterDom := rangeAddrs brkStart 8192
    byteVal := writeBytesToMap (fun _ => 0#8) ap (metaHdrBytes secret 0#64) }

/-- Exact complete WF and ownership transition for the lazy success path.
Only the upstream pure model transition is reused; no stock machine loading
or allocator contract theorem is invoked. -/
theorem tierCAllocatorMetaAfterLazy_transition {inflight : Nat}
    {base brkStart brk : BitVec 64} {liveCost peakCost : Nat} {st : MallocngSt}
    (hw : MallocngWFInflight inflight base brkStart brk liveCost peakCost st)
    (hinflight : inflight ≤ 7) (hinit : st.ctx.initDone = 0#32) (secret : BitVec 64)
    (hfit : (brkStart + 8192#64).toNat ≤ 2^48) :
    let ap := brkStart + 4096#64
    let after := tierCAllocatorMetaAfterLazy st brkStart secret
    (brk = brkStart ∧ 65536 ≤ brkStart.toNat ∧ 4096 ∣ brkStart.toNat ∧
      brkStart.toNat + 8192 ≤ 2^48) ∧
    ((ap + 24#64) ≠ 0#64 ∧ 4096 ≤ (ap + 24#64).toNat ∧
      (ap + 24#64).toNat % 8 = 0 ∧ (ap + 24#64).toNat + 40 ≤ 2^48 ∧
      (ap + 24#64) ∉ st.reservedMetas) ∧
    MallocngWFInflight (inflight + 1) base brkStart (brkStart + 8192#64) liveCost peakCost after ∧
    (∀ g ∈ st.groups, ∀ a : BitVec 64,
      (InRegion g.metaPtr 40 a ∨ InRegion g.mem g.totalBytes a) → after.byteVal a = st.byteVal a) ∧
    ByteMap st.masterDom (OwnedRwByte st) st.byteVal = emp ∧
    ProtNoneByteMap st.masterDom (OwnedProtNoneByte st) st.byteVal = emp ∧
    (((ap ↦ₛ metaHdrBytes secret 0#64) ∗ ((ap + 64#64) ↦ₛ List.replicate 4032 0#8)) =
      ByteMap after.masterDom (OwnedRwByte after) after.byteVal) ∧
    ((brkStart ↦ₙ List.replicate 4096 0#8) =
      ProtNoneByteMap after.masterDom (OwnedProtNoneByte after) after.byteVal) ∧
    MappedSet after.masterDom (OwnedMappedByte after) =
      MappedSet st.masterDom (OwnedMappedByte st) := by
  exact slowPathB1_trans hw hinflight hinit secret hfit

/-- The lazy successor has exactly the new metadata page and guard page as
its dynamic roots, rather than accumulating a historical mapping envelope. -/
theorem tierCAllocatorMetaAfterLazy_roots {inflight : Nat}
    {base brkStart brk : BitVec 64} {liveCost peakCost : Nat} {st : MallocngSt}
    (hw : MallocngWFInflight inflight base brkStart brk liveCost peakCost st)
    (hinit : st.ctx.initDone = 0#32) (secret : BitVec 64) :
    dynamicRootRegions (tierCAllocatorMetaAfterLazy st brkStart secret) =
      [(brkStart + 4096#64, 4096), (brkStart, 4096)] := by
  obtain ⟨_, _, _, _, _, hav, _, _, _, hgroups, _, _⟩ := hw.initZero_wf hinit
  simp only [dynamicRootRegions, tierCAllocatorMetaAfterLazy, hav, hgroups,
    List.map_cons, List.map_nil, List.filter_nil, List.append_nil, List.cons_append, List.nil_append]

/-- The full successor keeps the current budget counts and exact interval
bound while adding only8192bytes of current metadata/guard footprint. -/
theorem tierCAllocatorMetaAfterLazy_counts {inflight : Nat}
    {base brkStart brk : BitVec 64} {b : MallocngBudget} {ivs : List (BitVec 64 × Nat)}
    {st : MallocngSt}
    (hw : MallocngWFInflight inflight base brkStart brk b.liveCost b.peakCost st)
    (hi : MallocngCountIvsWF b ivs st) (hinit : st.ctx.initDone = 0#32) (secret : BitVec 64) :
    MallocngCountIvsWF b [(brkStart + 4096#64, 4096), (brkStart, 4096)]
      (tierCAllocatorMetaAfterLazy st brkStart secret) ∧
    ((dynamicRootRegions (tierCAllocatorMetaAfterLazy st brkStart secret)).map Prod.snd).sum = 8192 := by
  have hr := tierCAllocatorMetaAfterLazy_roots hw hinit secret
  refine ⟨⟨hi.1, hi.2.1, hr.symm, by simp; omega, by simp [tierCAllocatorMetaAfterLazy], hi.2.2.2.2.2⟩, ?_⟩
  rw [hr]
  rfl

end CaseStudies.AlloyRlp.Proofs
