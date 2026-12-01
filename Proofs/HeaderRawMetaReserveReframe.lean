module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawMetaDisabledCore

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

set_option maxHeartbeats 8000000
set_option Elab.async false

/-- The exact final state of initialized disabled-brk metadata reservation.
The corresponding spatial reframe below is used before page activation;
it does not assert a completed core before actual stores execute. -/
def rawMetaReserveState (st : MallocngSt) (mb : BitVec 64) : MallocngSt :=
  let m := st.ctx.metaAllocShift.toNat
  let len := 4096 * 2 ^ (m + 1)
  let ap := mb + 4096#64
  let bv0 := writeBytesToMap st.byteVal mb (List.replicate len 0#8)
  let bv1 := if hne : st.metaAreas ≠ [] then writeBytesToMap bv0
    (st.metaAreas.getLast hne).base (metaHdrBytes st.ctx.secret ap) else bv0
  { st with
    ctx := { st.ctx with
      availMeta := ap + 64#64
      availMetaCount := 100#64
      availMetaAreaCount := BitVec.ofNat 64 (2 ^ (m + 1) - 2)
      metaAllocShift := BitVec.ofNat 64 (m + 1)
      metaAreaHead := (match st.metaAreas with | [] => ap | hd :: _ => hd.base)
      metaAreaTail := ap
      availMetaAreas := ap + 4096#64 }
    metaAreas := appendMetaArea st.metaAreas ap
    mmapMetaAreas := st.mmapMetaAreas ++ [ap]
    guardPages := st.guardPages ++ [mb]
    mmapGuardPages := st.mmapGuardPages ++ [mb]
    availMetaPages := (List.range (2 ^ (m + 1) - 2)).map
      (fun i => (ap + 4096#64) + BitVec.ofNat 64 (4096 * i))
    freeMetas := []
    bumpMetas := (List.range 100).map
      (fun j => ({base := ap, next := 0#64} : MetaAreaDesc).slotAddr (1 + j))
    reservedMetas := (ap + 24#64) :: st.reservedMetas
    masterDom := st.masterDom ++ rangeAddrs mb len
    byteVal := writeBytesToMap bv1 ap (metaHdrBytes st.ctx.secret 0#64) }

/-- Reframe the actual fresh reservation before its metadata page is
activated. All guard/tail PN bytes and the entire mapping token are absorbed
into their future maps, leaving exactly the one page that mprotect promotes
and the original RW byte map needed by the actual commit tail. -/
theorem raw_meta_reserve_reframe
    {inflight : Nat} {base brkStart brk mb : BitVec 64} {liveCost peakCost : Nat}
    {st : MallocngSt}
    (hwf : MallocngWFInflight inflight base brkStart brk liveCost peakCost st)
    (hInflight : inflight ≤ 7) (hinit : st.ctx.initDone = 1#32)
    (hfree : st.freeMetas = []) (hbump : st.bumpMetas = [])
    (hpages : st.ctx.availMetaAreaCount = 0#64) (hdisabled : st.ctx.brk = -1#64)
    (hmb : mb ≠ 0#64) (halign : 4096 ∣ mb.toNat)
    (hfit : mb.toNat + 4096 * 2 ^ (st.ctx.metaAllocShift.toNat + 1) ≤ 2^48)
    (hdisj : ∀ r ∈ dynamicRootRegions st,
      DisjointRegions r.1 r.2 mb (4096 * 2 ^ (st.ctx.metaAllocShift.toNat + 1))) :
    let len := 4096 * 2 ^ (st.ctx.metaAllocShift.toNat + 1)
    let st' := rawMetaReserveState st mb
    ((mb ↦ₙ List.replicate len 0#8) ∗ memMapped mb len ∗
      ByteMap st.masterDom (OwnedRwByte st) st.byteVal ∗
      ProtNoneByteMap st.masterDom (OwnedProtNoneByte st) st.byteVal ∗
      MappedSet st.masterDom (OwnedMappedByte st)) ⊢
    ⌜MallocngWFInflight (inflight + 1) base brkStart brk liveCost peakCost st' ∧
      ((mb + 4096#64 + 24#64) ≠ 0#64 ∧
        4096 ≤ (mb + 4096#64 + 24#64).toNat ∧
        (mb + 4096#64 + 24#64).toNat % 8 = 0 ∧
        (mb + 4096#64 + 24#64).toNat + 40 ≤ 2^48 ∧
        (mb + 4096#64 + 24#64) ∉ st.reservedMetas) ∧
      (∀ g ∈ st.groups, ∀ a : BitVec 64,
        (InRegion g.metaPtr 40 a ∨ InRegion g.mem g.totalBytes a) →
          st'.byteVal a = st.byteVal a)⌝ ∗
    ((mb + 4096#64) ↦ₙ List.replicate 4096 0#8) ∗
    ByteMap st'.masterDom (OwnedRwByte st)
      (writeBytesToMap st.byteVal mb (List.replicate len 0#8)) ∗
    ProtNoneByteMap st'.masterDom (OwnedProtNoneByte st') st'.byteVal ∗
    MappedSet st'.masterDom (OwnedMappedByte st') := by
  dsimp only
  obtain ⟨hslot, hwf', hgroups, hpn, _, hrw, _, hmap⟩ :=
    slowPathC_trans hwf hInflight hinit hfree hbump hpages hdisabled mb hmb halign hfit hdisj
  change MallocngWFInflight (inflight + 1) _ _ _ _ _ (rawMetaReserveState st mb) at hwf'
  change (∀ g ∈ st.groups, ∀ a : BitVec 64,
    (InRegion g.metaPtr 40 a ∨ InRegion g.mem g.totalBytes a) →
      (rawMetaReserveState st mb).byteVal a = st.byteVal a) at hgroups
  change ((mb ↦ₙ List.replicate (4096 * 2 ^ (st.ctx.metaAllocShift.toNat + 1)) 0#8) ∗
    ProtNoneByteMap st.masterDom (OwnedProtNoneByte st) st.byteVal) =
    (((mb + 4096#64) ↦ₙ List.replicate 4096 0#8) ∗
      ProtNoneByteMap (rawMetaReserveState st mb).masterDom
        (OwnedProtNoneByte (rawMetaReserveState st mb)) (rawMetaReserveState st mb).byteVal) at hpn
  change ByteMap (rawMetaReserveState st mb).masterDom (OwnedRwByte st)
      (writeBytesToMap st.byteVal mb (List.replicate
        (4096 * 2 ^ (st.ctx.metaAllocShift.toNat + 1)) 0#8)) =
    ByteMap st.masterDom (OwnedRwByte st) st.byteVal at hrw
  change (memMapped mb (4096 * 2 ^ (st.ctx.metaAllocShift.toNat + 1)) ∗
    MappedSet st.masterDom (OwnedMappedByte st)) =
    MappedSet (rawMetaReserveState st mb).masterDom
      (OwnedMappedByte (rawMetaReserveState st mb)) at hmap
  apply Entails.pure_right ⟨hwf', hslot, hgroups⟩
  rw [hrw]
  have heq : ((mb ↦ₙ List.replicate (4096 * 2 ^ (st.ctx.metaAllocShift.toNat + 1)) 0#8) ∗
      memMapped mb (4096 * 2 ^ (st.ctx.metaAllocShift.toNat + 1)) ∗
      ByteMap st.masterDom (OwnedRwByte st) st.byteVal ∗
      ProtNoneByteMap st.masterDom (OwnedProtNoneByte st) st.byteVal ∗
      MappedSet st.masterDom (OwnedMappedByte st)) =
    (((mb ↦ₙ List.replicate (4096 * 2 ^ (st.ctx.metaAllocShift.toNat + 1)) 0#8) ∗
        ProtNoneByteMap st.masterDom (OwnedProtNoneByte st) st.byteVal) ∗
      (memMapped mb (4096 * 2 ^ (st.ctx.metaAllocShift.toNat + 1)) ∗
        MappedSet st.masterDom (OwnedMappedByte st)) ∗
      ByteMap st.masterDom (OwnedRwByte st) st.byteVal) := by ac_rfl
  rw [heq, hpn, hmap]
  sep_entail

end CaseStudies.AlloyRlp.Proofs.Raw
