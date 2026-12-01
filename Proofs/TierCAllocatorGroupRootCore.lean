module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorGroupRootSeq
import VerifiedLibraries.Mallocng.Proofs.PlacedAllocGroupStage7

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib
open VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
set_option Elab.async false

/-- Context fields written by root-group sequence/bounce bookkeeping. -/
def tierCGroupBookkeepingSt (st : MallocngSt) (unmap bounces : List (BitVec 8))
    (seq : BitVec 8) : MallocngSt :=
  { st with ctx := { st.ctx with unmapSeq := unmap, bounces := bounces, seq := seq } }

/-- Updating only the real sequence/bounce fields preserves every concrete
heap invariant. The real pending metadata slot excludes uninitialized state. -/
theorem tierCGroupBookkeepingSt_wf
    {inflight : Nat} {base brkStart brk : BitVec 64} {liveCost peakCost : Nat} {st : MallocngSt}
    (hwf : MallocngWFInflight inflight base brkStart brk liveCost peakCost st)
    (hReserved : st.reservedMetas ≠ [])
    (unmap bounces : List (BitVec 8)) (seq : BitVec 8)
    (hUnmap : unmap.length = 32) (hBounces : bounces.length = 32)
    (hBound : ∀ b ∈ bounces, b.toNat ≤ 150) :
    MallocngWFInflight inflight base brkStart brk liveCost peakCost
      (tierCGroupBookkeepingSt st unmap bounces seq) := by
  have hInit : st.ctx.initDone ≠ 0#32 := by
    intro hz
    exact hReserved (hwf.initZero_wf hz).2.2.2.2.2.2.2.2.1
  exact { hwf with
    ctx_lens := ⟨hwf.ctx_lens.1, hwf.ctx_lens.2.1, hUnmap, hBounces,
      hwf.ctx_lens.2.2.2.2.1, hwf.ctx_lens.2.2.2.2.2⟩
    initZero_wf := fun hz => False.elim (hInit hz)
    bounces_wf := hBound }

/-- Sequence/bounce writes leave the exact allocator footprint and global
live/count/group resource accounting unchanged. -/
theorem tierCGroupBookkeepingSt_countIvs
    {b : MallocngBudget} {ivs : List (BitVec 64 × Nat)} {st : MallocngSt}
    (hi : MallocngCountIvsWF b ivs st)
    (unmap bounces : List (BitVec 8)) (seq : BitVec 8) :
    MallocngCountIvsWF b ivs (tierCGroupBookkeepingSt st unmap bounces seq) := hi

/-- Actual root-group bounce/sequence/usage blocks from +860 through +1024,
focused from and reassembled into the entire current concrete heap. Pending
metadata, groups/live accounting, root coverage, permissions and physical
capacity survive every reset/increment/usage case. No allocator premise. -/
theorem tierCAllocatorVm_group_root_core [RlpTierCHeapPlaced]
    (inflight sc : Nat) (γ : GhostName) (brkStart : BitVec 64) (liveCost peakCost : Nat)
    (st : MallocngSt) (s : State) (F : SepProp)
    (hwf : MallocngWFInflight inflight tierCEnframeStoreAddrs.base brkStart s.brk liveCost peakCost st)
    (hReserved : st.reservedMetas ≠ []) (hsc : sc < 48)
    (hpc : s.pc = tierCGroupBouncePl26.base + 860#64) (hrun : s.status = .Running)
    (h22 : s.readReg64 .x22 = Obj.pageOf tierCEnframeStoreAddrs.ctx)
    (h21 : s.readReg64 .x21 = BitVec.ofNat 64 sc) :
    SepWP (tierCGroupBouncePC26.rebase tierCGroupBouncePl26.base (fun _ => none))
      (tierCGroupBouncePl26.base + 1024#64) s
      (MallocngCoreStInflightA inflight γ tierCEnframeStoreAddrs brkStart s.brk liveCost peakCost st ∗ F)
      (fun sf Q => ∃ unmap bounces seq,
        let st1 := tierCGroupBookkeepingSt st unmap bounces seq
        unmap.length = 32 ∧ bounces.length = 32 ∧ (∀ b ∈ bounces, b.toNat ≤ 150) ∧
        sf.sp = s.sp ∧ sf.spAligned = s.spAligned ∧ PureStatePres s sf ∧
        sf.mem.perm = s.mem.perm ∧ sf.physMemAvail = s.physMemAvail ∧
        AllocSlotStPres sc st st1 ∧
        (∀ r, r ≠ .x1 → r ≠ .x2 → r ≠ .x3 → r ≠ .x5 → r ≠ .x7 → r ≠ .x8 → r ≠ .x9 →
          sf.readReg64 r = s.readReg64 r) ∧
        (38 < sc → sf.readReg64 .x5 = 0#64 ∧ sf.readReg64 .x7 = 1#64) ∧
        (31 < sc → sf.readReg64 .x2 = s.readReg64 .x2) ∧
        (Q ⊢ MallocngCoreStInflightA inflight γ tierCEnframeStoreAddrs brkStart sf.brk liveCost peakCost st1 ∗ F)) := by
  obtain ⟨hAct, hUse, hUnmap, hBnc, _⟩ := hwf.ctx_lens
  obtain ⟨ctxRest, hSplit, hFold⟩ := ctx_split_fields tierCEnframeStoreAddrs.ctx st.ctx hAct hUse hUnmap hBnc
  let tail := ((tierCEnframeStoreAddrs.ctx + 12#64) ↦₃₂ st.ctx.mmapCounter) ∗
    ((tierCEnframeStoreAddrs.ctx + 80#64) ↦₆₄* st.ctx.active) ∗ ctxRest ∗
    ByteMap st.masterDom (OwnedRwByte st) st.byteVal ∗
    ProtNoneByteMap st.masterDom (OwnedProtNoneByte st) st.byteVal ∗
    MappedSet st.masterDom (OwnedMappedByte st) ∗ MallocngCoreFixedA γ tierCEnframeStoreAddrs st ∗ F
  have hPre : (MallocngCoreStInflightA inflight γ tierCEnframeStoreAddrs brkStart s.brk liveCost peakCost st ∗ F) =
      (((tierCEnframeStoreAddrs.ctx + 848#64) ↦ₛ st.ctx.unmapSeq) ∗
       ((tierCEnframeStoreAddrs.ctx + 880#64) ↦ₛ st.ctx.bounces) ∗
       ((tierCEnframeStoreAddrs.ctx + 912#64) ↦₈ st.ctx.seq) ∗
       ((tierCEnframeStoreAddrs.ctx + 464#64) ↦₆₄* st.ctx.usageByClass) ∗ tail) := by
    rw [coreSt_eq_parts hwf, hSplit]; dsimp only [tail]; ac_rfl
  rw [hPre]
  refine SepWP.seq (tierCAllocatorVm_group_root_bounces s sc st.ctx.unmapSeq st.ctx.bounces st.ctx.seq
    (((tierCEnframeStoreAddrs.ctx + 464#64) ↦₆₄* st.ctx.usageByClass) ∗ tail)
    hsc hUnmap hBnc hwf.bounces_wf hpc hrun h22 h21) ?_
  rintro sm Qm hpcm hrunm ⟨bounces, hBnc', hBound, _, hspm, halm, hpermm, hphysm, hpspm, h1m, hrm, h39m, rfl⟩
  have hReorder : (((tierCEnframeStoreAddrs.ctx + 848#64) ↦ₛ st.ctx.unmapSeq) ∗
      ((tierCEnframeStoreAddrs.ctx + 880#64) ↦ₛ bounces) ∗
      ((tierCEnframeStoreAddrs.ctx + 912#64) ↦₈ st.ctx.seq) ∗
      ((tierCEnframeStoreAddrs.ctx + 464#64) ↦₆₄* st.ctx.usageByClass) ∗ tail) =
      (((tierCEnframeStoreAddrs.ctx + 464#64) ↦₆₄* st.ctx.usageByClass) ∗
       ((tierCEnframeStoreAddrs.ctx + 848#64) ↦ₛ st.ctx.unmapSeq) ∗
       ((tierCEnframeStoreAddrs.ctx + 912#64) ↦₈ st.ctx.seq) ∗
       (((tierCEnframeStoreAddrs.ctx + 880#64) ↦ₛ bounces) ∗ tail)) := by ac_rfl
  rw [hReorder]
  change sm.pc = tierCGroupSeqPl26.base + 988#64 at hpcm
  refine SepWP.mono (tierCAllocatorVm_group_root_seq_usage sm sc st.ctx.usageByClass st.ctx.unmapSeq st.ctx.seq
    (((tierCEnframeStoreAddrs.ctx + 880#64) ↦ₛ bounces) ∗ tail)
    hsc hUse hUnmap hpcm hrunm h1m
    ((hrm .x22 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h22)
    ((hrm .x21 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h21)) ?_
  rintro sf Qf _ _ ⟨unmap, seq, hUnmap', _, hspf, half, hpermf, hphysf, hpspf, hrf, h31f, rfl⟩
  let st1 := tierCGroupBookkeepingSt st unmap bounces seq
  have hbrkf : sf.brk = s.brk := hpspf.2.1.trans hpspm.2.1
  have hwff : MallocngWFInflight inflight tierCEnframeStoreAddrs.base brkStart sf.brk liveCost peakCost st1 :=
    hbrkf.symm ▸ tierCGroupBookkeepingSt_wf hwf hReserved unmap bounces seq hUnmap' hBnc' hBound
  refine ⟨unmap, bounces, seq, hUnmap', hBnc', hBound, hspf.trans hspm, half.trans halm,
    hpspm.trans hpspf, hpermf.trans hpermm, hphysf.trans hphysm,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ _ _ => rfl, Cost.GroupsGrpMono.refl _⟩,
    fun r r1 r2 r3 r5 r7 r8 r9 => (hrf r r1 r2 r3).trans (hrm r r1 r3 r5 r7 r8 r9),
    fun h39 => ⟨(hrf .x5 (by decide) (by decide) (by decide)).trans (h39m h39).1,
      (hrf .x7 (by decide) (by decide) (by decide)).trans (h39m h39).2⟩,
    fun h31 => (h31f h31).trans (hrm .x2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)), ?_⟩
  rw [coreSt_eq_parts hwff]
  simp only [sepConj_assoc]
  change _ ⊢ (tierCEnframeStoreAddrs.ctx ↦ₛ st1.ctx.toBytes) ∗
    ByteMap st.masterDom (OwnedRwByte st) st.byteVal ∗
    ProtNoneByteMap st.masterDom (OwnedProtNoneByte st) st.byteVal ∗
    MappedSet st.masterDom (OwnedMappedByte st) ∗ MallocngCoreFixedA γ tierCEnframeStoreAddrs st ∗ F
  have hFold' := hFold st.ctx.mmapCounter st.ctx.active st.ctx.usageByClass unmap bounces seq hAct hUse hUnmap' hBnc'
  change _ = (tierCEnframeStoreAddrs.ctx ↦ₛ st1.ctx.toBytes) at hFold'
  rw [← hFold']
  dsimp only [tail]; sep_entail

end CaseStudies.AlloyRlp.Proofs
