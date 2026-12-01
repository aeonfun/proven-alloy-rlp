module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorGroupCount
import VerifiedLibraries.Mallocng.Proofs.PlacedAllocGroupStage7

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib
open VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
set_option Elab.async false

/-- Real group-count selection from the current complete concrete heap, with
current usage and immutable tables obtained by ownership focus. The entire
heap/ghost model and caller ownership survive unchanged. -/
theorem tierCAllocatorVm_group_count_core [RlpTierCHeapPlaced]
    (s : State) (m useOld : BitVec 64) (sc : Nat) (Frame : SepProp)
    (inflight : Nat) (γ : GhostName) (brkStart : BitVec 64) (liveCost peakCost : Nat) (st : MallocngSt)
    (hwf : MallocngWFInflight inflight tierCEnframeStoreAddrs.base brkStart s.brk liveCost peakCost st)
    (hUse : ∀ hU : sc < st.ctx.usageByClass.length, st.ctx.usageByClass[sc]'hU = useOld)
    (hsc : sc < 48) (hmNe0 : m ≠ 0#64)
    (hpc : s.pc = tierCGroupSelectPl26.base + 664#64) (hrun : s.status = .Running)
    (hx0 : s.readReg64 .x0 = m)
    (hx22 : s.readReg64 .x22 = Obj.pageOf tierCEnframeStoreAddrs.ctx)
    (hx21 : s.readReg64 .x21 = BitVec.ofNat 64 sc)
    (hx23 : s.readReg64 .x23 = BitVec.ofNat 64 sc)
    (hx24 : s.readReg64 .x24 = BitVec.ofNat 64 (slotStride sc))
    (hx27 : s.readReg64 .x27 = BitVec.ofNat 64 (slotStride sc)) :
    SepWP (tierCGroupSelectPC26.rebase tierCGroupSelectPl26.base (fun _ => none)) (tierCGroupSelectPl26.base + 820#64) s
      (MallocngCoreStInflightA inflight γ tierCEnframeStoreAddrs brkStart s.brk liveCost peakCost st ∗
       MallocngRoTablesA tierCEnframeStoreAddrs ∗ ((tierCEnframeStoreAddrs.libc + 48#64) ↦₆₄ 4096#64) ∗ Frame)
      (fun sf P_f => ∃ cnt, 1 ≤ cnt ∧ cnt ≤ 32 ∧
        cnt * slotStride sc ≤ 1048575 ∧
        (sc ≤ 25 → cnt * slotStride sc + 20 ≤ 65536) ∧
        (sc ≤ 8 → ∃ j, j < 3 ∧ cnt = (smallCntTabBytes.getD (3 * sc + j) 0#8).toNat) ∧
        (cnt = 1 → 9 ≤ sc) ∧
        cnt = Cost.cntRaw sc useOld.toNat ∧
        sf.status = .Running ∧ sf.sp = s.sp ∧ sf.spAligned = s.spAligned ∧
        PureStatePres s sf ∧ sf.mem = s.mem ∧ sf.physMemAvail = s.physMemAvail ∧
        sf.readReg64 .x19 = m ∧ sf.readReg64 .x2 = useOld ∧ sf.readReg64 .x4 = 4096#64 ∧
        sf.readReg64 .x20 = BitVec.ofNat 64 cnt ∧
        sf.readReg64 .x21 = BitVec.ofNat 64 sc ∧ sf.readReg64 .x23 = BitVec.ofNat 64 sc ∧
        sf.readReg64 .x22 = Obj.pageOf tierCEnframeStoreAddrs.ctx ∧
        sf.readReg64 .x24 = BitVec.ofNat 64 (slotStride sc) ∧
        sf.readReg64 .x27 = BitVec.ofNat 64 (slotStride sc) ∧
        (∀ r, r ≠ .x0 → r ≠ .x1 → r ≠ .x2 → r ≠ .x3 → r ≠ .x4 → r ≠ .x19 → r ≠ .x20 →
          sf.readReg64 r = s.readReg64 r) ∧
        P_f = (MallocngCoreStInflightA inflight γ tierCEnframeStoreAddrs brkStart sf.brk liveCost peakCost st ∗
          MallocngRoTablesA tierCEnframeStoreAddrs ∗ ((tierCEnframeStoreAddrs.libc + 48#64) ↦₆₄ 4096#64) ∗ Frame))
      (fun _ => ⌜False⌝) := by
  have hU : sc < st.ctx.usageByClass.length := by rw [hwf.ctx_lens.2.1]; exact hsc
  obtain ⟨baseCtxRest, hSplit, _⟩ := ctx_split_fields tierCEnframeStoreAddrs.ctx st.ctx
    hwf.ctx_lens.1 hwf.ctx_lens.2.1 hwf.ctx_lens.2.2.1 hwf.ctx_lens.2.2.2.1
  obtain ⟨useRest, hUseSplit, _⟩ := words64_focus_set (tierCEnframeStoreAddrs.ctx + 464#64) st.ctx.usageByClass sc hU
  let restCtx := ((tierCEnframeStoreAddrs.ctx + 12#64) ↦₃₂ st.ctx.mmapCounter) ∗
    ((tierCEnframeStoreAddrs.ctx + 80#64) ↦₆₄* st.ctx.active) ∗ useRest ∗
    ((tierCEnframeStoreAddrs.ctx + 848#64) ↦ₛ st.ctx.unmapSeq) ∗
    ((tierCEnframeStoreAddrs.ctx + 880#64) ↦ₛ st.ctx.bounces) ∗
    ((tierCEnframeStoreAddrs.ctx + 912#64) ↦₈ st.ctx.seq) ∗ baseCtxRest
  have hCtx : (tierCEnframeStoreAddrs.ctx ↦ₛ st.ctx.toBytes) =
      (((tierCEnframeStoreAddrs.ctx + 464#64 + BitVec.ofNat 64 (8 * sc)) ↦₆₄ useOld) ∗ restCtx) := by
    rw [hSplit, hUseSplit, hUse hU]; dsimp only [restCtx]; ac_rfl
  let other := (tierCEnframeStoreAddrs.sizeClasses ↦ᵣ mallocngSizeClassBytes) ∗
    (tierCEnframeStoreAddrs.debruijnAlloc ↦ᵣ mallocngDebruijn32Table) ∗
    (tierCEnframeStoreAddrs.debruijnFree ↦ᵣ mallocngDebruijn32Table)
  have hRo : MallocngRoTablesA tierCEnframeStoreAddrs =
      ((tierCEnframeStoreAddrs.medCntTab ↦ᵣ medCntTabBytes) ∗
       (tierCEnframeStoreAddrs.smallCntTab ↦ᵣ smallCntTabBytes) ∗ other) := by
    dsimp only [MallocngRoTablesA, MallocngRoTablesAt, other]; ac_rfl
  let tail := restCtx ∗ ByteMap st.masterDom (OwnedRwByte st) st.byteVal ∗
    ProtNoneByteMap st.masterDom (OwnedProtNoneByte st) st.byteVal ∗
    MappedSet st.masterDom (OwnedMappedByte st) ∗ MallocngCoreFixedA γ tierCEnframeStoreAddrs st ∗ other ∗ Frame
  have hPre : (MallocngCoreStInflightA inflight γ tierCEnframeStoreAddrs brkStart s.brk liveCost peakCost st ∗
      MallocngRoTablesA tierCEnframeStoreAddrs ∗ ((tierCEnframeStoreAddrs.libc + 48#64) ↦₆₄ 4096#64) ∗ Frame) =
      (((tierCEnframeStoreAddrs.libc + 48#64) ↦₆₄ 4096#64) ∗
        ((tierCEnframeStoreAddrs.ctx + 464#64 + BitVec.ofNat 64 (8 * sc)) ↦₆₄ useOld) ∗
        (tierCEnframeStoreAddrs.medCntTab ↦ᵣ medCntTabBytes) ∗
        (tierCEnframeStoreAddrs.smallCntTab ↦ᵣ smallCntTabBytes) ∗ tail) := by
    rw [coreSt_eq_parts hwf, hCtx, hRo]; dsimp only [tail]; ac_rfl
  rw [hPre]
  refine SepWP.mono (tierCAllocatorVm_group_count s m useOld sc tail hsc hmNe0 hpc hrun
    hx0 hx22 hx21 hx23 hx24 hx27) ?_
  rintro sf Qf _ _ ⟨cnt, hlo, hhi, hprod, h25, hsm, hc1, hraw,
    hrunf, hspf, half, hpspf, hmemf, hphysf, h19f, h2f, h4f, h20f, h21f, h23f, h22f, h24f, h27f, hr, hQf⟩
  refine ⟨cnt, hlo, hhi, hprod, h25, hsm, hc1, hraw,
    hrunf, hspf, half, hpspf, hmemf, hphysf, h19f, h2f, h4f, h20f, h21f, h23f, h22f, h24f, h27f, hr, ?_⟩
  rw [hpspf.2.1]
  exact hQf.trans hPre.symm

end CaseStudies.AlloyRlp.Proofs
