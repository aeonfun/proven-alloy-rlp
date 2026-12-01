module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawSlotGroupCount

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
set_option Elab.async false

/-- Exact result of the real group-count selection, including its equality
to the unchanged allocator cost model and all later dispatch bounds. -/
def RawSlotCountResult [RlpRawPlaced] (s0 sf : State) (m useOld : BitVec 64)
    (sc cnt : Nat) : Prop :=
  1 ≤ cnt ∧ cnt ≤ 32 ∧ cnt * slotStride sc ≤ 1048575 ∧
  (sc ≤ 25 → cnt * slotStride sc + 20 ≤ 65536) ∧
  (sc ≤ 8 → ∃ j, j < 3 ∧ cnt = (smallCntTabBytes.getD (3 * sc + j) 0#8).toNat) ∧
  (cnt = 1 → 9 ≤ sc) ∧ cnt = Cost.cntRaw sc useOld.toNat ∧
  sf.sp = s0.sp ∧ sf.spAligned = s0.spAligned ∧ RawSlotPureStatePres s0 sf ∧
  sf.readReg64 .x19 = m ∧ sf.readReg64 .x2 = useOld ∧ sf.readReg64 .x4 = 4096#64 ∧
  sf.readReg64 .x20 = BitVec.ofNat 64 cnt ∧
  sf.readReg64 .x21 = BitVec.ofNat 64 sc ∧ sf.readReg64 .x23 = BitVec.ofNat 64 sc ∧
  sf.readReg64 .x22 = pageOf (rawAllocatorAddrs rawMpl).ctx ∧
  sf.readReg64 .x24 = BitVec.ofNat 64 (slotStride sc) ∧
  sf.readReg64 .x27 = BitVec.ofNat 64 (slotStride sc) ∧
  (∀ r, r ≠ .x0 → r ≠ .x1 → r ≠ .x2 → r ≠ .x3 → r ≠ .x4 → r ≠ .x19 → r ≠ .x20 →
    sf.readReg64 r = s0.readReg64 r)

/-- Count selection from the original owned core. The usage counter,
page size and table contents are read from actual ownership; all core,
runtime and readonly-table resources are recovered after both real loops. -/
theorem raw_slot_group_count_core [RlpRawPlaced] (s0 : State) (st : MallocngSt)
    (sc inflight liveCost peakCost : Nat) (γ : GhostName) (tp m : BitVec 64)
    (hsc : sc < 48) (hm : m ≠ 0#64)
    (hpc : s0.pc = rawPl26.base + allocSlotOff_after_meta) (hrun : s0.status = .Running)
    (hx0 : s0.readReg64 .x0 = m)
    (hx22 : s0.readReg64 .x22 = pageOf (rawAllocatorAddrs rawMpl).ctx)
    (hx21 : s0.readReg64 .x21 = BitVec.ofNat 64 sc)
    (hx23 : s0.readReg64 .x23 = BitVec.ofNat 64 sc)
    (hx24 : s0.readReg64 .x24 = BitVec.ofNat 64 (slotStride sc))
    (hx27 : s0.readReg64 .x27 = BitVec.ofNat 64 (slotStride sc))
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl s0.mem) :
    SepWP (rawPC26.rebase rawPl26.base (fun _ => none))
      (rawPl26.base + allocSlotOff_cnt_join) s0
      (MallocngCoreStInflightA inflight γ (rawAllocatorAddrs rawMpl)
        s0.brkStart s0.brk liveCost peakCost st ∗
       MallocngRuntime (rawAllocatorAddrs rawMpl) tp ∗ MallocngRoTablesA (rawAllocatorAddrs rawMpl))
      (sepPostState (fun sf => ∃ hUse : sc < st.ctx.usageByClass.length, ∃ cnt,
        RawSlotCountResult s0 sf m (st.ctx.usageByClass[sc]'hUse) sc cnt ∧
        alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl sf.mem)
        (fun sf => MallocngCoreStInflightA inflight γ (rawAllocatorAddrs rawMpl)
          s0.brkStart sf.brk liveCost peakCost st ∗
          MallocngRuntime (rawAllocatorAddrs rawMpl) tp ∗ MallocngRoTablesA (rawAllocatorAddrs rawMpl))) := by
  apply sepWP_coreSt_wf
  intro hwf
  let A := rawAllocatorAddrs rawMpl
  have hUse : sc < st.ctx.usageByClass.length := hwf.ctx_lens.2.1 ▸ hsc
  obtain ⟨CtxRest0, hctx0, _⟩ := ctx_split_fields A.ctx st.ctx
    hwf.ctx_lens.1 hwf.ctx_lens.2.1 hwf.ctx_lens.2.2.1 hwf.ctx_lens.2.2.2.1
  obtain ⟨UseRest, huse, _⟩ := words64_focus_set (A.ctx + 464#64)
    st.ctx.usageByClass sc hUse
  let CtxRest := ((A.ctx + 12#64) ↦₃₂ st.ctx.mmapCounter) ∗
    ((A.ctx + 80#64) ↦₆₄* st.ctx.active) ∗ UseRest ∗
    ((A.ctx + 848#64) ↦ₛ st.ctx.unmapSeq) ∗ ((A.ctx + 880#64) ↦ₛ st.ctx.bounces) ∗
    ((A.ctx + 912#64) ↦₈ st.ctx.seq) ∗ CtxRest0
  have hctx : (A.ctx ↦ₛ st.ctx.toBytes) =
      ((A.ctx + 464#64 + BitVec.ofNat 64 (8 * sc)) ↦₆₄ (st.ctx.usageByClass[sc]'hUse)) ∗
      CtxRest := by
    rw [hctx0, huse]
    dsimp only [CtxRest]
    ac_rfl
  let Frame := CtxRest ∗ ByteMap st.masterDom (OwnedRwByte st) st.byteVal ∗
    ProtNoneByteMap st.masterDom (OwnedProtNoneByte st) st.byteVal ∗
    MappedSet st.masterDom (OwnedMappedByte st) ∗ MallocngCoreFixedA γ A st ∗
    (A.libc + 3#64) ↦₈ 0#8 ∗ (∃∗ v : BitVec 32, (tp - 0xa4#64) ↦₃₂ v) ∗
    (A.sizeClasses ↦ᵣ sizeClassBytes) ∗
    (A.debruijnAlloc ↦ᵣ debruijn32Table) ∗ (A.debruijnFree ↦ᵣ debruijn32Table)
  have hpre :
      (MallocngCoreStInflightA inflight γ A s0.brkStart s0.brk liveCost peakCost st ∗
       MallocngRuntime A tp ∗ MallocngRoTablesA A) =
      ((A.libc + 48#64) ↦₆₄ 4096#64) ∗
      ((A.ctx + 464#64 + BitVec.ofNat 64 (8 * sc)) ↦₆₄ (st.ctx.usageByClass[sc]'hUse)) ∗
      (A.medCntTab ↦ᵣ medCntTabBytes) ∗ (A.smallCntTab ↦ᵣ smallCntTabBytes) ∗ Frame := by
    rw [coreSt_eq_parts hwf, hctx]
    unfold MallocngRuntime MallocngRoTablesA MallocngRoTablesAt Frame
    ac_rfl
  rw [hpre]
  refine raw_slot_seq_loaded hcl
    (raw_slot_group_count s0 m (st.ctx.usageByClass[sc]'hUse) sc Frame hsc hm
      hpc hrun hx0 hx22 hx21 hx23 hx24 hx27) ?_
  rintro sf Q hpcf hrunf ⟨cnt, hlo, hhi, hprod, h25, hsm, hc1, hraw, _, hsp, hal, hpsp,
    h19, h2, h4, h20, h21, h23, h22, h24, h27, hregs, rfl⟩ hclf
  refine SepWP.done hpcf hrunf ⟨⟨hUse, cnt,
    ⟨hlo, hhi, hprod, h25, hsm, hc1, hraw, hsp, hal, hpsp,
      h19, h2, h4, h20, h21, h23, h22, h24, h27, hregs⟩, hclf⟩, ?_⟩
  apply Entails.of_eq
  dsimp only
  rw [hpsp.1.2.1, hpre]

end CaseStudies.AlloyRlp.Proofs.Raw
