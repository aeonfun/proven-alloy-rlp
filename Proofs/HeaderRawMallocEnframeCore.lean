module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawMallocEnframeStores

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
set_option Elab.async false

/-! Concrete Tier C enframe execution, ghost-token allocation, live user
block, and exact allocator budget/core reseal through the actual RET.
All hypotheses are internal caller obligations supplied by malloc paths. -/

def rawMallocSuccessBody [RlpRawPlaced] (γ : GhostName)
    (tp brkStart : BitVec 64) (bud : MallocngBudget) (ivs0 : List (BitVec 64 × Nat))
    (req : Nat) (s0 sf : State) : SepProp :=
  let bf := mallocngAllocBudget true req bud
  stackFrame s0 704 ∗
  ∃∗ p : BitVec 64, ∃∗ bs : List (BitVec 8), ∃∗ st' : MallocngSt,
    ⌜sf.readReg64 .x0 = p ∧ sf.tpidrEl0 = tp ∧ sf.brkStart = brkStart ∧
     MallocngBlockWf p req ∧ bs.length = req ∧
     MallocngNoOrphanMappings ivs0 (dynamicRootRegions st') s0.mem sf.mem ∧
     MallocngCountIvsWF bf (dynamicRootRegions st') st' ∧
     ∃ g' ∈ st'.groups, ∃ idx : Nat, ∃ hIdx : idx < g'.slots.length,
       g'.slots[idx]'hIdx = .liveUser p req (max req VerifiedLibraries.Mallocng.MallocngMinBlockCost) ∧
       p.toNat - (g'.slotStart idx).toNat ≤ 255 * 16 ∧
       (g'.isMmapped = true → bs = List.replicate req 0#8) ∧
       (24 ≤ g'.sc ∧ g'.sc ≤ 26 → nominalSlotCap 23 < req) ∧
       (g'.sc = 24 → nominalSlotCap 23 < max req VerifiedLibraries.Mallocng.MallocngMinBlockCost) ∧
       (g'.sc = 63 → g'.maplen * 4096 ≤ req + 4115)⌝ ∗
    MallocngRoTablesA (rawAllocatorAddrs rawMpl) ∗
    MallocngCoreStA γ (rawAllocatorAddrs rawMpl) brkStart sf.brk bf.liveCost bf.peakCost st' ∗
    MallocngRuntime (rawAllocatorAddrs rawMpl) tp ∗
    (p ↦ₛ bs) ∗
    MallocngBlockTokenK γ p req 0

theorem raw_malloc_enframe_finish [RlpRawPlaced] {framePtr : BitVec 64} {phys : Nat}
    {γ : GhostName} {tp brkStart : BitVec 64} {bud : MallocngBudget} {ivs0 : List (BitVec 64 × Nat)}
    {req idx off : Nat} {st0 st1 : MallocngSt} {g : GroupDesc} {s0 s : State}
    {oom : State → SepProp}
    (hCount0 : MallocngCountIvsWF bud ivs0 st0)
    (hCnt1 : totalLiveCount st1 = totalLiveCount st0)
    (hMetaLe1 : st1.metaAreas.length ≤ 1 + (88 + 8 * (mallocngAllocBudget true req bud).peakCount) / 101)
    (hGrp1 : Cost.GroupsGrpBound ((mallocngAllocBudget true req bud).peakCount + 6) st1.groups)
    (hNoOrph1 : MallocngNoOrphanMappings ivs0 (dynamicRootRegions st1) s0.mem s.mem)
    (hwf1 : MallocngWFInflight 1 (rawAllocatorAddrs rawMpl).base brkStart s.brk bud.liveCost bud.peakCost st1)
    (hNoRes : st1.reservedMetas = [])
    (hg : g ∈ st1.groups) (hIdx : idx < g.slots.length) (hClaimed : g.slots[idx]'hIdx = .claimed)
    (hReqMax : req ≤ MallocngMaxAllocSize)
    (hFit0 : req + 4 ≤ g.stride) (hOff255 : off ≤ 255) (hFit : 16 * off + req ≤ g.stride - 4)
    (hSc2 : 2 ≤ g.sc ∧ g.sc < 48 → nominalSlotCap (g.sc - 2) < max req 16)
    (hSc24 : g.sc = 24 → nominalSlotCap 23 < req)
    (hSc24M : g.sc = 24 → nominalSlotCap 23 < max req VerifiedLibraries.Mallocng.MallocngMinBlockCost)
    (hSc63 : g.sc = 63 → g.maplen * 4096 ≤ max req VerifiedLibraries.Mallocng.MallocngMinBlockCost + 8195)
    (hSc63_4115 : g.sc = 63 → g.maplen * 4096 ≤ req + 4115)
    (hZeroMm : g.isMmapped = true → ∀ a : BitVec 64, InRegion (g.slotStart idx) g.stride a → st1.byteVal a = 0#8)
    (htp0 : s0.tpidrEl0 = tp) (hbrkS0 : s0.brkStart = brkStart)
    (hpc : s.pc = rawPl27.base + 964#64) (hrun : s.status = .Running)
    (hsp : s.sp = s0.sp - 80#64) (hsp_align : s0.sp &&& 15#64 = 0#64)
    (hProc : MallocngProcPreserved s0 s) (hcsHi : RawMallocEnframePreserved s0 s framePtr phys)
    (hx0 : s.readReg64 (.gpr 0#5) = g.slotStart idx)
    (hx1 : s.readReg64 (.gpr 1#5) = BitVec.ofNat 64 off)
    (hx2 : s.readReg64 (.gpr 2#5) = g.storage)
    (hx4 : s.readReg64 (.gpr 4#5) = 0#64)
    (hx6 : s.readReg64 (.gpr 6#5) = g.slotEnd idx)
    (hx20 : s.readReg64 (.gpr 20#5) = BitVec.ofNat 64 req)
    (hx22 : s.readReg64 (.gpr 22#5) = g.metaPtr)
    (hx23 : s.readReg64 (.gpr 23#5) = BitVec.ofNat 64 idx) :
    SepWP (rawPC27.rebase rawPl27.base (fun _ => none)) (s0.readReg64 (.gpr 30#5)) s
      (MallocImplSavedRegs s0 (s0.sp - 80#64) ∗ stackFrameAt (s0.sp - 80#64) 624 ∗
       MallocngRoTablesA (rawAllocatorAddrs rawMpl) ∗
       MallocngCoreStInflightA 1 γ (rawAllocatorAddrs rawMpl) brkStart s.brk bud.liveCost bud.peakCost st1 ∗
       MallocngRuntime (rawAllocatorAddrs rawMpl) tp)
      (fun sf P_f =>
        sf.sp = s0.sp ∧ sf.brk = s.brk ∧ sf.mem.perm = s.mem.perm ∧
        MallocngProcPreserved s0 sf ∧ CalleeSavedPreserved s0 sf ∧ sf.physMemAvail = s.physMemAvail ∧
        (P_f ⊢ rawMallocSuccessBody γ tp brkStart bud ivs0 req s0 sf))
      oom := by
  have hgw := hwf1.groups_wf g hg
  have hTot48 : g.mem.toNat + g.totalBytes ≤ 2 ^ 48 := hgw.2.2.2.2.2.2.1
  obtain ⟨hStrPos, _⟩ := group_stride_pos_and_align hgw
  obtain ⟨hIdxCnt, _, hStartNat, _, hEndNat, hEndLe, h48G, _, _⟩ := group_slot_bounds hgw hIdx
  have hIdx31 : idx ≤ 31 := by have := hgw.2.1; dsimp [GroupDesc.cnt] at hIdxCnt; omega
  have h2_48 : (2 : Nat) ^ 48 < 2 ^ 64 := by omega
  let start := g.slotStart idx
  let p := start + BitVec.ofNat 64 (16 * off)
  let slotBs := readBytesFromMap st1.byteVal (start - 4#64) g.stride
  let totOff16 := (p.toNat - g.storage.toNat) / 16
  let res := (g.slotEnd idx).toNat - (p.toNat + req)
  have hStartEq : start.toNat = g.mem.toNat + 16 + idx * g.stride := hStartNat
  have hSM : (idx + 1) * g.stride = idx * g.stride + g.stride := Nat.succ_mul idx g.stride
  have hFit4 : 16 * off + 4 ≤ g.stride :=
    Nat.le_trans (Nat.add_le_add_right (Nat.le_trans (Nat.le_add_right _ req) hFit) 4)
      (Nat.le_of_eq (Nat.sub_add_cancel (Nat.le_trans (Nat.le_add_left 4 req) hFit0)))
  have hPNat : p.toNat = start.toNat + 16 * off := bv64_add_toNat (by omega)
  have hResEq : res = g.stride - 4 - (16 * off + req) := by dsimp only [res]; omega
  obtain ⟨hBs1L, hBs2L, hBs3L, hNewL, hBs3Idx, hB0, hBP4, hBP3, hBP2, hBR1, hBR5, hZeroU⟩ :=
    enframe_slotBytes_props hgw hIdx hClaimed hOff255 hFit hZeroMm
  obtain ⟨hBlkWf, hFresh, hPOffLe, hSc24_26, hwf2, hg'Mem, hCntEq, hDynEq, hExtSlot, hAbsSlot, hPnEq, hMpEq⟩ :=
    enframeClaimed_absorb (b := bud) hwf1 hg hIdx hClaimed hReqMax hOff255 hFit hSc2 hSc24 hSc63
      hNewL hB0 hBP4 hBP3 hBP2 hBR1 hBR5
  obtain ⟨hSlackLt, _, _, _, _, _, hOffProps⟩ := enframe_bv_props hgw hIdx hFit0 hSc63
  have hResLt : res < 1048576 :=
    Nat.lt_of_le_of_lt (by rw [hResEq]; exact Nat.sub_le_sub_left (Nat.le_add_left _ _) _) hSlackLt
  obtain ⟨hOffSE, _, hPS4, _, _, _, hSub32, _, hNegAddr, hSle4, _, _, hR5Or⟩ := hOffProps off hOff255 hFit
  have hExtMeta := meta_and_slot_extract hwf1 hNoRes hg hIdx hClaimed
  let liveMap' : MallocngLiveMap := st1.liveMap.insert p req 0
  let newSlotBs := ByteSlice.write8 (enframeB3 (enframeB2 (enframeB1 slotBs off) off idx totOff16) off req g.stride res)
    (16 * off + 1) (BitVec.ofNat 8 ((min res 5 <<< 5) ||| idx))
  let val' := writeBytesToMap st1.byteVal (start - 4#64) newSlotBs
  let rwTail := ByteMap st1.masterDom
    (fun a => (OwnedRwByte st1 a ∧ ¬ InRegion (start - 4#64) g.stride a) ∧ ¬ InRegion g.metaPtr 40 a) st1.byteVal
  let coreStatic := ((rawAllocatorAddrs rawMpl).ctx ↦ₛ st1.ctx.toBytes) ∗ ((rawAllocatorAddrs rawMpl).lock ↦₃₂ 0#32) ∗ ((rawAllocatorAddrs rawMpl).replaced ↦₃₂ 0#32) ∗
    ((rawAllocatorAddrs rawMpl).aaReplaced ↦₃₂ 0#32) ∗ (((rawAllocatorAddrs rawMpl).libc + 8#64) ↦₆₄ st1.auxvPtr) ∗ MallocngAuxvState γ st1.auxvPtr st1.auxvSnap ∗
    ProtNoneByteMap st1.masterDom (OwnedProtNoneByte st1) st1.byteVal ∗ MappedSet st1.masterDom (OwnedMappedByte st1)
  let envTail := stackFrameAt (s0.sp - 80#64) 624 ∗ MallocngRoTablesA (rawAllocatorAddrs rawMpl) ∗ MallocngRuntime (rawAllocatorAddrs rawMpl) tp ∗
    MallocngBlockTokenK γ p req 0 ∗ MallocngLiveAuth γ liveMap' ∗ coreStatic ∗ rwTail
  dsimp only [MallocngCoreStInflightA]
  rw [hExtSlot, hExtMeta]
  wp_conv_pre => simp only [hwf1, pure_true, emp_sepConj]
  refine sepWP_bupd_focus (mallocngBlockK_alloc_bupd γ st1.liveMap p req 0 hBlkWf hFresh) (h := ?_)
  have hPre1 : ((MallocngLiveAuth γ liveMap' ∗ MallocngBlockTokenK γ p req 0) ∗
      MallocImplSavedRegs s0 (s0.sp - 80#64) ∗ stackFrameAt (s0.sp - 80#64) 624 ∗ MallocngRoTablesA (rawAllocatorAddrs rawMpl) ∗
      ((rawAllocatorAddrs rawMpl).ctx ↦ₛ st1.ctx.toBytes) ∗ ((rawAllocatorAddrs rawMpl).lock ↦₃₂ 0#32) ∗ ((rawAllocatorAddrs rawMpl).replaced ↦₃₂ 0#32) ∗
      ((rawAllocatorAddrs rawMpl).aaReplaced ↦₃₂ 0#32) ∗ (((rawAllocatorAddrs rawMpl).libc + 8#64) ↦₆₄ st1.auxvPtr) ∗ MallocngAuxvState γ st1.auxvPtr st1.auxvSnap ∗
      ((start - 4#64) ↦ₛ slotBs) ∗ (g.metaPtr ↦ₛ g.metaBytes) ∗ rwTail ∗
      ProtNoneByteMap st1.masterDom (OwnedProtNoneByte st1) st1.byteVal ∗
      MappedSet st1.masterDom (OwnedMappedByte st1) ∗ MallocngRuntime (rawAllocatorAddrs rawMpl) tp) =
      (((start - 4#64) ↦ₛ slotBs) ∗ (g.metaPtr ↦ₛ g.metaBytes) ∗
        (MallocImplSavedRegs s0 (s0.sp - 80#64) ∗ envTail)) := by
    dsimp only [envTail, coreStatic]
    generalize MallocngBlockTokenK γ p req 0 = tok, (MallocngLiveAuth γ liveMap') = gm,
      ((start - 4#64) ↦ₛ slotBs) = sA, (g.metaPtr ↦ₛ g.metaBytes) = mA, rwTail = rT,
      MallocImplSavedRegs s0 (s0.sp - 80#64) = svA, stackFrameAt (s0.sp - 80#64) 624 = sfA,
      MallocngRoTablesA (rawAllocatorAddrs rawMpl) = roA, MallocngRuntime (rawAllocatorAddrs rawMpl) tp = rtA,
      ((rawAllocatorAddrs rawMpl).ctx ↦ₛ st1.ctx.toBytes) = cA, ((rawAllocatorAddrs rawMpl).lock ↦₃₂ 0#32) = lkA,
      ((rawAllocatorAddrs rawMpl).replaced ↦₃₂ 0#32) = rpA, ((rawAllocatorAddrs rawMpl).aaReplaced ↦₃₂ 0#32) = aaA,
      (((rawAllocatorAddrs rawMpl).libc + 8#64) ↦₆₄ st1.auxvPtr) = lbA, MallocngAuxvState γ st1.auxvPtr st1.auxvSnap = axA,
      ProtNoneByteMap st1.masterDom (OwnedProtNoneByte st1) st1.byteVal = pnA,
      MappedSet st1.masterDom (OwnedMappedByte st1) = mpA
    ac_rfl
  rw [hPre1]
  refine SepWP.seq_entails_emp
    (raw_malloc_enframe_step1 hFit0 hFit hOff255 (readBytesFromMap_length ..) (by simp [GroupDesc.metaBytes])
      (by rw [(metaBytes_ops g 0 0#32 .claimed).1]; rfl) hOffSE hpc hrun hsp hProc hcsHi
      hx0 hx1 hx2 hx4 hx6 hx20 hx22 hx23) ?_
  rintro s1 hpc1 hrun1 ⟨hsp1, hbrk1, hperm1, hProc1, hcs1, hx0_1, hx2_1, hx4_1, hx6_1, hx20_1, hx23_1⟩
  have hPre2 : (((start - 4#64) ↦ₛ enframeB1 slotBs off) ∗ (g.metaPtr ↦ₛ g.metaBytes) ∗
      (MallocImplSavedRegs s0 (s0.sp - 80#64) ∗ envTail)) =
      (((start - 4#64) ↦ₛ enframeB1 slotBs off) ∗
        (MallocImplSavedRegs s0 (s0.sp - 80#64) ∗ (g.metaPtr ↦ₛ g.metaBytes) ∗ envTail)) := by
    generalize ((start - 4#64) ↦ₛ enframeB1 slotBs off) = sA, (g.metaPtr ↦ₛ g.metaBytes) = mA,
      MallocImplSavedRegs s0 (s0.sp - 80#64) = svA, envTail = eT
    ac_rfl
  rw [hPre2]
  refine SepWP.seq_entails_emp
    (raw_malloc_enframe_step2 hFit0 hFit hIdx31 hResEq hResLt hBs1L hBs2L hBs3L hBs3Idx
      hPS4 hSub32 hNegAddr hSle4 hpc1 hrun1 hProc1 hcs1 hx0_1 hx2_1 hx4_1 hx6_1 hx20_1 hx23_1) ?_
  rintro s2 hpc2 hrun2 ⟨hsp2, hbrk2, hperm2, hProc2, hcs2, hx0_2, hx1_2, hx4_2⟩
  have hPre3 : (((start - 4#64) ↦ₛ enframeB3 (enframeB2 (enframeB1 slotBs off) off idx totOff16) off req g.stride res) ∗
      (MallocImplSavedRegs s0 (s0.sp - 80#64) ∗ (g.metaPtr ↦ₛ g.metaBytes) ∗ envTail)) =
      (MallocImplSavedRegs s0 (s0.sp - 80#64) ∗
        ((start - 4#64) ↦ₛ enframeB3 (enframeB2 (enframeB1 slotBs off) off idx totOff16) off req g.stride res) ∗
        ((g.metaPtr ↦ₛ g.metaBytes) ∗ envTail)) := by
    generalize ((start - 4#64) ↦ₛ enframeB3 (enframeB2 (enframeB1 slotBs off) off idx totOff16) off req g.stride res) = sA,
      (g.metaPtr ↦ₛ g.metaBytes) = mA, MallocImplSavedRegs s0 (s0.sp - 80#64) = svA, envTail = eT
    ac_rfl
  rw [hPre3]
  refine SepWP.mono
    (raw_malloc_enframe_return hFit4 hIdx31 hBs3L hR5Or hpc2 hrun2 (hsp2.trans hsp1) hsp_align
      hProc2 hcs2 hx0_2 hx1_2 hx4_2) ?_
  rintro sf P_f _ _ ⟨hsf_sp, hsf_brk, hsf_perm, hsf_proc, hsf_cs, hsf_phys, hsf_x0, hPf⟩
  have hBrkEq : sf.brk = s.brk := hsf_brk.trans (hbrk2.trans hbrk1)
  have hPermEq : sf.mem.perm = s.mem.perm := hsf_perm.trans (hperm2.trans hperm1)
  refine ⟨hsf_sp, hBrkEq, hPermEq, hsf_proc, hsf_cs, hsf_phys.trans (hcs2.2.2.trans hcsHi.2.2.symm), Entails.trans hPf ?_⟩
  let effCost := max req VerifiedLibraries.Mallocng.MallocngMinBlockCost
  let st2 := mkReplaceSlotSt st1 g idx g.availMask (.liveUser p req effCost) val' liveMap'
  let g' := mkReplaceSlotGroup g idx g.availMask (.liveUser p req effCost)
  let bf := mallocngAllocBudget true req bud
  have hReasm : (MallocImplSavedRegs s0 (s0.sp - 80#64) ∗ ((start - 4#64) ↦ₛ newSlotBs) ∗
      ((g.metaPtr ↦ₛ g.metaBytes) ∗ envTail)) =
      ((MallocImplSavedRegs s0 (s0.sp - 80#64) ∗ stackFrameAt (s0.sp - 80#64) 624) ∗
       (MallocngRoTablesA (rawAllocatorAddrs rawMpl) ∗
        (MallocngLiveAuth γ st2.liveMap ∗ ((rawAllocatorAddrs rawMpl).ctx ↦ₛ st2.ctx.toBytes) ∗ ((rawAllocatorAddrs rawMpl).lock ↦₃₂ 0#32) ∗
         ((rawAllocatorAddrs rawMpl).replaced ↦₃₂ 0#32) ∗ ((rawAllocatorAddrs rawMpl).aaReplaced ↦₃₂ 0#32) ∗ (((rawAllocatorAddrs rawMpl).libc + 8#64) ↦₆₄ st2.auxvPtr) ∗
         MallocngAuxvState γ st2.auxvPtr st2.auxvSnap ∗ ByteMap st2.masterDom (OwnedRwByte st2) st2.byteVal ∗
         ProtNoneByteMap st2.masterDom (OwnedProtNoneByte st2) st2.byteVal ∗
         MappedSet st2.masterDom (OwnedMappedByte st2)) ∗
        MallocngRuntime (rawAllocatorAddrs rawMpl) tp ∗ (p ↦ₛ readBytesFromMap val' p req) ∗ MallocngBlockTokenK γ p req 0)) := by
    have hM1 : ((start - 4#64) ↦ₛ newSlotBs) ∗ ((g.metaPtr ↦ₛ g.metaBytes) ∗ rwTail) =
        (p ↦ₛ readBytesFromMap val' p req) ∗ ByteMap st2.masterDom (OwnedRwByte st2) st2.byteVal := by
      dsimp only [rwTail]; rw [← hExtMeta]; exact hAbsSlot
    have hLAdj : (MallocImplSavedRegs s0 (s0.sp - 80#64) ∗ ((start - 4#64) ↦ₛ newSlotBs) ∗
        ((g.metaPtr ↦ₛ g.metaBytes) ∗ envTail)) =
        (((start - 4#64) ↦ₛ newSlotBs) ∗ ((g.metaPtr ↦ₛ g.metaBytes) ∗ rwTail)) ∗
        (MallocImplSavedRegs s0 (s0.sp - 80#64) ∗ stackFrameAt (s0.sp - 80#64) 624 ∗
         MallocngRoTablesA (rawAllocatorAddrs rawMpl) ∗ MallocngRuntime (rawAllocatorAddrs rawMpl) tp ∗
         MallocngBlockTokenK γ p req 0 ∗ MallocngLiveAuth γ liveMap' ∗ coreStatic) := by
      dsimp only [envTail]
      generalize MallocImplSavedRegs s0 (s0.sp - 80#64) = svA, ((start - 4#64) ↦ₛ newSlotBs) = nA,
        (g.metaPtr ↦ₛ g.metaBytes) = mA, stackFrameAt (s0.sp - 80#64) 624 = sfA,
        MallocngRoTablesA (rawAllocatorAddrs rawMpl) = roA, MallocngRuntime (rawAllocatorAddrs rawMpl) tp = rtA,
        MallocngBlockTokenK γ p req 0 = tok, MallocngLiveAuth γ liveMap' = gm, coreStatic = cS, rwTail = rT
      ac_rfl
    have hSt2F : st2.liveMap = liveMap' ∧ st2.ctx = st1.ctx ∧ st2.auxvPtr = st1.auxvPtr ∧ st2.auxvSnap = st1.auxvSnap := ⟨rfl, rfl, rfl, rfl⟩
    rw [hLAdj, hM1]; dsimp only [coreStatic]
    rw [hPnEq, hMpEq, hSt2F.1, hSt2F.2.1, hSt2F.2.2.1, hSt2F.2.2.2]
    generalize (p ↦ₛ readBytesFromMap val' p req) = uA,
      ByteMap st2.masterDom (OwnedRwByte st2) st2.byteVal = rw2A,
      (MallocngLiveAuth γ liveMap') = gm, MallocngBlockTokenK γ p req 0 = tok,
      MallocImplSavedRegs s0 (s0.sp - 80#64) = svA, stackFrameAt (s0.sp - 80#64) 624 = sfA,
      MallocngRoTablesA (rawAllocatorAddrs rawMpl) = roA, MallocngRuntime (rawAllocatorAddrs rawMpl) tp = rtA,
      ((rawAllocatorAddrs rawMpl).ctx ↦ₛ st1.ctx.toBytes) = cA, ((rawAllocatorAddrs rawMpl).lock ↦₃₂ 0#32) = lkA,
      ((rawAllocatorAddrs rawMpl).replaced ↦₃₂ 0#32) = rpA, ((rawAllocatorAddrs rawMpl).aaReplaced ↦₃₂ 0#32) = aaA,
      (((rawAllocatorAddrs rawMpl).libc + 8#64) ↦₆₄ st1.auxvPtr) = lbA, MallocngAuxvState γ st1.auxvPtr st1.auxvSnap = axA,
      ProtNoneByteMap st2.masterDom (OwnedProtNoneByte st2) st2.byteVal = pnA,
      MappedSet st2.masterDom (OwnedMappedByte st2) = mpA
    ac_rfl
  change _ ⊢ rawMallocSuccessBody γ tp brkStart bud ivs0 req s0 sf
  rw [hReasm]; unfold rawMallocSuccessBody
  refine sepConj_mono (savedRegs_entails_stackFrame s0) ?_
  refine Entails.trans ?_ (Entails.sepExists_intro p)
  refine Entails.trans ?_ (Entails.sepExists_intro (readBytesFromMap val' p req))
  refine Entails.trans ?_ (Entails.sepExists_intro st2)
  have hNoOrph2 : MallocngNoOrphanMappings ivs0 (dynamicRootRegions st2) s0.mem sf.mem :=
    mallocngNoOrphanMappings_congr_perm rfl hDynEq rfl hPermEq hNoOrph1
  have hCountIvs2 : MallocngCountIvsWF bf (dynamicRootRegions st2) st2 :=
    mallocngCountIvsWF_after_alloc hCount0 (hCntEq.trans (congrArg (· + 1) hCnt1)) hMetaLe1 hwf2
      (by exact hGrp1.map_ite g.metaPtr fun hm hs => hGrp1 g hg hm hs)
  have hPure : sf.readReg64 .x0 = p ∧ sf.tpidrEl0 = tp ∧ sf.brkStart = brkStart ∧
      MallocngBlockWf p req ∧ (readBytesFromMap val' p req).length = req ∧
      MallocngNoOrphanMappings ivs0 (dynamicRootRegions st2) s0.mem sf.mem ∧
      MallocngCountIvsWF bf (dynamicRootRegions st2) st2 ∧
      ∃ g' ∈ st2.groups, ∃ idx' : Nat, ∃ hIdx' : idx' < g'.slots.length,
        g'.slots[idx']'hIdx' = .liveUser p req effCost ∧
        p.toNat - (g'.slotStart idx').toNat ≤ 255 * 16 ∧
        (g'.isMmapped = true → readBytesFromMap val' p req = List.replicate req 0#8) ∧
        (24 ≤ g'.sc ∧ g'.sc ≤ 26 → nominalSlotCap 23 < req) ∧
        (g'.sc = 24 → nominalSlotCap 23 < effCost) ∧
        (g'.sc = 63 → g'.maplen * 4096 ≤ req + 4115) :=
    ⟨hsf_x0, hsf_proc.2.2.1.trans htp0, hsf_proc.2.2.2.1.trans hbrkS0, hBlkWf,
      readBytesFromMap_length .., hNoOrph2, hCountIvs2, g', hg'Mem, idx,
      by simpa [g', mkReplaceSlotGroup] using hIdx,
      by simp [g', mkReplaceSlotGroup], hPOffLe, hZeroU, hSc24_26, hSc24M,
      by simpa [g', mkReplaceSlotGroup] using hSc63_4115⟩
  have hCoreEq : MallocngCoreStA γ (rawAllocatorAddrs rawMpl) brkStart sf.brk bf.liveCost bf.peakCost st2 =
      (MallocngLiveAuth γ st2.liveMap ∗ ((rawAllocatorAddrs rawMpl).ctx ↦ₛ st2.ctx.toBytes) ∗ ((rawAllocatorAddrs rawMpl).lock ↦₃₂ 0#32) ∗
       ((rawAllocatorAddrs rawMpl).replaced ↦₃₂ 0#32) ∗ ((rawAllocatorAddrs rawMpl).aaReplaced ↦₃₂ 0#32) ∗ (((rawAllocatorAddrs rawMpl).libc + 8#64) ↦₆₄ st2.auxvPtr) ∗
       MallocngAuxvState γ st2.auxvPtr st2.auxvSnap ∗ ByteMap st2.masterDom (OwnedRwByte st2) st2.byteVal ∗
       ProtNoneByteMap st2.masterDom (OwnedProtNoneByte st2) st2.byteVal ∗
       MappedSet st2.masterDom (OwnedMappedByte st2)) := by
    have hwf2' : MallocngWFInflight 0 (rawAllocatorAddrs rawMpl).base brkStart s.brk bf.liveCost bf.peakCost st2 := hwf2
    rw [hBrkEq]; dsimp only [MallocngCoreStA, MallocngCoreStInflightA]
    rw [propext ⟨fun _ => trivial, fun _ => hwf2'⟩, pure_true, emp_sepConj]
  rw [propext ⟨fun _ => trivial, fun _ => hPure⟩, pure_true, emp_sepConj, hCoreEq]
  exact Entails.refl _

end CaseStudies.AlloyRlp.Proofs.Raw
