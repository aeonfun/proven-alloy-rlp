module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawMallocEnframeCore

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
set_option Elab.async false

/-- Local raw allocator result, retaining exact budget and concrete core. -/
def rawMallocSuccessPost [RlpRawPlaced] (γ : GhostName)
    (tp brkStart : BitVec 64) (bud : MallocngBudget) (ivs0 : List (BitVec 64 × Nat))
    (req : Nat) (s0 sf : State) : SepProp :=
  ⌜MallocngProcPreserved s0 sf ∧
    MallocngMappedDelta 16 (MallocngTightStepBound req bud.peakCount) s0.mem sf.mem⌝ ∗
  rawMallocSuccessBody γ tp brkStart bud ivs0 req s0 sf

@[simp] theorem raw_malloc_size_classes_addr [RlpRawPlaced] :
    rawPl27.ρ "__malloc_size_classes" = (rawAllocatorAddrs rawMpl).sizeClasses := by
  rw [raw_allocator_addrs]
  have hl : lookupBlockSym "__malloc_size_classes" alloyRlpTierCHeapMultiLib.blocks = none := by decide
  simp [rawPl27, MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, hl,
    heapMallocngAddrs, mallocngAddrsOfPlacement]

/-- Actual unlocked allocator suffix, including stride selection, all
redzone/offset branches, live authority update and the real restoring RET. -/
theorem raw_malloc_join_suffix [RlpRawPlaced] {framePtr : BitVec 64} {phys : Nat}
    {γ : GhostName} {tp brkStart : BitVec 64} {bud : MallocngBudget}
    {ivs0 : List (BitVec 64 × Nat)} {req idx : Nat} {cycVal : BitVec 64}
    {st0 st1 : MallocngSt} {g : GroupDesc} {s0 s : State} {oom : State → SepProp}
    (_hcl : alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl s.mem)
    (hCount0 : MallocngCountIvsWF bud ivs0 st0)
    (hCnt1 : totalLiveCount st1 = totalLiveCount st0)
    (hMetaLe1 : st1.metaAreas.length ≤ 1 + (88 + 8 * (mallocngAllocBudget true req bud).peakCount) / 101)
    (hGrp1 : Cost.GroupsGrpBound ((mallocngAllocBudget true req bud).peakCount + 6) st1.groups)
    (hNoOrph1 : MallocngNoOrphanMappings ivs0 (dynamicRootRegions st1) s0.mem s.mem)
    (hwf1 : MallocngWFInflight 1 (rawAllocatorAddrs rawMpl).base brkStart s.brk bud.liveCost bud.peakCost st1)
    (hNoRes : st1.reservedMetas = [])
    (hg : g ∈ st1.groups) (hIdx : idx < g.slots.length) (hClaimed : g.slots[idx]'hIdx = .claimed)
    (hReqMax : req ≤ MallocngMaxAllocSize) (hFit0 : req + 4 ≤ g.stride)
    (hSc2 : 2 ≤ g.sc ∧ g.sc < 48 → nominalSlotCap (g.sc - 2) < max req 16)
    (hSc24 : g.sc = 24 → nominalSlotCap 23 < req)
    (hSc24M : g.sc = 24 → nominalSlotCap 23 < max req VerifiedLibraries.Mallocng.MallocngMinBlockCost)
    (hSc63 : g.sc = 63 → g.maplen * 4096 ≤ max req VerifiedLibraries.Mallocng.MallocngMinBlockCost + 8195)
    (hSc63_4115 : g.sc = 63 → g.maplen * 4096 ≤ req + 4115)
    (hZeroMm : g.isMmapped = true → ∀ a : BitVec 64, InRegion (g.slotStart idx) g.stride a → st1.byteVal a = 0#8)
    (htp0 : s0.tpidrEl0 = tp) (hbrkS0 : s0.brkStart = brkStart)
    (hDelta : MallocngMappedDelta 16 (MallocngTightStepBound req bud.peakCount) s0.mem s.mem)
    (hpc : s.pc = rawPl27.base + 420#64) (hrun : s.status = .Running)
    (hsp : s.sp = s0.sp - 80#64) (hsp_align : s0.sp &&& 15#64 = 0#64)
    (hProc : MallocngProcPreserved s0 s) (hcsHi : RawMallocEnframePreserved s0 s framePtr phys)
    (hx19 : s.readReg64 (.gpr 19#5) = cycVal)
    (hx20 : s.readReg64 (.gpr 20#5) = BitVec.ofNat 64 req)
    (hx21 : s.readReg64 (.gpr 21#5) = BitVec.ofNat 64 idx)
    (hx22 : s.readReg64 (.gpr 22#5) = g.metaPtr)
    (hx23 : s.readReg64 (.gpr 23#5) = BitVec.ofNat 64 idx) :
    SepWP (rawPC27.rebase rawPl27.base (fun _ => none)) (s0.readReg64 (.gpr 30#5)) s
      (MallocImplSavedRegs s0 (s0.sp - 80#64) ∗ stackFrameAt (s0.sp - 80#64) 624 ∗
       MallocngRoTablesA (rawAllocatorAddrs rawMpl) ∗
       MallocngCoreStInflightA 1 γ (rawAllocatorAddrs rawMpl) brkStart s.brk bud.liveCost bud.peakCost st1 ∗
       MallocngRuntime (rawAllocatorAddrs rawMpl) tp)
      (fun sf P_f =>
        (P_f ⊢ rawMallocSuccessPost γ tp brkStart bud ivs0 req s0 sf) ∧
        sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧ sf.physMemAvail = s.physMemAvail ∧ sf.brk = s.brk ∧ sf.mem.perm = s.mem.perm ∧ MallocngProcPreserved s0 sf)
      oom := by
  refine SepWP.mono (oom := fun _ => ⌜False⌝) (post := fun sf P_f =>
    sf.sp = s0.sp ∧ sf.brk = s.brk ∧ sf.mem.perm = s.mem.perm ∧
    MallocngProcPreserved s0 sf ∧ CalleeSavedPreserved s0 sf ∧ sf.physMemAvail = s.physMemAvail ∧
    (P_f ⊢ rawMallocSuccessBody γ tp brkStart bud ivs0 req s0 sf)) ?_ ?_
  · have hgw := hwf1.groups_wf g hg
    obtain ⟨hStrPos, _⟩ := group_stride_pos_and_align hgw
    obtain ⟨hTst0, hZ, hNZ⟩ := getStride_props hgw
    obtain ⟨_, hStrSubReq, hStrSub4, hShr4, hMadd, hW1Fit, _⟩ := enframe_bv_props hgw hIdx hFit0 hSc63
    have hSlot0 : ((readBytesFromMap st1.byteVal (g.slotStart idx - 4#64) g.stride)[0]?).getD 0#8 = 0#8 := by
      have hSW := hgw.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 idx hIdx
      have h0lt : 0 < (readBytesFromMap st1.byteVal (g.slotStart idx - 4#64) g.stride).length := by
        rw [readBytesFromMap_length]; omega
      rw [List.getElem?_eq_getElem h0lt, Option.getD_some, readBytesFromMap_getElem _ _ _ 0 h0lt]
      simpa using hSW.1
    obtain ⟨hMemMeta, _, _, _, _, hPkMeta, _⟩ := metaBytes_ops g 0 0#32 .claimed
    have hExtSlot := slot_extract hwf1 hNoRes hg hIdx hClaimed
    have hExtMeta := meta_and_slot_extract hwf1 hNoRes hg hIdx hClaimed
    let start := g.slotStart idx
    let slotBs := readBytesFromMap st1.byteVal (start - 4#64) g.stride
    let rwTail := ByteMap st1.masterDom
      (fun a => (OwnedRwByte st1 a ∧ ¬ InRegion (start - 4#64) g.stride a) ∧ ¬ InRegion g.metaPtr 40 a) st1.byteVal
    let roTail := ((rawAllocatorAddrs rawMpl).debruijnFree ↦ᵣ mallocngDebruijn32Table) ∗
      ((rawAllocatorAddrs rawMpl).medCntTab ↦ᵣ mallocngMedCntTabBytes) ∗
      ((rawAllocatorAddrs rawMpl).smallCntTab ↦ᵣ mallocngSmallCntTabBytes) ∗
      ((rawAllocatorAddrs rawMpl).debruijnAlloc ↦ᵣ mallocngDebruijn32Table)
    let coreRest := MallocngLiveAuth γ st1.liveMap ∗ ((rawAllocatorAddrs rawMpl).ctx ↦ₛ st1.ctx.toBytes) ∗
      ((rawAllocatorAddrs rawMpl).replaced ↦₃₂ 0#32) ∗ ((rawAllocatorAddrs rawMpl).aaReplaced ↦₃₂ 0#32) ∗ (((rawAllocatorAddrs rawMpl).libc + 8#64) ↦₆₄ st1.auxvPtr) ∗
      MallocngAuxvState γ st1.auxvPtr st1.auxvSnap ∗ rwTail ∗
      ProtNoneByteMap st1.masterDom (OwnedProtNoneByte st1) st1.byteVal ∗
      MappedSet st1.masterDom (OwnedMappedByte st1)
    let unlockFrame := MallocImplSavedRegs s0 (s0.sp - 80#64) ∗ stackFrameAt (s0.sp - 80#64) 624 ∗
      ((rawAllocatorAddrs rawMpl).sizeClasses ↦ᵣ sizeClassBytes) ∗ roTail ∗ ((start - 4#64) ↦ₛ slotBs) ∗ (g.metaPtr ↦ₛ g.metaBytes) ∗
      coreRest ∗ MallocngRuntime (rawAllocatorAddrs rawMpl) tp
    have hRoSplit : MallocngRoTablesA (rawAllocatorAddrs rawMpl) = (((rawAllocatorAddrs rawMpl).sizeClasses ↦ᵣ sizeClassBytes) ∗ roTail) := rfl
    have hPreInit : (MallocImplSavedRegs s0 (s0.sp - 80#64) ∗ stackFrameAt (s0.sp - 80#64) 624 ∗
        MallocngRoTablesA (rawAllocatorAddrs rawMpl) ∗
        MallocngCoreStInflightA 1 γ (rawAllocatorAddrs rawMpl) brkStart s.brk bud.liveCost bud.peakCost st1 ∗
        MallocngRuntime (rawAllocatorAddrs rawMpl) tp) = (((rawAllocatorAddrs rawMpl).lock ↦₃₂ 0#32) ∗ unlockFrame) := by
      rw [hRoSplit]
      dsimp only [MallocngCoreStInflightA, unlockFrame, coreRest, start, slotBs, rwTail]
      rw [propext ⟨fun _ => trivial, fun _ => hwf1⟩, pure_true, emp_sepConj, hExtSlot, hExtMeta]
      generalize ((g.slotStart idx - 4#64) ↦ₛ readBytesFromMap st1.byteVal (g.slotStart idx - 4#64) g.stride) = pS,
        (g.metaPtr ↦ₛ g.metaBytes) = pM,
        ByteMap st1.masterDom (fun a => (OwnedRwByte st1 a ∧ ¬ InRegion (g.slotStart idx - 4#64) g.stride a) ∧ ¬ InRegion g.metaPtr 40 a) st1.byteVal = pRw,
        ((rawAllocatorAddrs rawMpl).ctx ↦ₛ st1.ctx.toBytes) = pCtx,
        ((rawAllocatorAddrs rawMpl).lock ↦₃₂ 0#32) = pLk,
        ((rawAllocatorAddrs rawMpl).replaced ↦₃₂ 0#32) = pRp,
        ((rawAllocatorAddrs rawMpl).aaReplaced ↦₃₂ 0#32) = pAa,
        (((rawAllocatorAddrs rawMpl).libc + 8#64) ↦₆₄ st1.auxvPtr) = pLb,
        ((rawAllocatorAddrs rawMpl).sizeClasses ↦ᵣ sizeClassBytes) = pSc,
        roTail = pRo, MallocngLiveAuth γ st1.liveMap = pGm, MallocngAuxvState γ st1.auxvPtr st1.auxvSnap = pAx,
        stackFrameAt (s0.sp - 80#64) 624 = pSf,
        ProtNoneByteMap st1.masterDom (OwnedProtNoneByte st1) st1.byteVal = pPn,
        MappedSet st1.masterDom (OwnedMappedByte st1) = pMp,
        MallocImplSavedRegs s0 (s0.sp - 80#64) = pSv,
        MallocngRuntime (rawAllocatorAddrs rawMpl) tp = pRt
      ac_rfl
    rw [hPreInit]
    have hPreG : (((rawAllocatorAddrs rawMpl).lock ↦₃₂ 0#32) ∗ unlockFrame) =
        ((g.metaPtr ↦ₛ g.metaBytes) ∗ ((rawAllocatorAddrs rawMpl).sizeClasses ↦ᵣ sizeClassBytes) ∗
         (((start - 4#64) ↦ₛ slotBs) ∗ ((rawAllocatorAddrs rawMpl).lock ↦₃₂ 0#32) ∗ MallocImplSavedRegs s0 (s0.sp - 80#64) ∗
          stackFrameAt (s0.sp - 80#64) 624 ∗ roTail ∗ coreRest ∗ MallocngRuntime (rawAllocatorAddrs rawMpl) tp)) := by
      dsimp only [unlockFrame]
      generalize ((start - 4#64) ↦ₛ slotBs) = pS, (g.metaPtr ↦ₛ g.metaBytes) = pM,
        ((rawAllocatorAddrs rawMpl).lock ↦₃₂ 0#32) = pLk, ((rawAllocatorAddrs rawMpl).sizeClasses ↦ᵣ sizeClassBytes) = pSc, roTail = pRo, coreRest = pCr,
        stackFrameAt (s0.sp - 80#64) 624 = pSf,
        MallocImplSavedRegs s0 (s0.sp - 80#64) = pSv, MallocngRuntime (rawAllocatorAddrs rawMpl) tp = pRt
      ac_rfl
    rw [hPreG]
    refine SepWP.seq_entails_emp
      (raw_malloc_getStride_step (by simp [GroupDesc.metaBytes]) hPkMeta hTst0
        (fun h => ⟨(hZ h).2.1, (hZ h).2.2⟩) hNZ hpc hrun hsp hProc hcsHi
        hx19 hx20 hx21 hx22 hx23) ?_
    rintro s1 hpc1 hrun1 ⟨hsp1, hbrk1, hperm1, hProc1, hcs1, hx4_1, hx19_1, hx20_1, hx21_1, hx22_1, hx23_1⟩
    have hPreH : ((g.metaPtr ↦ₛ g.metaBytes) ∗ ((rawAllocatorAddrs rawMpl).sizeClasses ↦ᵣ sizeClassBytes) ∗
        (((start - 4#64) ↦ₛ slotBs) ∗ ((rawAllocatorAddrs rawMpl).lock ↦₃₂ 0#32) ∗ MallocImplSavedRegs s0 (s0.sp - 80#64) ∗
         stackFrameAt (s0.sp - 80#64) 624 ∗ roTail ∗ coreRest ∗ MallocngRuntime (rawAllocatorAddrs rawMpl) tp)) =
        (((start - 4#64) ↦ₛ slotBs) ∗ (g.metaPtr ↦ₛ g.metaBytes) ∗
         (((rawAllocatorAddrs rawMpl).sizeClasses ↦ᵣ sizeClassBytes) ∗ ((rawAllocatorAddrs rawMpl).lock ↦₃₂ 0#32) ∗ MallocImplSavedRegs s0 (s0.sp - 80#64) ∗
          stackFrameAt (s0.sp - 80#64) 624 ∗ roTail ∗ coreRest ∗ MallocngRuntime (rawAllocatorAddrs rawMpl) tp)) := by
      generalize ((start - 4#64) ↦ₛ slotBs) = pS, (g.metaPtr ↦ₛ g.metaBytes) = pM,
        ((rawAllocatorAddrs rawMpl).lock ↦₃₂ 0#32) = pLk, ((rawAllocatorAddrs rawMpl).sizeClasses ↦ᵣ sizeClassBytes) = pSc, roTail = pRo, coreRest = pCr,
        stackFrameAt (s0.sp - 80#64) 624 = pSf,
        MallocImplSavedRegs s0 (s0.sp - 80#64) = pSv, MallocngRuntime (rawAllocatorAddrs rawMpl) tp = pRt
      ac_rfl
    rw [raw_malloc_size_classes_addr, hPreH]
    refine SepWP.seq_entails_emp
      (raw_malloc_enframe_head_step hFit0 (readBytesFromMap_length ..) (by simp [GroupDesc.metaBytes])
        (by rw [hMemMeta]; rfl) hSlot0 hStrSubReq hStrSub4 hMadd
        hpc1 hrun1 hsp1 hProc1 hcs1 hx4_1 hx19_1 hx20_1 hx21_1 hx22_1 hx23_1) ?_
    rintro s2 hpc2 hrun2 ⟨hsp2, hbrk2, hperm2, hProc2, hcs2, hx0_2, hx1_2, hx2_2, hx3_2, hx4_2, hx5_2, hx6_2, hx20_2, hx22_2, hx23_2⟩
    refine SepWP.seq_entails_emp
      (raw_malloc_enframe_mask_step hShr4 hW1Fit hpc2 hrun2 hsp2 hProc2 hcs2
        hx0_2 hx1_2 hx2_2 hx3_2 hx4_2 hx5_2 hx6_2 hx20_2 hx22_2 hx23_2) ?_
    rintro s3 hpc3 hrun3 ⟨off, hOff255, hFit, hsp3, hbrk3, hperm3, hProc3, hcs3, hx0_3, hx1_3, hx2_3, hx4_3, hx6_3, hx20_3, hx22_3, hx23_3⟩
    have hBrk3 : s3.brk = s.brk := hbrk3.trans (hbrk2.trans hbrk1)
    have hPerm3 : s3.mem.perm = s.mem.perm := hperm3.trans (hperm2.trans hperm1)
    have hwf3 : MallocngWFInflight 1 (rawAllocatorAddrs rawMpl).base brkStart s3.brk bud.liveCost bud.peakCost st1 := hBrk3 ▸ hwf1
    have hNoOrph3 : MallocngNoOrphanMappings ivs0 (dynamicRootRegions st1) s0.mem s3.mem :=
      mallocngNoOrphanMappings_congr_perm rfl rfl rfl hPerm3 hNoOrph1
    have hPreF : (((start - 4#64) ↦ₛ slotBs) ∗ (g.metaPtr ↦ₛ g.metaBytes) ∗
        (((rawAllocatorAddrs rawMpl).sizeClasses ↦ᵣ sizeClassBytes) ∗ ((rawAllocatorAddrs rawMpl).lock ↦₃₂ 0#32) ∗ MallocImplSavedRegs s0 (s0.sp - 80#64) ∗
         stackFrameAt (s0.sp - 80#64) 624 ∗ roTail ∗ coreRest ∗ MallocngRuntime (rawAllocatorAddrs rawMpl) tp)) =
        (MallocImplSavedRegs s0 (s0.sp - 80#64) ∗ stackFrameAt (s0.sp - 80#64) 624 ∗
         MallocngRoTablesA (rawAllocatorAddrs rawMpl) ∗
         MallocngCoreStInflightA 1 γ (rawAllocatorAddrs rawMpl) brkStart s3.brk bud.liveCost bud.peakCost st1 ∗
         MallocngRuntime (rawAllocatorAddrs rawMpl) tp) := by
      rw [hRoSplit]
      dsimp only [MallocngCoreStInflightA, coreRest, start, slotBs, rwTail]
      rw [propext ⟨fun _ => trivial, fun _ => hwf3⟩, pure_true, emp_sepConj, hExtSlot, hExtMeta]
      generalize ((g.slotStart idx - 4#64) ↦ₛ readBytesFromMap st1.byteVal (g.slotStart idx - 4#64) g.stride) = pS,
        (g.metaPtr ↦ₛ g.metaBytes) = pM,
        ByteMap st1.masterDom (fun a => (OwnedRwByte st1 a ∧ ¬ InRegion (g.slotStart idx - 4#64) g.stride a) ∧ ¬ InRegion g.metaPtr 40 a) st1.byteVal = pRw,
        ((rawAllocatorAddrs rawMpl).ctx ↦ₛ st1.ctx.toBytes) = pCtx,
        ((rawAllocatorAddrs rawMpl).lock ↦₃₂ 0#32) = pLk,
        ((rawAllocatorAddrs rawMpl).replaced ↦₃₂ 0#32) = pRp,
        ((rawAllocatorAddrs rawMpl).aaReplaced ↦₃₂ 0#32) = pAa,
        (((rawAllocatorAddrs rawMpl).libc + 8#64) ↦₆₄ st1.auxvPtr) = pLb,
        ((rawAllocatorAddrs rawMpl).sizeClasses ↦ᵣ sizeClassBytes) = pSc,
        roTail = pRo, MallocngLiveAuth γ st1.liveMap = pGm, MallocngAuxvState γ st1.auxvPtr st1.auxvSnap = pAx,
        stackFrameAt (s0.sp - 80#64) 624 = pSf,
        ProtNoneByteMap st1.masterDom (OwnedProtNoneByte st1) st1.byteVal = pPn,
        MappedSet st1.masterDom (OwnedMappedByte st1) = pMp,
        MallocImplSavedRegs s0 (s0.sp - 80#64) = pSv,
        MallocngRuntime (rawAllocatorAddrs rawMpl) tp = pRt
      ac_rfl
    rw [hPreF]
    exact SepWP.mono (raw_malloc_enframe_finish hCount0 hCnt1 hMetaLe1 hGrp1 hNoOrph3 hwf3 hNoRes
      hg hIdx hClaimed hReqMax hFit0 hOff255 hFit hSc2 hSc24 hSc24M hSc63 hSc63_4115 hZeroMm htp0 hbrkS0
      hpc3 hrun3 hsp3 hsp_align hProc3 hcs3 hx0_3 hx1_3 hx2_3 hx4_3 hx6_3 hx20_3 hx22_3 hx23_3)
      (fun _ _ _ _ ⟨h1, h2, h3, h4, h5, hp, h6⟩ => ⟨h1, h2.trans hBrk3, h3.trans hPerm3, h4, h5,
        hp.trans (hcs3.2.2.trans hcsHi.2.2.symm), h6⟩)
  · rintro sf P_f _ _ ⟨hsf_sp, hbrkF, hsf_perm, hsf_proc, hsf_cs, hphysF, hPf⟩
    have hDeltaF : MallocngMappedDelta 16 (MallocngTightStepBound req bud.peakCount) s0.mem sf.mem :=
      mappedDelta_congr_perm_right hDelta hsf_perm
    refine ⟨Entails.trans hPf ?_, hsf_sp, hsf_cs, hphysF, hbrkF, hsf_perm, hsf_proc⟩
    dsimp only [rawMallocSuccessPost]
    exact Entails.pure_right ⟨hsf_proc, hDeltaF⟩ (Entails.refl _)

end CaseStudies.AlloyRlp.Proofs.Raw
