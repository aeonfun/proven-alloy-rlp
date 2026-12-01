module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorMallocSmallFast
import VerifiedLibraries.Mallocng.Proofs.PlacedMallocImplStage2
import VerifiedLibraries.Mallocng.Proofs.PlacedMallocImplHelpers2

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib ProofLib.SepLogic
open VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
set_option Elab.async false

private theorem bv32_le_or (a b : BitVec 32) : a.toNat ≤ (a ||| b).toNat := by
  change a ≤ a ||| b
  bv_bits

private theorem active_group_stride_ge {inflight : Nat} {base brkStart brk : BitVec 64}
    {liveCost peakCost : Nat} {st : MallocngSt} {g : GroupDesc}
    (hwf : MallocngWFInflight inflight base brkStart brk liveCost peakCost st)
    (hg : g ∈ st.groups) (_hSc : g.sc < 48) (hAvNe : g.availMask ≠ 0#32) :
    slotStride g.sc ≤ g.stride := by
  by_cases hZ : (g.lastIdx == 0 && decide (0 < g.maplen)) = true
  · have hZ' : g.lastIdx = 0 ∧ 0 < g.maplen := by simpa using hZ
    have hgWf := hwf.groups_wf g hg
    have hCnt1 : g.cnt = 1 := by dsimp [GroupDesc.cnt]; omega
    have hLen1 : g.slots.length = 1 := hgWf.2.2.1.trans hCnt1
    have hOrLt : (g.availMask ||| g.freedMask).toNat < 2 := by
      have h := hgWf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      rw [hCnt1] at h; exact h
    have hAvLt : g.availMask.toNat < 2 := Nat.lt_of_le_of_lt (bv32_le_or _ _) hOrLt
    have hAv1 : g.availMask = 1#32 := by
      apply BitVec.eq_of_toNat_eq
      have h0 : g.availMask.toNat ≠ 0 := fun hz =>
        hAvNe (BitVec.eq_of_toNat_eq (by simpa using hz))
      change g.availMask.toNat = 1; omega
    have hBit0 : g.availMask.getLsbD 0 = true := by rw [hAv1]; decide
    have hSlot0 := (hgWf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 0 (by omega)).2.1.mp hBit0
    have hEmp : g.isEmpty = true := by
      unfold GroupDesc.isEmpty
      rcases hS : g.slots with _ | ⟨s_hd, _ | _⟩
      · simp [hS] at hLen1
      · simp only [hS, List.getElem_cons_zero] at hSlot0
        subst hSlot0; rfl
      · simp [hS] at hLen1
    have hMapGe := (hwf.empty_groups_bound g hg hEmp).2.2.2.2.2.2 hZ'.1
    have hStr : g.stride = g.maplen * 4096 - 16 := by
      unfold GroupDesc.stride; rw [ite_eq_left hZ]
    omega
  · have hZF : (g.lastIdx == 0 && decide (0 < g.maplen)) = false := by
      cases hB : (g.lastIdx == 0 && decide (0 < g.maplen)) <;> simp_all
    have hStr : g.stride = 16 * sizeClass g.sc := by
      unfold GroupDesc.stride; rw [ite_eq_right (by simp [hZF])]; rfl
    dsimp [slotStride]; omega

theorem tierCAllocatorVm_malloc_fast_complete_roots [RlpTierCHeapPlaced]
    {γ : GhostName} {tp brkStart : BitVec 64} {bud : MallocngBudget}
    {ivs0 : List (BitVec 64 × Nat)} {req sc : Nat}
    {st0 : MallocngSt} {s0 s : State}
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s.mem)
    (hCount0 : MallocngCountIvsWF bud ivs0 st0)
    (hwf0 : MallocngWF tierCEnframeStoreAddrs.base brkStart s.brk bud.liveCost bud.peakCost st0)
    (hReqMax : req ≤ MallocngMaxAllocSize)
    (hSc48 : sc < 48)
    (g : GroupDesc) (hg : g ∈ st0.groups) (hGsc : g.sc = sc)
    (hMetaNe : g.metaPtr ≠ 0#64) (hAvNe : g.availMask ≠ 0#32)
    (hFitSc : req ≤ nominalSlotCap sc)
    (hSc2 : 2 ≤ sc ∧ sc < 48 → nominalSlotCap (sc - 2) < max req 16)
    (hSc24 : sc = 24 → nominalSlotCap 23 < req)
    (hSc24M : sc = 24 → nominalSlotCap 23 < max req VerifiedLibraries.Mallocng.MallocngMinBlockCost)
    (htp0 : s0.tpidrEl0 = tp) (hbrkS0 : s0.brkStart = brkStart)
    (hPerm0 : s.mem.perm = s0.mem.perm)
    (hpc : s.pc = tierCFastPl27.base + 336#64) (hrun : s.status = .Running)
    (hsp : s.sp = s0.sp - 80#64) (hsp_align : s0.sp &&& 15#64 = 0#64)
    (hProc : MallocngProcPreserved s0 s) (hcsHi : MallocImplUntouchedCS s0 s)
    (hx19 : s.readReg64 (.gpr 19#5) = BitVec.ofNat 64 sc)
    (hx20 : s.readReg64 (.gpr 20#5) = BitVec.ofNat 64 req)
    (hx22 : s.readReg64 (.gpr 22#5) = g.metaPtr)
    (hx24 : s.readReg64 (.gpr 24#5) = pageOf tierCEnframeStoreAddrs.lock)
    (hx25 : s.readReg64 (.gpr 25#5) = pageOf tierCEnframeStoreAddrs.ctx) :
    SepWP (tierCFastPC27.rebase tierCFastPl27.base (fun _ => none)) (s0.readReg64 .lr) s
      (MallocImplSavedRegs s0 (s0.sp - 80#64) ∗ stackFrameAt (s0.sp - 80#64) 624 ∗
       MallocngRoTablesA tierCEnframeStoreAddrs ∗
       MallocngCoreStInflightA 0 γ tierCEnframeStoreAddrs brkStart s.brk bud.liveCost bud.peakCost st0 ∗
       MallocngRuntime tierCEnframeStoreAddrs tp)
      (fun sf Q => sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧
        MallocngProcPreserved s0 sf ∧ sf.brk = s.brk ∧ sf.mem.perm = s.mem.perm ∧
        sf.physMemAvail = s.physMemAvail ∧
        (Q ⊢ tierCAllocatorMallocSuccessRoots γ tp brkStart bud ivs0 req s0 sf (dynamicRootRegions st0))) := by
  obtain ⟨hActLen, hUseLen, hUnmLen, hBncLen, hPadLen, hActLLen⟩ := hwf0.ctx_lens
  have hwf_s : MallocngWF tierCEnframeStoreAddrs.base brkStart s.brk bud.liveCost bud.peakCost st0 := hwf0
  have hNoRes0 : st0.reservedMetas = [] := by
    have hInf := hwf0.inflight_wf
    cases hR : st0.reservedMetas with
    | nil => rfl
    | cons _ _ => rw [hR] at hInf; simp at hInf
  have hExt0 := meta_extract hwf_s hNoRes0 hg
  obtain ⟨_, hPkAv, _, _, _, _, hWrAv⟩ :=
    metaBytes_ops g (ctz32DeBruijn g.availMask) (g.availMask - ((-g.availMask) &&& g.availMask)) .claimed
  have hmLen : g.metaBytes.length = 40 := by simp [GroupDesc.metaBytes]
  have hPadLen7 : st0.ctx.seqPad.length = 7 := by rw [hPadLen]; rfl
  have hGetMmc0 := (ctxBytes_ops st0.ctx hActLen hUseLen hUnmLen hBncLen hPadLen7).1
  have hCtxLen0 : st0.ctx.toBytes.length = 928 := by
    have hFL : ∀ xs : List (BitVec 64), (xs.flatMap unpack64).length = 8 * xs.length := fun xs => by
      induction xs with | nil => rfl | cons _ _ ih => simp [ih]; omega
    simp [CtxFields.toBytes, hFL, hActLen, hUseLen, hUnmLen, hBncLen, hPadLen7]
  have hDebLen : mallocngDebruijn32Table.length = 32 := debruijn32Table_length
  generalize hRoOther :
    ((tierCEnframeStoreAddrs.sizeClasses ↦ᵣ mallocngSizeClassBytes) ∗
     (tierCEnframeStoreAddrs.debruijnAlloc ↦ᵣ mallocngDebruijn32Table) ∗
     (tierCEnframeStoreAddrs.medCntTab ↦ᵣ mallocngMedCntTabBytes) ∗
     (tierCEnframeStoreAddrs.smallCntTab ↦ᵣ mallocngSmallCntTabBytes)) = roOther
  have hRoSplit : MallocngRoTablesA tierCEnframeStoreAddrs = ((tierCEnframeStoreAddrs.debruijnFree ↦ᵣ mallocngDebruijn32Table) ∗ roOther) := by
    rw [← hRoOther]
    dsimp only [MallocngRoTablesA, MallocngRoTablesAt]
    generalize (tierCEnframeStoreAddrs.sizeClasses ↦ᵣ mallocngSizeClassBytes) = p1,
      (tierCEnframeStoreAddrs.debruijnFree ↦ᵣ mallocngDebruijn32Table) = p2,
      (tierCEnframeStoreAddrs.medCntTab ↦ᵣ mallocngMedCntTabBytes) = p3,
      (tierCEnframeStoreAddrs.smallCntTab ↦ᵣ mallocngSmallCntTabBytes) = p4,
      (tierCEnframeStoreAddrs.debruijnAlloc ↦ᵣ mallocngDebruijn32Table) = p5
    ac_rfl
  generalize hCoreTail :
    (MallocngLiveAuth γ st0.liveMap ∗
     (tierCEnframeStoreAddrs.lock ↦₃₂ 0#32) ∗
     (tierCEnframeStoreAddrs.replaced ↦₃₂ 0#32) ∗
     (tierCEnframeStoreAddrs.aaReplaced ↦₃₂ 0#32) ∗
     ((tierCEnframeStoreAddrs.libc + 8#64) ↦₆₄ st0.auxvPtr) ∗
     MallocngAuxvState γ st0.auxvPtr st0.auxvSnap ∗
     ByteMap st0.masterDom (fun a => OwnedRwByte st0 a ∧ ¬ InRegion g.metaPtr 40 a) st0.byteVal ∗
     ProtNoneByteMap st0.masterDom (OwnedProtNoneByte st0) st0.byteVal ∗
     MappedSet st0.masterDom (OwnedMappedByte st0)) = coreTail0
  have hCoreSplit0 :
      MallocngCoreStInflightA 0 γ tierCEnframeStoreAddrs brkStart s.brk bud.liveCost bud.peakCost st0 =
      ((g.metaPtr ↦ₛ g.metaBytes) ∗ (tierCEnframeStoreAddrs.ctx ↦ₛ st0.ctx.toBytes) ∗ coreTail0) := by
    rw [← hCoreTail]
    have hwf0' : MallocngWFInflight 0 tierCEnframeStoreAddrs.base brkStart s.brk bud.liveCost bud.peakCost st0 := hwf0
    dsimp only [MallocngCoreStInflightA]
    rw [propext ⟨fun _ => trivial, fun _ => hwf0'⟩, pure_true, emp_sepConj, hExt0]
    generalize (g.metaPtr ↦ₛ g.metaBytes) = pM,
      (tierCEnframeStoreAddrs.ctx ↦ₛ st0.ctx.toBytes) = pCtx,
      MallocngLiveAuth γ st0.liveMap = pGm,
      (tierCEnframeStoreAddrs.lock ↦₃₂ 0#32) = pLk,
      (tierCEnframeStoreAddrs.replaced ↦₃₂ 0#32) = pRp,
      (tierCEnframeStoreAddrs.aaReplaced ↦₃₂ 0#32) = pAa,
      ((tierCEnframeStoreAddrs.libc + 8#64) ↦₆₄ st0.auxvPtr) = pLb8,
      MallocngAuxvState γ st0.auxvPtr st0.auxvSnap = pAx,
      ByteMap st0.masterDom (fun a => OwnedRwByte st0 a ∧ ¬ InRegion g.metaPtr 40 a) st0.byteVal = pRw,
      ProtNoneByteMap st0.masterDom (OwnedProtNoneByte st0) st0.byteVal = pPn,
      MappedSet st0.masterDom (OwnedMappedByte st0) = pMs
    ac_rfl
  have hPreFocus :
      (MallocImplSavedRegs s0 (s0.sp - 80#64) ∗ stackFrameAt (s0.sp - 80#64) 624 ∗
       MallocngRoTablesA tierCEnframeStoreAddrs ∗
       MallocngCoreStInflightA 0 γ tierCEnframeStoreAddrs brkStart s.brk bud.liveCost bud.peakCost st0 ∗
       MallocngRuntime tierCEnframeStoreAddrs tp) =
      ((g.metaPtr ↦ₛ g.metaBytes) ∗
       (tierCEnframeStoreAddrs.ctx ↦ₛ st0.ctx.toBytes) ∗
       (tierCEnframeStoreAddrs.debruijnFree ↦ᵣ mallocngDebruijn32Table) ∗
       (roOther ∗ coreTail0 ∗ MallocImplSavedRegs s0 (s0.sp - 80#64) ∗
        stackFrameAt (s0.sp - 80#64) 624 ∗ MallocngRuntime tierCEnframeStoreAddrs tp)) := by
    rw [hCoreSplit0, hRoSplit]
    generalize (g.metaPtr ↦ₛ g.metaBytes) = pM,
      (tierCEnframeStoreAddrs.ctx ↦ₛ st0.ctx.toBytes) = pCtx,
      (tierCEnframeStoreAddrs.debruijnFree ↦ᵣ mallocngDebruijn32Table) = pDeb,
      MallocImplSavedRegs s0 (s0.sp - 80#64) = pSv,
      stackFrameAt (s0.sp - 80#64) 624 = pSf,
      MallocngRuntime tierCEnframeStoreAddrs tp = pRt
    ac_rfl
  rw [hPreFocus]
  apply MultiPlacedLib.seq_codeLoaded (mid := tierCFastPl27.base + 416#64) hcl
  have hf := tierCAllocatorVm_malloc_fast_pop
    (F := roOther ∗ coreTail0 ∗ MallocImplSavedRegs s0 (s0.sp - 80#64) ∗
      stackFrameAt (s0.sp - 80#64) 624 ∗ MallocngRuntime tierCEnframeStoreAddrs tp) hMetaNe hmLen hCtxLen0 hDebLen hAvNe hPkAv hGetMmc0
    hpc hrun hProc hcsHi hx22 hx24 hx25
  refine SepWP.seq hf ?_
  intro s_u P_u hpc_u hrun_u hp
  rcases hp with ⟨hsp_u, hbrk_u, hperm_u, hphys_u, hProc_u, hcs_u,
    hx0_u, hx19_u, hx20_u, hx21_u, hx22_u, hx23_u, he_u⟩
  apply SepWP.done hpc_u hrun_u
  intro hcl_u
  apply SepWP.weaken_pre he_u
  clear hRoOther hDebLen
  obtain ⟨hIdxSlots, hIdx32, hg'Mm, hMetaLen1, hCnt1, hDynEq1, hwf1, hg'Mem,
    _, hRwAbsorb, hPnEq, hMpEq⟩ := claimFreeAvail_absorb hwf_s hg hAvNe
  have hIdxEq : (mallocngDebruijn32Table.getD (((((-g.availMask) &&& g.availMask) * 0x076be629#32) >>> 27).toNat) 0#8).toNat =
      ctz32DeBruijn g.availMask := rfl
  rw [hIdxEq] at hx21_u hx23_u
  generalize hIdxGen : ctz32DeBruijn g.availMask = idx at hWrAv hIdxSlots hIdx32 hg'Mm hMetaLen1 hCnt1 hDynEq1 hwf1 hg'Mem hRwAbsorb hPnEq hMpEq hx21_u hx23_u
  let newAvail := g.availMask - ((-g.availMask) &&& g.availMask)
  let g' := mkReplaceSlotGroup g idx newAvail .claimed
  let val' := writeBytesToMap st0.byteVal g.metaPtr g'.metaBytes
  let st1 := mkReplaceSlotSt st0 g idx newAvail .claimed val' st0.liveMap
  have hPostEq :
      ((g.metaPtr ↦ₛ ByteSlice.write32 g.metaBytes 24 (g.availMask - ((-g.availMask) &&& g.availMask))) ∗
       (tierCEnframeStoreAddrs.ctx ↦ₛ st0.ctx.toBytes) ∗ (tierCEnframeStoreAddrs.debruijnFree ↦ᵣ mallocngDebruijn32Table) ∗
       (roOther ∗ coreTail0 ∗ MallocImplSavedRegs s0 (s0.sp - 80#64) ∗
        stackFrameAt (s0.sp - 80#64) 624 ∗ MallocngRuntime tierCEnframeStoreAddrs tp)) =
      (MallocImplSavedRegs s0 (s0.sp - 80#64) ∗ stackFrameAt (s0.sp - 80#64) 624 ∗
       MallocngRoTablesA tierCEnframeStoreAddrs ∗
       MallocngCoreStInflightA 1 γ tierCEnframeStoreAddrs brkStart s_u.brk bud.liveCost bud.peakCost st1 ∗
       MallocngRuntime tierCEnframeStoreAddrs tp) := by
    have hCore1Eq :
        MallocngCoreStInflightA 1 γ tierCEnframeStoreAddrs brkStart s_u.brk bud.liveCost bud.peakCost st1 =
        ((g.metaPtr ↦ₛ g'.metaBytes) ∗ (tierCEnframeStoreAddrs.ctx ↦ₛ st0.ctx.toBytes) ∗ coreTail0) := by
      rw [hbrk_u, ← hCoreTail]
      have hwf1' : MallocngWFInflight 1 tierCEnframeStoreAddrs.base brkStart s.brk bud.liveCost bud.peakCost st1 := hwf1
      dsimp only [MallocngCoreStInflightA]
      rw [propext ⟨fun _ => trivial, fun _ => hwf1'⟩, pure_true, emp_sepConj]
      dsimp only [st1]
      rw [← hRwAbsorb, ← hPnEq, ← hMpEq]
      dsimp only [mkReplaceSlotSt]
      change (MallocngLiveAuth γ st0.liveMap ∗ (tierCEnframeStoreAddrs.ctx ↦ₛ st0.ctx.toBytes) ∗
        (tierCEnframeStoreAddrs.lock ↦₃₂ 0#32) ∗ (tierCEnframeStoreAddrs.replaced ↦₃₂ 0#32) ∗ (tierCEnframeStoreAddrs.aaReplaced ↦₃₂ 0#32) ∗
        ((tierCEnframeStoreAddrs.libc + 8#64) ↦₆₄ st0.auxvPtr) ∗ MallocngAuxvState γ st0.auxvPtr st0.auxvSnap ∗
        ((g.metaPtr ↦ₛ g'.metaBytes) ∗
          ByteMap st0.masterDom (fun a => OwnedRwByte st0 a ∧ ¬ InRegion g.metaPtr 40 a) st0.byteVal) ∗
        ProtNoneByteMap st0.masterDom (OwnedProtNoneByte st0) st0.byteVal ∗
        MappedSet st0.masterDom (OwnedMappedByte st0)) = _
      generalize (g.metaPtr ↦ₛ g'.metaBytes) = pM,
        (tierCEnframeStoreAddrs.ctx ↦ₛ st0.ctx.toBytes) = pCtx,
        MallocngLiveAuth γ st0.liveMap = pGm,
        (tierCEnframeStoreAddrs.lock ↦₃₂ 0#32) = pLk,
        (tierCEnframeStoreAddrs.replaced ↦₃₂ 0#32) = pRp,
        (tierCEnframeStoreAddrs.aaReplaced ↦₃₂ 0#32) = pAa,
        ((tierCEnframeStoreAddrs.libc + 8#64) ↦₆₄ st0.auxvPtr) = pLb8,
        MallocngAuxvState γ st0.auxvPtr st0.auxvSnap = pAx,
        ByteMap st0.masterDom (fun a => OwnedRwByte st0 a ∧ ¬ InRegion g.metaPtr 40 a) st0.byteVal = pRw,
        ProtNoneByteMap st0.masterDom (OwnedProtNoneByte st0) st0.byteVal = pPn,
        MappedSet st0.masterDom (OwnedMappedByte st0) = pMs
      ac_rfl
    change ((g.metaPtr ↦ₛ ByteSlice.write32 g.metaBytes 24 newAvail) ∗ _) = _
    rw [hWrAv, hCore1Eq, hRoSplit]
    generalize (g.metaPtr ↦ₛ g'.metaBytes) = pM,
      (tierCEnframeStoreAddrs.ctx ↦ₛ st0.ctx.toBytes) = pCtx,
      (tierCEnframeStoreAddrs.debruijnFree ↦ᵣ mallocngDebruijn32Table) = pDeb,
      MallocImplSavedRegs s0 (s0.sp - 80#64) = pSv,
      stackFrameAt (s0.sp - 80#64) 624 = pSf,
      MallocngRuntime tierCEnframeStoreAddrs tp = pRt
    ac_rfl
  rw [hPostEq]
  clear hPostEq hPreFocus hRoSplit hCoreTail hIdxEq hIdxGen
  have hwf1_u : MallocngWFInflight 1 tierCEnframeStoreAddrs.base brkStart s_u.brk bud.liveCost bud.peakCost st1 :=
    hbrk_u.symm ▸ hwf1
  have hPerm_u : s_u.mem.perm = s0.mem.perm := hperm_u.trans hPerm0
  have hMetaLe1 : st1.metaAreas.length ≤
      1 + (88 + 8 * (mallocngAllocBudget true req bud).peakCount) / 101 := by
    have hMeta0 := mallocngMetaCountInv_holds bud ivs0 st0 hCount0
    have hPeakLe : bud.peakCount ≤ (mallocngAllocBudget true req bud).peakCount := by
      dsimp [mallocngAllocBudget]; omega
    have hDivLe : (88 + 8 * bud.peakCount) / 101 ≤
        (88 + 8 * (mallocngAllocBudget true req bud).peakCount) / 101 :=
      Nat.div_le_div_right (by omega)
    rw [hMetaLen1]; omega
  have hNoOrph1 : MallocngNoOrphanMappings ivs0 (dynamicRootRegions st1) s0.mem s_u.mem :=
    mallocngNoOrphanMappings_of_perm_eq (hDynEq1.trans hCount0.2.2.1.symm) hPerm_u
  have hDelta_u : MallocngMappedDelta 16 (MallocngTightStepBound req bud.peakCount) s0.mem s_u.mem :=
    ⟨[], Nat.zero_le _, Nat.zero_le _, fun a ha => Or.inl (hPerm_u ▸ ha)⟩
  have hIdxSlots' : idx < g'.slots.length := by
    simpa [g', mkReplaceSlotGroup] using hIdxSlots
  have hClaimed' : g'.slots[idx]'hIdxSlots' = .claimed := by
    simp [g', mkReplaceSlotGroup]
  have hG'Sc : g'.sc = sc := by
    simpa [g', mkReplaceSlotGroup] using hGsc
  have hFitG' : req + 4 ≤ g'.stride := by
    have hStrGe : slotStride sc ≤ g.stride :=
      hGsc ▸ active_group_stride_ge hwf_s hg (hGsc ▸ hSc48) hAvNe
    have hStrEq : g'.stride = g.stride := rfl
    have hSzPos := (sizeClass_bounds (sc := sc) hSc48).1
    dsimp [nominalSlotCap, slotStride] at hFitSc hStrGe
    omega
  have hGrp1 : Cost.GroupsGrpBound ((mallocngAllocBudget true req bud).peakCount + 6) st1.groups := by
    have hG0 := hCount0.2.2.2.2.2.mono (V := (mallocngAllocBudget true req bud).peakCount + 6)
      (by dsimp [mallocngAllocBudget]; omega)
    exact hG0.map_ite g.metaPtr fun hm hs => hG0 g hg hm hs
  have htail := tierCAllocatorVm_malloc_join_finish_roots (γ := γ) hcl_u hCount0 hCnt1 hMetaLe1 hGrp1 hNoOrph1 hwf1_u hNoRes0
    hg'Mem hIdxSlots' hClaimed' hReqMax hFitG'
    (fun h => by rw [hG'Sc] at h ⊢; exact hSc2 h)
    (fun h => hSc24 (hG'Sc ▸ h))
    (fun h => hSc24M (hG'Sc ▸ h))
    (fun h => by rw [hG'Sc] at h; omega)
    (fun h => by rw [hG'Sc] at h; omega)
    (fun hMm => by rw [hg'Mm] at hMm; cases hMm)
    htp0 hbrkS0
    hpc_u hrun_u (hsp_u.trans hsp) hsp_align hProc_u hcs_u
    hx0_u hx19_u (hx20_u.trans hx20) hx21_u hx22_u hx23_u
  refine SepWP.mono htail ?_ (by wp_close_oom_default)
  intro sf Qf _ _ ⟨hspf, hbrkf, hpermf, hphysf, hprocf, hcsf, hef⟩
  exact ⟨hspf, hcsf, hprocf, hbrkf.trans hbrk_u, hpermf.trans hperm_u,
    hphysf.trans hphys_u, (by simpa only [hDynEq1] using hef)⟩


/-- Original available-slot result, obtained from the exact-root proof. -/
theorem tierCAllocatorVm_malloc_fast_complete [RlpTierCHeapPlaced]
    {γ : GhostName} {tp brkStart : BitVec 64} {bud : MallocngBudget}
    {ivs0 : List (BitVec 64 × Nat)} {req sc : Nat}
    {st0 : MallocngSt} {s0 s : State}
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s.mem)
    (hCount0 : MallocngCountIvsWF bud ivs0 st0)
    (hwf0 : MallocngWF tierCEnframeStoreAddrs.base brkStart s.brk bud.liveCost bud.peakCost st0)
    (hReqMax : req ≤ MallocngMaxAllocSize)
    (hSc48 : sc < 48)
    (g : GroupDesc) (hg : g ∈ st0.groups) (hGsc : g.sc = sc)
    (hMetaNe : g.metaPtr ≠ 0#64) (hAvNe : g.availMask ≠ 0#32)
    (hFitSc : req ≤ nominalSlotCap sc)
    (hSc2 : 2 ≤ sc ∧ sc < 48 → nominalSlotCap (sc - 2) < max req 16)
    (hSc24 : sc = 24 → nominalSlotCap 23 < req)
    (hSc24M : sc = 24 → nominalSlotCap 23 < max req VerifiedLibraries.Mallocng.MallocngMinBlockCost)
    (htp0 : s0.tpidrEl0 = tp) (hbrkS0 : s0.brkStart = brkStart)
    (hPerm0 : s.mem.perm = s0.mem.perm)
    (hpc : s.pc = tierCFastPl27.base + 336#64) (hrun : s.status = .Running)
    (hsp : s.sp = s0.sp - 80#64) (hsp_align : s0.sp &&& 15#64 = 0#64)
    (hProc : MallocngProcPreserved s0 s) (hcsHi : MallocImplUntouchedCS s0 s)
    (hx19 : s.readReg64 (.gpr 19#5) = BitVec.ofNat 64 sc)
    (hx20 : s.readReg64 (.gpr 20#5) = BitVec.ofNat 64 req)
    (hx22 : s.readReg64 (.gpr 22#5) = g.metaPtr)
    (hx24 : s.readReg64 (.gpr 24#5) = pageOf tierCEnframeStoreAddrs.lock)
    (hx25 : s.readReg64 (.gpr 25#5) = pageOf tierCEnframeStoreAddrs.ctx) :
    SepWP (tierCFastPC27.rebase tierCFastPl27.base (fun _ => none)) (s0.readReg64 .lr) s
      (MallocImplSavedRegs s0 (s0.sp - 80#64) ∗ stackFrameAt (s0.sp - 80#64) 624 ∗
       MallocngRoTablesA tierCEnframeStoreAddrs ∗
       MallocngCoreStInflightA 0 γ tierCEnframeStoreAddrs brkStart s.brk bud.liveCost bud.peakCost st0 ∗
       MallocngRuntime tierCEnframeStoreAddrs tp)
      (fun sf Q => sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧
        MallocngProcPreserved s0 sf ∧ sf.brk = s.brk ∧ sf.mem.perm = s.mem.perm ∧
        sf.physMemAvail = s.physMemAvail ∧
        (Q ⊢ tierCAllocatorMallocSuccessBody γ tp brkStart bud ivs0 req s0 sf)) := by
  refine SepWP.mono (tierCAllocatorVm_malloc_fast_complete_roots (γ := γ) hcl hCount0 hwf0 hReqMax hSc48 g hg hGsc hMetaNe hAvNe hFitSc hSc2 hSc24 hSc24M htp0 hbrkS0 hPerm0 hpc hrun hsp hsp_align hProc hcsHi hx19 hx20 hx22 hx24 hx25) ?_ (by wp_close_oom_default)
  rintro sf Q _ _ ⟨hSp, hCS, hProc, hBrk, hPerm, hPhys, hQ⟩
  exact ⟨hSp, hCS, hProc, hBrk, hPerm, hPhys, Entails.trans hQ tierCAllocatorMallocSuccessRoots_forget⟩

end CaseStudies.AlloyRlp.Proofs
