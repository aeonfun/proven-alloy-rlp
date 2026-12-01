/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorMallocUnlock

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib ProofLib.SepLogic VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
set_option Elab.async false

/-- Actual shared malloc tail: real unlock BL, get_stride, offset selection,
all in-band header/trailer stores, ghost-token transfer, ABI restoration and
RET. Exact physical capacity and permissions survive; full successor/current
budget/user-byte ownership is reconstructed without an allocator premise. -/
theorem tierCAllocatorVm_malloc_join_finish_roots [RlpTierCHeapPlaced]
    {γ : GhostName} {tp brkStart : BitVec 64} {bud : MallocngBudget}
    {ivs0 : List (BitVec 64 × Nat)} {req idx : Nat} {cycVal : BitVec 64}
    {st0 st1 : MallocngSt} {g : GroupDesc} {s0 s : State}
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s.mem)
    (hCount0 : MallocngCountIvsWF bud ivs0 st0)
    (hCnt1 : totalLiveCount st1 = totalLiveCount st0)
    (hMetaLe1 : st1.metaAreas.length ≤ 1 + (88 + 8 * (mallocngAllocBudget true req bud).peakCount) / 101)
    (hGrp1 : Cost.GroupsGrpBound ((mallocngAllocBudget true req bud).peakCount + 6) st1.groups)
    (hNoOrph1 : MallocngNoOrphanMappings ivs0 (dynamicRootRegions st1) s0.mem s.mem)
    (hwf1 : MallocngWFInflight 1 tierCEnframeStoreAddrs.base brkStart s.brk bud.liveCost bud.peakCost st1)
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
    (hpc : s.pc = tierCEnframePl27.base + 416#64) (hrun : s.status = .Running)
    (hsp : s.sp = s0.sp - 80#64) (hsp_align : s0.sp &&& 15#64 = 0#64)
    (hProc : MallocngProcPreserved s0 s) (hcsHi : MallocImplUntouchedCS s0 s)
    (hx0 : s.readReg64 (.gpr 0#5) = tierCEnframeStoreAddrs.lock)
    (hx19 : s.readReg64 (.gpr 19#5) = cycVal)
    (hx20 : s.readReg64 (.gpr 20#5) = BitVec.ofNat 64 req)
    (hx21 : s.readReg64 (.gpr 21#5) = BitVec.ofNat 64 idx)
    (hx22 : s.readReg64 (.gpr 22#5) = g.metaPtr)
    (hx23 : s.readReg64 (.gpr 23#5) = BitVec.ofNat 64 idx) :
    SepWP (tierCEnframePC27.rebase tierCEnframePl27.base (fun _ => none)) (s0.readReg64 (.gpr 30#5)) s
      (MallocImplSavedRegs s0 (s0.sp - 80#64) ∗ stackFrameAt (s0.sp - 80#64) 624 ∗
       MallocngRoTablesA tierCEnframeStoreAddrs ∗
       MallocngCoreStInflightA 1 γ tierCEnframeStoreAddrs brkStart s.brk bud.liveCost bud.peakCost st1 ∗
       MallocngRuntime tierCEnframeStoreAddrs tp)
      (fun sf P_f => sf.sp = s0.sp ∧ sf.brk = s.brk ∧ sf.mem.perm = s.mem.perm ∧
        sf.physMemAvail = s.physMemAvail ∧ MallocngProcPreserved s0 sf ∧
        CalleeSavedPreserved s0 sf ∧
        (P_f ⊢ tierCAllocatorMallocSuccessRoots γ tp brkStart bud ivs0 req s0 sf (dynamicRootRegions st1))):= by
  have hgw := hwf1.groups_wf g hg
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
  let roTail := (tierCEnframeStoreAddrs.debruijnFree ↦ᵣ mallocngDebruijn32Table) ∗
    (tierCEnframeStoreAddrs.medCntTab ↦ᵣ mallocngMedCntTabBytes) ∗
    (tierCEnframeStoreAddrs.smallCntTab ↦ᵣ mallocngSmallCntTabBytes) ∗
    (tierCEnframeStoreAddrs.debruijnAlloc ↦ᵣ mallocngDebruijn32Table)
  let coreRest := MallocngLiveAuth γ st1.liveMap ∗ (tierCEnframeStoreAddrs.ctx ↦ₛ st1.ctx.toBytes) ∗
    (tierCEnframeStoreAddrs.replaced ↦₃₂ 0#32) ∗ (tierCEnframeStoreAddrs.aaReplaced ↦₃₂ 0#32) ∗ ((tierCEnframeStoreAddrs.libc + 8#64) ↦₆₄ st1.auxvPtr) ∗
    MallocngAuxvState γ st1.auxvPtr st1.auxvSnap ∗ rwTail ∗
    ProtNoneByteMap st1.masterDom (OwnedProtNoneByte st1) st1.byteVal ∗
    MappedSet st1.masterDom (OwnedMappedByte st1)
  let unlockFrame := MallocImplSavedRegs s0 (s0.sp - 80#64) ∗ stackFrameAt (s0.sp - 80#64) 624 ∗
    (tierCEnframeStoreAddrs.sizeClasses ↦ᵣ sizeClassBytes) ∗ roTail ∗ ((start - 4#64) ↦ₛ slotBs) ∗ (g.metaPtr ↦ₛ g.metaBytes) ∗
    coreRest ∗ MallocngRuntime tierCEnframeStoreAddrs tp
  have hRoSplit : MallocngRoTablesA tierCEnframeStoreAddrs = ((tierCEnframeStoreAddrs.sizeClasses ↦ᵣ sizeClassBytes) ∗ roTail) := rfl
  have hPreInit : (MallocImplSavedRegs s0 (s0.sp - 80#64) ∗ stackFrameAt (s0.sp - 80#64) 624 ∗
      MallocngRoTablesA tierCEnframeStoreAddrs ∗
      MallocngCoreStInflightA 1 γ tierCEnframeStoreAddrs brkStart s.brk bud.liveCost bud.peakCost st1 ∗
      MallocngRuntime tierCEnframeStoreAddrs tp) = ((tierCEnframeStoreAddrs.lock ↦₃₂ 0#32) ∗ unlockFrame) := by
    rw [hRoSplit]
    dsimp only [MallocngCoreStInflightA, unlockFrame, coreRest, start, slotBs, rwTail]
    rw [propext ⟨fun _ => trivial, fun _ => hwf1⟩, pure_true, emp_sepConj, hExtSlot, hExtMeta]
    generalize ((g.slotStart idx - 4#64) ↦ₛ readBytesFromMap st1.byteVal (g.slotStart idx - 4#64) g.stride) = pS,
      (g.metaPtr ↦ₛ g.metaBytes) = pM,
      ByteMap st1.masterDom (fun a => (OwnedRwByte st1 a ∧ ¬ InRegion (g.slotStart idx - 4#64) g.stride a) ∧ ¬ InRegion g.metaPtr 40 a) st1.byteVal = pRw,
      (tierCEnframeStoreAddrs.ctx ↦ₛ st1.ctx.toBytes) = pCtx,
      (tierCEnframeStoreAddrs.lock ↦₃₂ 0#32) = pLk,
      (tierCEnframeStoreAddrs.replaced ↦₃₂ 0#32) = pRp,
      (tierCEnframeStoreAddrs.aaReplaced ↦₃₂ 0#32) = pAa,
      ((tierCEnframeStoreAddrs.libc + 8#64) ↦₆₄ st1.auxvPtr) = pLb,
      (tierCEnframeStoreAddrs.sizeClasses ↦ᵣ sizeClassBytes) = pSc,
      roTail = pRo, MallocngLiveAuth γ st1.liveMap = pGm, MallocngAuxvState γ st1.auxvPtr st1.auxvSnap = pAx,
      stackFrameAt (s0.sp - 80#64) 624 = pSf,
      ProtNoneByteMap st1.masterDom (OwnedProtNoneByte st1) st1.byteVal = pPn,
      MappedSet st1.masterDom (OwnedMappedByte st1) = pMp,
      MallocImplSavedRegs s0 (s0.sp - 80#64) = pSv,
      MallocngRuntime tierCEnframeStoreAddrs tp = pRt
    ac_rfl
  rw [hPreInit]
  have hSpAl : s.spAligned = true := by
    dsimp [State.spAligned]; rw [hsp]; exact sp_sub_80_aligned hsp_align
  have hunlock := tierCAllocatorVm_malloc_unlock_call s tierCEnframeStoreAddrs.lock hpc hrun hSpAl hx0 hcl
  refine heapVecU8_seq_frame hunlock (F := unlockFrame) ?_
  intro su Pu hpc_u hrun_u ⟨hsp_u, hcs_u, hProc_u, hbrk_u, hmem_u, hphys_u, he_u⟩
  apply SepWP.weaken_pre (sepConj_mono_left he_u)
  have hperm_u : su.mem.perm = s.mem.perm := congrArg Memory.perm hmem_u
  have hsp_su : su.sp = s0.sp - 80#64 := hsp_u.trans hsp
  have hbrk_su : su.brk = s.brk := hbrk_u
  have hProc_su : MallocngProcPreserved s0 su := procPres_trans hProc hProc_u
  have hcs_su : MallocImplUntouchedCS s0 su :=
    untouchedCS_step hcsHi (hcs_u.readReg64_x26) (hcs_u.readReg64_x27)
      (hcs_u.readReg64_x28) hcs_u.vregs
  have hPreG : ((tierCEnframeStoreAddrs.lock ↦₃₂ 0#32) ∗ unlockFrame) =
      ((g.metaPtr ↦ₛ g.metaBytes) ∗ (tierCEnframeStoreAddrs.sizeClasses ↦ᵣ sizeClassBytes) ∗
       (((start - 4#64) ↦ₛ slotBs) ∗ (tierCEnframeStoreAddrs.lock ↦₃₂ 0#32) ∗ MallocImplSavedRegs s0 (s0.sp - 80#64) ∗
        stackFrameAt (s0.sp - 80#64) 624 ∗ roTail ∗ coreRest ∗ MallocngRuntime tierCEnframeStoreAddrs tp)) := by
    dsimp only [unlockFrame]
    generalize ((start - 4#64) ↦ₛ slotBs) = pS, (g.metaPtr ↦ₛ g.metaBytes) = pM,
      (tierCEnframeStoreAddrs.lock ↦₃₂ 0#32) = pLk, (tierCEnframeStoreAddrs.sizeClasses ↦ᵣ sizeClassBytes) = pSc, roTail = pRo, coreRest = pCr,
      stackFrameAt (s0.sp - 80#64) 624 = pSf,
      MallocImplSavedRegs s0 (s0.sp - 80#64) = pSv, MallocngRuntime tierCEnframeStoreAddrs tp = pRt
    ac_rfl
  rw [hPreG]
  refine SepWP.seq_entails_emp
    (tierCAllocatorVm_malloc_stride (by simp [GroupDesc.metaBytes]) hPkMeta hTst0
      (fun h => ⟨(hZ h).2.1, (hZ h).2.2⟩) hNZ hpc_u hrun_u hsp_su hProc_su hcs_su
      (hcs_u.1.trans (by simpa using hx19)) (hcs_u.2.1.trans (by simpa using hx20))
      (hcs_u.2.2.1.trans (by simpa using hx21)) (hcs_u.2.2.2.1.trans (by simpa using hx22))
      (hcs_u.2.2.2.2.1.trans (by simpa using hx23))) ?_
  rintro s1 hpc1 hrun1 ⟨hsp1, hbrk1, hperm1, hphys1, hProc1, hcs1, hx4_1, hx19_1, hx20_1, hx21_1, hx22_1, hx23_1⟩
  have hPreH : ((g.metaPtr ↦ₛ g.metaBytes) ∗ (tierCEnframeStoreAddrs.sizeClasses ↦ᵣ sizeClassBytes) ∗
      (((start - 4#64) ↦ₛ slotBs) ∗ (tierCEnframeStoreAddrs.lock ↦₃₂ 0#32) ∗ MallocImplSavedRegs s0 (s0.sp - 80#64) ∗
       stackFrameAt (s0.sp - 80#64) 624 ∗ roTail ∗ coreRest ∗ MallocngRuntime tierCEnframeStoreAddrs tp)) =
      (((start - 4#64) ↦ₛ slotBs) ∗ (g.metaPtr ↦ₛ g.metaBytes) ∗
       ((tierCEnframeStoreAddrs.sizeClasses ↦ᵣ sizeClassBytes) ∗ (tierCEnframeStoreAddrs.lock ↦₃₂ 0#32) ∗ MallocImplSavedRegs s0 (s0.sp - 80#64) ∗
        stackFrameAt (s0.sp - 80#64) 624 ∗ roTail ∗ coreRest ∗ MallocngRuntime tierCEnframeStoreAddrs tp)) := by
    generalize ((start - 4#64) ↦ₛ slotBs) = pS, (g.metaPtr ↦ₛ g.metaBytes) = pM,
      (tierCEnframeStoreAddrs.lock ↦₃₂ 0#32) = pLk, (tierCEnframeStoreAddrs.sizeClasses ↦ᵣ sizeClassBytes) = pSc, roTail = pRo, coreRest = pCr,
      stackFrameAt (s0.sp - 80#64) 624 = pSf,
      MallocImplSavedRegs s0 (s0.sp - 80#64) = pSv, MallocngRuntime tierCEnframeStoreAddrs tp = pRt
    ac_rfl
  have hsc : nestedMpl.ρ "__malloc_size_classes" = tierCEnframeStoreAddrs.sizeClasses := by
    rfl
  rw [hsc, hPreH]
  refine SepWP.seq_entails_emp
    (tierCAllocatorVm_malloc_enframe_head hFit0 (readBytesFromMap_length ..) (by simp [GroupDesc.metaBytes])
      (by rw [hMemMeta]; rfl) hSlot0 hStrSubReq hStrSub4 hMadd
      hpc1 hrun1 hsp1 hProc1 hcs1 hx4_1 hx19_1 hx20_1 hx21_1 hx22_1 hx23_1) ?_
  rintro s2 hpc2 hrun2 ⟨hsp2, hbrk2, hperm2, hphys2, hProc2, hcs2, hx0_2, hx1_2, hx2_2, hx3_2, hx4_2, hx5_2, hx6_2, hx20_2, hx22_2, hx23_2⟩
  refine SepWP.seq_entails_emp
    (tierCAllocatorVm_malloc_enframe_mask hShr4 hW1Fit hpc2 hrun2 hsp2 hProc2 hcs2
      hx0_2 hx1_2 hx2_2 hx3_2 hx4_2 hx5_2 hx6_2 hx20_2 hx22_2 hx23_2) ?_
  rintro s3 hpc3 hrun3 ⟨off, hOff255, hFit, hsp3, hbrk3, hperm3, hphys3, hProc3, hcs3, hx0_3, hx1_3, hx2_3, hx4_3, hx6_3, hx20_3, hx22_3, hx23_3⟩
  have hBrk3 : s3.brk = s.brk := hbrk3.trans (hbrk2.trans (hbrk1.trans hbrk_su))
  have hPhys3 : s3.physMemAvail = s.physMemAvail := hphys3.trans (hphys2.trans (hphys1.trans hphys_u))
  have hPerm3 : s3.mem.perm = s.mem.perm := hperm3.trans (hperm2.trans (hperm1.trans hperm_u))
  have hwf3 : MallocngWFInflight 1 tierCEnframeStoreAddrs.base brkStart s3.brk bud.liveCost bud.peakCost st1 := hBrk3 ▸ hwf1
  have hNoOrph3 : MallocngNoOrphanMappings ivs0 (dynamicRootRegions st1) s0.mem s3.mem :=
    mallocngNoOrphanMappings_congr_perm rfl rfl rfl hPerm3 hNoOrph1
  have hPreF : (((start - 4#64) ↦ₛ slotBs) ∗ (g.metaPtr ↦ₛ g.metaBytes) ∗
      ((tierCEnframeStoreAddrs.sizeClasses ↦ᵣ sizeClassBytes) ∗ (tierCEnframeStoreAddrs.lock ↦₃₂ 0#32) ∗ MallocImplSavedRegs s0 (s0.sp - 80#64) ∗
       stackFrameAt (s0.sp - 80#64) 624 ∗ roTail ∗ coreRest ∗ MallocngRuntime tierCEnframeStoreAddrs tp)) =
      (MallocImplSavedRegs s0 (s0.sp - 80#64) ∗ stackFrameAt (s0.sp - 80#64) 624 ∗
       MallocngRoTablesA tierCEnframeStoreAddrs ∗
       MallocngCoreStInflightA 1 γ tierCEnframeStoreAddrs brkStart s3.brk bud.liveCost bud.peakCost st1 ∗
       MallocngRuntime tierCEnframeStoreAddrs tp) := by
    rw [hRoSplit]
    dsimp only [MallocngCoreStInflightA, coreRest, start, slotBs, rwTail]
    rw [propext ⟨fun _ => trivial, fun _ => hwf3⟩, pure_true, emp_sepConj, hExtSlot, hExtMeta]
    generalize ((g.slotStart idx - 4#64) ↦ₛ readBytesFromMap st1.byteVal (g.slotStart idx - 4#64) g.stride) = pS,
      (g.metaPtr ↦ₛ g.metaBytes) = pM,
      ByteMap st1.masterDom (fun a => (OwnedRwByte st1 a ∧ ¬ InRegion (g.slotStart idx - 4#64) g.stride a) ∧ ¬ InRegion g.metaPtr 40 a) st1.byteVal = pRw,
      (tierCEnframeStoreAddrs.ctx ↦ₛ st1.ctx.toBytes) = pCtx,
      (tierCEnframeStoreAddrs.lock ↦₃₂ 0#32) = pLk,
      (tierCEnframeStoreAddrs.replaced ↦₃₂ 0#32) = pRp,
      (tierCEnframeStoreAddrs.aaReplaced ↦₃₂ 0#32) = pAa,
      ((tierCEnframeStoreAddrs.libc + 8#64) ↦₆₄ st1.auxvPtr) = pLb,
      (tierCEnframeStoreAddrs.sizeClasses ↦ᵣ sizeClassBytes) = pSc,
      roTail = pRo, MallocngLiveAuth γ st1.liveMap = pGm, MallocngAuxvState γ st1.auxvPtr st1.auxvSnap = pAx,
      stackFrameAt (s0.sp - 80#64) 624 = pSf,
      ProtNoneByteMap st1.masterDom (OwnedProtNoneByte st1) st1.byteVal = pPn,
      MappedSet st1.masterDom (OwnedMappedByte st1) = pMp,
      MallocImplSavedRegs s0 (s0.sp - 80#64) = pSv,
      MallocngRuntime tierCEnframeStoreAddrs tp = pRt
    ac_rfl
  rw [hPreF]
  exact SepWP.mono (tierCAllocatorVm_malloc_enframe_finish_roots hCount0 hCnt1 hMetaLe1 hGrp1 hNoOrph3 hwf3 hNoRes
    hg hIdx hClaimed hReqMax hFit0 hOff255 hFit hSc2 hSc24 hSc24M hSc63 hSc63_4115 hZeroMm htp0 hbrkS0
    hpc3 hrun3 hsp3 hsp_align hProc3 hcs3 hx0_3 hx1_3 hx2_3 hx4_3 hx6_3 hx20_3 hx22_3 hx23_3)
    (fun _ _ _ _ ⟨h1, h2, h3, hp, h4, h5, h6⟩ => ⟨h1, h2.trans hBrk3, h3.trans hPerm3, hp.trans hPhys3, h4, h5, h6⟩)


/-- Original suffix interface as a projection of the exact-root result. -/
theorem tierCAllocatorVm_malloc_join_finish [RlpTierCHeapPlaced]
    {γ : GhostName} {tp brkStart : BitVec 64} {bud : MallocngBudget}
    {ivs0 : List (BitVec 64 × Nat)} {req idx : Nat} {cycVal : BitVec 64}
    {st0 st1 : MallocngSt} {g : GroupDesc} {s0 s : State}
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s.mem)
    (hCount0 : MallocngCountIvsWF bud ivs0 st0)
    (hCnt1 : totalLiveCount st1 = totalLiveCount st0)
    (hMetaLe1 : st1.metaAreas.length ≤ 1 + (88 + 8 * (mallocngAllocBudget true req bud).peakCount) / 101)
    (hGrp1 : Cost.GroupsGrpBound ((mallocngAllocBudget true req bud).peakCount + 6) st1.groups)
    (hNoOrph1 : MallocngNoOrphanMappings ivs0 (dynamicRootRegions st1) s0.mem s.mem)
    (hwf1 : MallocngWFInflight 1 tierCEnframeStoreAddrs.base brkStart s.brk bud.liveCost bud.peakCost st1)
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
    (hpc : s.pc = tierCEnframePl27.base + 416#64) (hrun : s.status = .Running)
    (hsp : s.sp = s0.sp - 80#64) (hsp_align : s0.sp &&& 15#64 = 0#64)
    (hProc : MallocngProcPreserved s0 s) (hcsHi : MallocImplUntouchedCS s0 s)
    (hx0 : s.readReg64 (.gpr 0#5) = tierCEnframeStoreAddrs.lock)
    (hx19 : s.readReg64 (.gpr 19#5) = cycVal)
    (hx20 : s.readReg64 (.gpr 20#5) = BitVec.ofNat 64 req)
    (hx21 : s.readReg64 (.gpr 21#5) = BitVec.ofNat 64 idx)
    (hx22 : s.readReg64 (.gpr 22#5) = g.metaPtr)
    (hx23 : s.readReg64 (.gpr 23#5) = BitVec.ofNat 64 idx) :
    SepWP (tierCEnframePC27.rebase tierCEnframePl27.base (fun _ => none)) (s0.readReg64 (.gpr 30#5)) s
      (MallocImplSavedRegs s0 (s0.sp - 80#64) ∗ stackFrameAt (s0.sp - 80#64) 624 ∗
       MallocngRoTablesA tierCEnframeStoreAddrs ∗
       MallocngCoreStInflightA 1 γ tierCEnframeStoreAddrs brkStart s.brk bud.liveCost bud.peakCost st1 ∗
       MallocngRuntime tierCEnframeStoreAddrs tp)
      (fun sf P_f => sf.sp = s0.sp ∧ sf.brk = s.brk ∧ sf.mem.perm = s.mem.perm ∧
        sf.physMemAvail = s.physMemAvail ∧ MallocngProcPreserved s0 sf ∧
        CalleeSavedPreserved s0 sf ∧
        (P_f ⊢ tierCAllocatorMallocSuccessBody γ tp brkStart bud ivs0 req s0 sf)) := by
  refine SepWP.mono (tierCAllocatorVm_malloc_join_finish_roots (γ := γ) hcl hCount0 hCnt1 hMetaLe1 hGrp1 hNoOrph1 hwf1 hNoRes hg hIdx hClaimed hReqMax hFit0 hSc2 hSc24 hSc24M hSc63 hSc63_4115 hZeroMm htp0 hbrkS0 hpc hrun hsp hsp_align hProc hcsHi hx0 hx19 hx20 hx21 hx22 hx23) ?_
  rintro sf Q _ _ ⟨hSp, hBrk, hPerm, hPhys, hProc, hCS, hQ⟩
  exact ⟨hSp, hBrk, hPerm, hPhys, hProc, hCS,
    Entails.trans hQ tierCAllocatorMallocSuccessRoots_forget⟩

end CaseStudies.AlloyRlp.Proofs
