module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorMallocSlotReturn
import VerifiedLibraries.Mallocng.Proofs.PlacedAllocSlotStage1

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib ProofLib.SepLogic
open VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
set_option Elab.async false

/-- Actual malloc continuation after successful alloc_slot, through the real
indexed context loads, common unlock, stride/enframe stores, token transfer,
saved ABI restoration and full RET. The claimed-slot and current-model
invariants are the internal result obligations of the enclosing slot call. -/
theorem tierCAllocatorVm_malloc_slot_finish_roots [RlpTierCHeapPlaced]
    {γ : GhostName} {tp brkStart : BitVec 64} {bud : MallocngBudget}
    {ivs0 : List (BitVec 64 × Nat)} {req idx : Nat} {sc : Nat}
    {st0 st1 : MallocngSt} {g : GroupDesc} {s0 s : State}
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s.mem)
    (hCount0 : MallocngCountIvsWF bud ivs0 st0)
    (hCnt1 : totalLiveCount st1 = totalLiveCount st0)
    (hMetaLe1 : st1.metaAreas.length ≤ 1 + (88 + 8 * (mallocngAllocBudget true req bud).peakCount) / 101)
    (hGrp1 : Cost.GroupsGrpBound ((mallocngAllocBudget true req bud).peakCount + 6) st1.groups)
    (hNoOrph1 : MallocngNoOrphanMappings ivs0 (dynamicRootRegions st1) s0.mem s.mem)
    (hwf1 : MallocngWFInflight 1 tierCEnframeStoreAddrs.base brkStart s.brk bud.liveCost bud.peakCost st1)
    (hNoRes : st1.reservedMetas = [])
    (hsc : sc < 48) (hidx32 : idx ≤ 31)
    (hActEq : ∀ ha : sc < st1.ctx.active.length, st1.ctx.active[sc]'ha = g.metaPtr)
    (hg : g ∈ st1.groups) (hIdx : idx < g.slots.length) (hClaimed : g.slots[idx]'hIdx = .claimed)
    (hReqMax : req ≤ MallocngMaxAllocSize) (hFit0 : req + 4 ≤ g.stride)
    (hSc2 : 2 ≤ g.sc ∧ g.sc < 48 → nominalSlotCap (g.sc - 2) < max req 16)
    (hSc24 : g.sc = 24 → nominalSlotCap 23 < req)
    (hSc24M : g.sc = 24 → nominalSlotCap 23 < max req VerifiedLibraries.Mallocng.MallocngMinBlockCost)
    (hSc63 : g.sc = 63 → g.maplen * 4096 ≤ max req VerifiedLibraries.Mallocng.MallocngMinBlockCost + 8195)
    (hSc63_4115 : g.sc = 63 → g.maplen * 4096 ≤ req + 4115)
    (hZeroMm : g.isMmapped = true → ∀ a : BitVec 64, InRegion (g.slotStart idx) g.stride a → st1.byteVal a = 0#8)
    (htp0 : s0.tpidrEl0 = tp) (hbrkS0 : s0.brkStart = brkStart)
    (hpc : s.pc = tierCSlotReturnPl27.base + 768#64) (hrun : s.status = .Running)
    (hsp : s.sp = s0.sp - 80#64) (hsp_align : s0.sp &&& 15#64 = 0#64)
    (hProc : MallocngProcPreserved s0 s) (hcsHi : MallocImplUntouchedCS s0 s)
    (hx0 : s.readReg32 .x0 = BitVec.ofNat 32 idx)
    (hx19 : s.readReg64 .x19 = BitVec.ofNat 64 sc)
    (hx20 : s.readReg64 .x20 = BitVec.ofNat 64 req)
    (hx24 : s.readReg64 .x24 = pageOf tierCEnframeStoreAddrs.lock)
    (hx25 : s.readReg64 .x25 = pageOf tierCEnframeStoreAddrs.ctx) :
    SepWP (tierCSlotReturnPC27.rebase tierCSlotReturnPl27.base (fun _ => none)) (s0.readReg64 (.gpr 30#5)) s
      (MallocImplSavedRegs s0 (s0.sp - 80#64) ∗ stackFrameAt (s0.sp - 80#64) 624 ∗
       MallocngRoTablesA tierCEnframeStoreAddrs ∗
       MallocngCoreStInflightA 1 γ tierCEnframeStoreAddrs brkStart s.brk bud.liveCost bud.peakCost st1 ∗
       MallocngRuntime tierCEnframeStoreAddrs tp)
      (fun sf P_f => sf.sp = s0.sp ∧ sf.brk = s.brk ∧ sf.mem.perm = s.mem.perm ∧
        sf.physMemAvail = s.physMemAvail ∧ MallocngProcPreserved s0 sf ∧
        CalleeSavedPreserved s0 sf ∧
        (P_f ⊢ tierCAllocatorMallocSuccessRoots γ tp brkStart bud ivs0 req s0 sf (dynamicRootRegions st1))):= by
  obtain ⟨hActLen, hUseLen, hUnmLen, hBncLen, hPadLen, _⟩ := hwf1.ctx_lens
  have hPadLen7 : st1.ctx.seqPad.length = 7 := by rw [hPadLen]; rfl
  have hOps := ctxBytes_ops st1.ctx hActLen hUseLen hUnmLen hBncLen hPadLen7
  have hCtxLen : st1.ctx.toBytes.length = 928 := by
    have hFL : ∀ xs : List (BitVec 64), (xs.flatMap unpack64).length = 8 * xs.length := fun xs => by
      induction xs with | nil => rfl | cons _ _ ih => simp [ih]; omega
    simp [CtxFields.toBytes, hFL, hActLen, hUseLen, hUnmLen, hBncLen, hPadLen7]
  have hAct : ByteSlice.readLE st1.ctx.toBytes (80 + 8 * sc) 8 = g.metaPtr := by
    rw [← ByteSlice.pack64_eq_readLE_8]
    exact (hOps.2.2.1 sc hsc).trans (hActEq (by omega))
  let rest := ByteMap st1.masterDom (OwnedRwByte st1) st1.byteVal ∗
    ProtNoneByteMap st1.masterDom (OwnedProtNoneByte st1) st1.byteVal ∗
    MappedSet st1.masterDom (OwnedMappedByte st1) ∗
    MallocngCoreFixedA γ tierCEnframeStoreAddrs st1 ∗
    MallocImplSavedRegs s0 (s0.sp - 80#64) ∗ stackFrameAt (s0.sp - 80#64) 624 ∗
    MallocngRoTablesA tierCEnframeStoreAddrs ∗ MallocngRuntime tierCEnframeStoreAddrs tp
  have hret := tierCAllocatorVm_malloc_slot_return s0 s st1.ctx.toBytes sc idx st1.ctx.mmapCounter g.metaPtr
    hCtxLen hsc hidx32 hOps.1 hAct hpc hrun hProc hcsHi hx0 hx19 hx24 hx25
  refine SepWP.bind_sepPost hret (F := rest) ?_ ?_
  · rw [coreSt_eq_parts hwf1]
    dsimp only [rest]
    sep_entail
  · intro su hpcu hrunu hp
    rcases hp with ⟨hspu, hbrku, hmemu, hphysu, hprocu, hcsu, h0u, h19u, h20u, h21u, h22u, h23u⟩
    have hwfu : MallocngWFInflight 1 tierCEnframeStoreAddrs.base brkStart su.brk bud.liveCost bud.peakCost st1 :=
      hbrku.symm ▸ hwf1
    have hnou : MallocngNoOrphanMappings ivs0 (dynamicRootRegions st1) s0.mem su.mem := by
      rw [hmemu]; exact hNoOrph1
    have htail := tierCAllocatorVm_malloc_join_finish_roots (γ := γ)
      (by rw [hmemu]; exact hcl) hCount0 hCnt1 hMetaLe1 hGrp1 hnou hwfu hNoRes
      hg hIdx hClaimed hReqMax hFit0 hSc2 hSc24 hSc24M hSc63 hSc63_4115 hZeroMm
      htp0 hbrkS0 hpcu hrunu (hspu.trans hsp) hsp_align hprocu hcsu
      h0u h19u (h20u.trans hx20) h21u h22u h23u
    refine SepWP.weaken_pre ?_ (SepWP.mono htail ?_ (by wp_close_oom_default))
    · rw [coreSt_eq_parts hwfu]
      dsimp only [rest]
      sep_entail
    · intro sf Qf _ _ ⟨hspf, hbrkf, hpermf, hphysf, hprocf, hcsf, hef⟩
      exact ⟨hspf, hbrkf.trans hbrku, hpermf.trans (congrArg Memory.perm hmemu),
        hphysf.trans hphysu, hprocf, hcsf, hef⟩


/-- Original suffix interface as a projection of the exact-root result. -/
theorem tierCAllocatorVm_malloc_slot_finish [RlpTierCHeapPlaced]
    {γ : GhostName} {tp brkStart : BitVec 64} {bud : MallocngBudget}
    {ivs0 : List (BitVec 64 × Nat)} {req idx : Nat} {sc : Nat}
    {st0 st1 : MallocngSt} {g : GroupDesc} {s0 s : State}
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s.mem)
    (hCount0 : MallocngCountIvsWF bud ivs0 st0)
    (hCnt1 : totalLiveCount st1 = totalLiveCount st0)
    (hMetaLe1 : st1.metaAreas.length ≤ 1 + (88 + 8 * (mallocngAllocBudget true req bud).peakCount) / 101)
    (hGrp1 : Cost.GroupsGrpBound ((mallocngAllocBudget true req bud).peakCount + 6) st1.groups)
    (hNoOrph1 : MallocngNoOrphanMappings ivs0 (dynamicRootRegions st1) s0.mem s.mem)
    (hwf1 : MallocngWFInflight 1 tierCEnframeStoreAddrs.base brkStart s.brk bud.liveCost bud.peakCost st1)
    (hNoRes : st1.reservedMetas = [])
    (hsc : sc < 48) (hidx32 : idx ≤ 31)
    (hActEq : ∀ ha : sc < st1.ctx.active.length, st1.ctx.active[sc]'ha = g.metaPtr)
    (hg : g ∈ st1.groups) (hIdx : idx < g.slots.length) (hClaimed : g.slots[idx]'hIdx = .claimed)
    (hReqMax : req ≤ MallocngMaxAllocSize) (hFit0 : req + 4 ≤ g.stride)
    (hSc2 : 2 ≤ g.sc ∧ g.sc < 48 → nominalSlotCap (g.sc - 2) < max req 16)
    (hSc24 : g.sc = 24 → nominalSlotCap 23 < req)
    (hSc24M : g.sc = 24 → nominalSlotCap 23 < max req VerifiedLibraries.Mallocng.MallocngMinBlockCost)
    (hSc63 : g.sc = 63 → g.maplen * 4096 ≤ max req VerifiedLibraries.Mallocng.MallocngMinBlockCost + 8195)
    (hSc63_4115 : g.sc = 63 → g.maplen * 4096 ≤ req + 4115)
    (hZeroMm : g.isMmapped = true → ∀ a : BitVec 64, InRegion (g.slotStart idx) g.stride a → st1.byteVal a = 0#8)
    (htp0 : s0.tpidrEl0 = tp) (hbrkS0 : s0.brkStart = brkStart)
    (hpc : s.pc = tierCSlotReturnPl27.base + 768#64) (hrun : s.status = .Running)
    (hsp : s.sp = s0.sp - 80#64) (hsp_align : s0.sp &&& 15#64 = 0#64)
    (hProc : MallocngProcPreserved s0 s) (hcsHi : MallocImplUntouchedCS s0 s)
    (hx0 : s.readReg32 .x0 = BitVec.ofNat 32 idx)
    (hx19 : s.readReg64 .x19 = BitVec.ofNat 64 sc)
    (hx20 : s.readReg64 .x20 = BitVec.ofNat 64 req)
    (hx24 : s.readReg64 .x24 = pageOf tierCEnframeStoreAddrs.lock)
    (hx25 : s.readReg64 .x25 = pageOf tierCEnframeStoreAddrs.ctx) :
    SepWP (tierCSlotReturnPC27.rebase tierCSlotReturnPl27.base (fun _ => none)) (s0.readReg64 (.gpr 30#5)) s
      (MallocImplSavedRegs s0 (s0.sp - 80#64) ∗ stackFrameAt (s0.sp - 80#64) 624 ∗
       MallocngRoTablesA tierCEnframeStoreAddrs ∗
       MallocngCoreStInflightA 1 γ tierCEnframeStoreAddrs brkStart s.brk bud.liveCost bud.peakCost st1 ∗
       MallocngRuntime tierCEnframeStoreAddrs tp)
      (fun sf P_f => sf.sp = s0.sp ∧ sf.brk = s.brk ∧ sf.mem.perm = s.mem.perm ∧
        sf.physMemAvail = s.physMemAvail ∧ MallocngProcPreserved s0 sf ∧
        CalleeSavedPreserved s0 sf ∧
        (P_f ⊢ tierCAllocatorMallocSuccessBody γ tp brkStart bud ivs0 req s0 sf)) := by
  refine SepWP.mono (tierCAllocatorVm_malloc_slot_finish_roots (γ := γ) hcl hCount0 hCnt1 hMetaLe1 hGrp1 hNoOrph1 hwf1 hNoRes hsc hidx32 hActEq hg hIdx hClaimed hReqMax hFit0 hSc2 hSc24 hSc24M hSc63 hSc63_4115 hZeroMm htp0 hbrkS0 hpc hrun hsp hsp_align hProc hcsHi hx0 hx19 hx20 hx24 hx25) ?_
  rintro sf Q _ _ ⟨hSp, hBrk, hPerm, hPhys, hProc, hCS, hQ⟩
  exact ⟨hSp, hBrk, hPerm, hPhys, hProc, hCS,
    Entails.trans hQ tierCAllocatorMallocSuccessRoots_forget⟩

end CaseStudies.AlloyRlp.Proofs
