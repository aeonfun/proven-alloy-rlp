/-
Copyright 2026 Google LLC
All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0").
Derived from VerifiedLibraries/Mallocng/Proofs/PlacedLibcFreeProof.lean.
-/
module
public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorFreeRelease
public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorFreeModel4

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.TierCFree
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs
arm64_proof_prelude
set_option maxHeartbeats 2000000
set_option Elab.async false

/-- Reassemble the exact caller environment without hiding the current roots. -/
theorem pack_free_env [RlpTierCHeapPlaced]
    (γ : GhostName) (tp brkStart : BitVec 64) (bf : MallocngBudget)
    (ivs : List (BitVec 64 × Nat)) (st : MallocngSt) (sf : State)
    (htp : sf.tpidrEl0 = tp) (hbrks : sf.brkStart = brkStart)
    (hCnt : MallocngCountIvsWF bf ivs st) :
    MallocngRoTablesA tierCEnframeStoreAddrs ∗
      MallocngCoreStA γ tierCEnframeStoreAddrs brkStart sf.brk bf.liveCost bf.peakCost st ∗
      MallocngRuntime tierCEnframeStoreAddrs tp ⊢
    MallocngEnv mallocngIface γ tierCEnframeStoreAddrs tp brkStart bf ivs sf := by
  unfold MallocngEnv
  apply Entails.pure_right ⟨htp, hbrks⟩
  show _ ⊢ MallocngHeapImpl γ tierCEnframeStoreAddrs tp brkStart sf.brk bf ivs
  rw [MallocngHeapImpl_eq, MallocngCoreImpl_eq]
  refine Entails.trans ?_ (sepConj_mono_left (sepConj_mono_right
    (Entails.sepExists_intro (P := fun st => ⌜MallocngCountIvsWF bf ivs st⌝ ∗
      MallocngCoreStA γ tierCEnframeStoreAddrs brkStart sf.brk bf.liveCost bf.peakCost st) st)))
  rw [pure_sepConj_of_true hCnt]
  sep_entail

/-- Original nonzero-freed-mask/not-all-free branch through its atomic tests,
real metadata store and complete ABI/stack/RET. The exact current roots and
physical resources survive; branch conditions are local dispatch facts. -/
theorem free_fast_finish [RlpTierCHeapPlaced] {b : BitVec 64} (hb : b = tierCFreePl24.base)
    (γ : GhostName) (tp brkStart sp0 w5 : BitVec 64)
    (bf : MallocngBudget) (ivs0 : List (BitVec 64 × Nat))
    {st1 : MallocngSt} {g1 : GroupDesc} {idx : Nat}
    (hg1 : g1 ∈ st1.groups) (hIdx1 : idx < g1.slots.length)
    (hSlot1 : g1.slots[idx]'hIdx1 = .claimed)
    (hIdx31 : idx ≤ 31)
    (hScCases : g1.sc < 48 ∨ g1.sc = 63)
    (hSc63Last0 : g1.sc = 63 → g1.lastIdx = 0)
    (hCnt1 : MallocngCountIvsWF bf ivs0 st1)
    (hFrNe : g1.freedMask ≠ 0#32)
    (hNotAllFree : (g1.availMask ||| g1.freedMask) + (1#32 <<< idx) ≠ (2#32 <<< g1.lastIdx) - 1#32)
    (s0 s : State)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s.mem)
    (hpc : s.pc = b + 0x228#64) (hrun : s.status = .Running)
    (hsp : s.sp = sp0 - 48#64) (hsp0 : s0.sp = sp0) (hspAl0 : s0.spAligned = true)
    (htp : s.tpidrEl0 = tp) (hbrks : s.brkStart = brkStart)
    (hperm0s : s.mem.perm = s0.mem.perm) (hproc0s : MallocngProcPreserved s0 s)
    (hcs0s : CalleeSaved22_28 s0 s)
    (hw5_reg : s.readReg32 .x5 = 1#32 <<< idx)
    (hw6_reg : s.readReg32 .x6 = (2#32 <<< g1.lastIdx) - 1#32)
    (hx7_reg : s.readReg64 .x7 = tierCEnframeStoreAddrs.libc)
    (hx19_reg : s.readReg64 .x19 = g1.metaPtr)
    (hx20_reg : s.readReg64 .x20 = (BitVec.ofNat 32 idx).zeroExtend 64) :
    SepWP (tierCFreePC24.rebase b (fun _ => none)) (s0.readReg64 .lr) s
      (MallocngRoTablesA tierCEnframeStoreAddrs ∗
       MallocngCoreStInflightA 1 γ tierCEnframeStoreAddrs brkStart s.brk bf.liveCost bf.peakCost st1 ∗
       MallocngRuntime tierCEnframeStoreAddrs tp ∗
       stackFrameAt (sp0 - 48#64) 224 ∗ LibcFreeSpillSlots sp0 s0 w5)
      (fun sf Pf =>
        sf.physMemAvail = s.physMemAvail ∧ sf.mem.perm = s.mem.perm ∧ sf.brk = s.brk ∧
        MallocngProcPreserved s sf ∧ sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧
        (Pf ⊢ stackFrame s0 272 ∗ MallocngEnv mallocngIface γ tierCEnframeStoreAddrs
          tp brkStart bf ivs0 sf))
      (fun _ => ⌜False⌝) := by
  subst b
  have hw5 : (s.readReg64 (.gpr 5#5)).truncate 32 = 1#32 <<< idx := hw5_reg
  have hw6 : (s.readReg64 (.gpr 6#5)).truncate 32 = (2#32 <<< g1.lastIdx) - 1#32 := hw6_reg
  have hx7 : s.readReg64 (.gpr 7#5) = tierCEnframeStoreAddrs.libc := hx7_reg
  have hx19 : s.readReg64 (.gpr 19#5) = g1.metaPtr := hx19_reg
  have hx20 : s.readReg64 (.gpr 20#5) = (BitVec.ofNat 32 idx).zeroExtend 64 := hx20_reg
  (conv => arg 4; dsimp only [MallocngCoreStInflightA]); wp_focus_pure; intro hwf1
  have hGWf := hwf1.groups_wf g1 hg1
  have hSWf := hGWf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 idx hIdx1
  rw [hSlot1] at hSWf
  have hIdxLe : idx ≤ g1.lastIdx := by have := hGWf.2.2.1; unfold GroupDesc.cnt at this; omega
  have hAv0 : g1.availMask.getLsbD idx = false :=
    Bool.eq_false_iff.mpr fun h => by have := hSWf.2.1.mp h; cases this
  have hFr0 : g1.freedMask.getLsbD idx = false :=
    Bool.eq_false_iff.mpr fun h => by have := hSWf.2.2.1.mp h; cases this
  have hMP := freeSlot_mask_props hIdxLe hGWf.2.1
    hGWf.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hGWf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hAv0 hFr0
  have hAnd0 : (1#32 <<< idx) &&& (g1.availMask ||| g1.freedMask) = 0#32 := by
    rw [BitVec.and_comm]; exact hMP.2.1
  conv => arg 4; rw [focus_meta_of_mem_groups hwf1 hg1]
  wp_step; wp_step; wp_step; wp_step; wp_step; wp_step
  wp_if hFrZero
  · exfalso
    apply hFrNe
    have hh := congrArg (BitVec.truncate 32) hFrZero
    simpa only [arm64_norm] using hh
  · wp_step; wp_step; wp_step
    wp_if hAllEq
    · exfalso
      apply hNotAllFree
      rw [BitVec.add_comm]
      exact hAllEq
    · have hFrNe0 : g1.freedMask ≠ 0#32 := by
        intro hEq; rw [hEq] at hFrZero; simp [arm64_norm] at hFrZero
      have hNotAll : (g1.availMask ||| g1.freedMask) + (1#32 <<< idx) ≠
          (2#32 <<< g1.lastIdx) - 1#32 := by
        intro hEq; rw [BitVec.add_comm] at hEq
        exact hAllEq hEq
      have hFast := free_set_freedMask_fast hwf1 hCnt1 hg1 hIdx1 hSlot1 hScCases hSc63Last0 hFrNe0 hNotAll
      let g2 := mkFreedKeepGroup g1 idx
      let bv2 := writeBytesToMap st1.byteVal g1.metaPtr g2.metaBytes
      let st2 : MallocngSt := { st1 with groups := replaceGroupByMeta st1.groups g1.metaPtr g2, byteVal := bv2 }
      conv => arg 4; dsimp only [MallocngRuntime]; simp only [sepExists_sepConj_left, sepExists_sepConj_right]
      apply SepWP.exists_elim; intro _errnoVal
      wp_step; wp_step; wp_step; wp_step
      apply step_str32_perm_kf (ea := g1.metaPtr + 28#64) (wb := none) (val := g2.freedMask)
      · wp_norm_lhs
      · wp_norm_lhs
      · wp_close_fetch_cl
      · first | wp_norm_lhs | wp_norm_goal
      · simp only [evalAddrMode, arm64_norm, hx19]
      · simp only [arm64_norm]; exact hFast.1
      · wp_sep_access
      · wp_norm_lhs
      intro m1 hm1 hkf1
      have _hcl9 := hcl.of_keepsFrozen hkf1; clear hkf1
      try wp_norm_state
      wp_step
      let RestEp := MallocngRoTablesA tierCEnframeStoreAddrs ∗
        MallocngCoreStA γ tierCEnframeStoreAddrs brkStart s.brk bf.liveCost bf.peakCost st2 ∗
        MallocngRuntime tierCEnframeStoreAddrs tp
      refine SepWP.weaken_pre (P' := RestEp ∗ stackFrameAt (sp0 - 48#64) 224 ∗ LibcFreeSpillSlots sp0 s0 w5) ?_ ?_
      · dsimp only [RestEp, MallocngCoreStA, MallocngCoreStInflightA, MallocngRuntime]
        rw [pure_sepConj_of_true hFast.2.2.2.2.2, hFast.2.1, hFast.2.2.1, ← hFast.2.2.2.1]
        dsimp only [st2]
        sep_frame
      · refine SepWP.mono (libcFree_epilogue_ok rfl sp0 w5 RestEp s0 _
          (by simp [arm64_norm]) (by simp [arm64_norm, hrun]) (by simp [arm64_norm, hsp]) hsp0 hspAl0
          (calleeSaved22_28_trans hcs0s
            ⟨by simp [arm64_norm], by simp [arm64_norm], by simp [arm64_norm], by simp [arm64_norm],
             by simp [arm64_norm], by simp [arm64_norm], by simp [arm64_norm], by simp [calleeSavedVRegs]⟩)) ?_
        rintro sf Pf _ _ ⟨hPf, hphys_f, hmem_f, hbrk_f, hproc_f, hsp_f, hcs_f⟩
        have hbrk_sf : sf.brk = s.brk := by simpa [arm64_norm] using hbrk_f
        have hperm_sf : sf.mem.perm = s.mem.perm := by
          rw [hmem_f]; simp only [arm64_norm]; exact hm1
        have hproc0_sf : MallocngProcPreserved s0 sf :=
          procPreserved_trans' hproc0s (procPreserved_trans' ⟨rfl, rfl, rfl, rfl, rfl, rfl, by simp⟩ hproc_f)
        have htp_sf : sf.tpidrEl0 = tp := by rw [hproc_f.2.2.1]; simpa [arm64_norm] using htp
        have hbrks_sf : sf.brkStart = brkStart := by rw [hproc_f.2.2.2.1]; simpa [arm64_norm] using hbrks
        refine ⟨hphys_f, hperm_sf, hbrk_sf,
          procPreserved_trans' ⟨rfl, rfl, rfl, rfl, rfl, rfl, by simp⟩ hproc_f,
          hsp_f, hcs_f, Entails.trans hPf ?_⟩
        dsimp only [RestEp]
        rw [← hbrk_sf]
        apply Entails.trans (Q := stackFrameAt sp0 272 ∗
          (MallocngRoTablesA tierCEnframeStoreAddrs ∗
            MallocngCoreStA γ tierCEnframeStoreAddrs brkStart sf.brk bf.liveCost bf.peakCost st2 ∗
            MallocngRuntime tierCEnframeStoreAddrs tp)) (by sep_entail)
        rw [show stackFrame s0 272 = stackFrameAt sp0 272 by
          rw [stackFrameAt_eq_memRegion sp0 272]; simp only [stackFrame, hsp0]]
        exact sepConj_mono_right (pack_free_env γ tp brkStart bf ivs0 st2 sf
          htp_sf hbrks_sf hFast.2.2.2.2.1)

end CaseStudies.AlloyRlp.Proofs.TierCFree
