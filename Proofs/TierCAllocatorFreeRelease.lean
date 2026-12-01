/-
Copyright 2026 Google LLC
All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0").
Derived from VerifiedLibraries/Mallocng/Proofs/PlacedLibcFreeProof.lean.
-/
module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorFreeRead
public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorFreeModel4

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.TierCFree
open ProofLib.ProgramReflection ProofLib.GenPlacedFetches
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs
arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

gen_placed_odd_sites tierCFreePC24 tierCFreeLib24 tierCFreeTree24
  tierCFree24_code_eq tierCFree24_tree_size
  via_placement tierCFreePl24 tierCFreePlaceable24 [524 → 532]

@[simp, arm64_norm, wp_norm] theorem libc_address [RlpTierCHeapPlaced] :
    tierCFreePl24.ρ "__libc" = tierCEnframeStoreAddrs.libc := rfl

@[simp, arm64_norm] theorem tierCFreePC24_rebase_fetch_0x214 [RlpTierCHeapPlaced]
    (b : BitVec 64) (X : String → Option (State → State)) :
    (tierCFreePC24.rebase b X).fetch (b + 532#64) =
      some (.addSubImm .W64 .ADD .x7 .x7
        ((lo12Of tierCEnframeStoreAddrs.libc).truncate 12) false) := by
  exact fetch_rebase_addLo12_of_placeable (w := 0x910000e7#32) (r :=
    { off := 532, kind := .addLo12, sym := "__libc" }) tierCFreePlaceable24
    (by rfl_kernel) rfl (Or.inr (by rfl_kernel))
    (hookAtOff?_rebase_of_placeable (b := b) (X := X)
      tierCFree24_code_eq tierCFree24_tree_size tierCFreePlaceable24 (by decide))
    (by rfl_kernel) rfl
    (by simpa only [libc_address] using
      (blk_target_ext_zero (lib := tierCFreeLib24) (pl := tierCFreePl24)
        (r := { off := 532, kind := .addLo12, sym := "__libc" })
        (sym := "__libc") rfl (by rfl_kernel) rfl)) rfl rfl


private theorem pointsToBytes3_split_8_16 (p : BitVec 64) (bs : List (BitVec 8)) (h : bs.length = 3) :
    ∃ (b0 : BitVec 8) (w12 : BitVec 16),
      ((p - 3#64) ↦ₛ bs) = (((p - 3#64) ↦₈ b0) ∗ ((p - 2#64) ↦₁₆ w12)) := by
  rcases bs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | _⟩⟩⟩ <;> try (simp at h)
  refine ⟨b0, b2 ++ b1, ?_⟩
  rw [show [b0, b1, b2] = [b0] ++ [b1, b2] from rfl,
    pointsToBytes_append, pointsToBytes_singleton, pointsToBytes2_eq_pointsTo16]
  simp only [List.length_cons, List.length_nil, show p - 3#64 + BitVec.ofNat 64 1 = p - 2#64 by bv_arith]

private theorem pointsTo8_16_repack_hdr3 (p : BitVec 64) :
    (((p - 3#64) ↦₈ 0xff#8) ∗ ((p - 2#64) ↦₁₆ 0#16)) = ((p - 3#64) ↦ₛ [0xff#8, 0#8, 0#8]) := by
  rw [show [0xff#8, 0#8, 0#8] = [0xff#8] ++ [0#8, 0#8] from rfl,
    pointsToBytes_append, pointsToBytes_singleton, pointsToBytes2_eq_pointsTo16]
  simp only [List.length_cons, List.length_nil, show p - 3#64 + BitVec.ofNat 64 1 = p - 2#64 by bv_arith,
    show (0#8 ++ 0#8 : BitVec 16) = 0#16 from rfl]

private theorem pointsTo_metaBytes_eq (g : GroupDesc) :
    (g.metaPtr ↦ₛ g.metaBytes) =
      ((g.metaPtr ↦₆₄ g.prev) ∗ ((g.metaPtr + 8#64) ↦₆₄ g.next) ∗
       ((g.metaPtr + 16#64) ↦₆₄ g.mem) ∗ ((g.metaPtr + 24#64) ↦₃₂ g.availMask) ∗
       ((g.metaPtr + 28#64) ↦₃₂ g.freedMask) ∗ ((g.metaPtr + 32#64) ↦₆₄ g.packedWord)) := by
  simp only [GroupDesc.metaBytes, List.append_assoc, pointsToBytes_append,
    unpack64_length, unpack32_length, ← pointsTo64_eq_pointsToBytes,
    ← pointsTo32_eq_pointsToBytes, addr_norm]

theorem focus_meta_of_mem_groups {inflight : Nat} {base brkStart brk : BitVec 64}
    {liveCost peakCost : Nat} {st : MallocngSt}
    (hwf : MallocngWFInflight inflight base brkStart brk liveCost peakCost st)
    {g : GroupDesc} (hg : g ∈ st.groups) :
    ByteMap st.masterDom (OwnedRwByte st) st.byteVal =
      (((g.metaPtr ↦₆₄ g.prev) ∗ ((g.metaPtr + 8#64) ↦₆₄ g.next) ∗
        ((g.metaPtr + 16#64) ↦₆₄ g.mem) ∗ ((g.metaPtr + 24#64) ↦₃₂ g.availMask) ∗
        ((g.metaPtr + 28#64) ↦₃₂ g.freedMask) ∗ ((g.metaPtr + 32#64) ↦₆₄ g.packedWord)) ∗
       ByteMap st.masterDom (fun a => OwnedRwByte st a ∧ ¬ InRegion g.metaPtr 40 a) st.byteVal) := by
  have hOwn := (meta_ownedRw_of_mem_groups hwf hg).2.2.2.2
  have hBytes : readBytesFromMap st.byteVal g.metaPtr 40 = g.metaBytes :=
    (hwf.groups_wf g hg).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  rw [ByteMap_extract_slice hwf.masterDom_wf.1 st.byteVal g.metaPtr (by decide : 40 ≤ 2 ^ 64)
      (fun a ha => (hOwn a ha).2) (fun a ha => (hOwn a ha).1),
    hBytes, pointsTo_metaBytes_eq]

private theorem self_lsl_idx {idx : Nat} (hIdx : idx ≤ 31) :
    (1#32 <<< (((BitVec.ofNat 32 idx).zeroExtend 64).truncate 32 % 32)) = 1#32 <<< idx ∧
    (1#32 <<< ((BitVec.ofNat 32 idx).truncate 32)) = 1#32 <<< idx := by
  have hlt : (BitVec.ofNat 32 idx).ult 32#32 = true := by
    rw [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat]; change idx % 4294967296 < 32; omega
  have hmod : idx % 32 = idx := Nat.mod_eq_of_lt (by omega)
  constructor
  · simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : idx < 4294967296), hmod]
  · rw [BitVec.truncate_eq_setWidth, BitVec.setWidth_eq, BitVec.shiftLeft_eq',
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : idx < 4294967296)]

private theorem allMask_lsl_last {lastIdx : Nat} (hLast : lastIdx ≤ 31) :
    (2#32 <<< (((BitVec.ofNat 64 lastIdx).truncate 32).toNat % 32)) - 1#32 =
      (2#32 <<< lastIdx) - 1#32 ∧
    (2#32 <<< ((BitVec.ofNat 64 lastIdx).truncate 32)) - 1#32 =
      (2#32 <<< lastIdx) - 1#32 := by
  have htr : (BitVec.ofNat 64 lastIdx).truncate 32 = BitVec.ofNat 32 lastIdx := by bv_omega
  have hmod : lastIdx % 32 = lastIdx := Nat.mod_eq_of_lt (by omega)
  constructor
  · simp [htr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : lastIdx < 4294967296), hmod]
  · rw [htr, BitVec.shiftLeft_eq', BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : lastIdx < 4294967296)]

theorem free_set_freedMask_fast {base brkStart brk : BitVec 64}
    {bf : MallocngBudget} {ivs0 : List (BitVec 64 × Nat)} {st1 : MallocngSt}
    (hwf1 : MallocngWFInflight 1 base brkStart brk bf.liveCost bf.peakCost st1)
    (hCnt1 : MallocngCountIvsWF bf ivs0 st1)
    {g1 : GroupDesc} (hg1 : g1 ∈ st1.groups) {idx : Nat} (hIdx1 : idx < g1.slots.length)
    (hSlot1 : g1.slots[idx]'hIdx1 = .claimed)
    (hScCases : g1.sc < 48 ∨ g1.sc = 63)
    (hSc63Last0 : g1.sc = 63 → g1.lastIdx = 0)
    (hFrNe0 : g1.freedMask ≠ 0#32)
    (hNotAll : (g1.availMask ||| g1.freedMask) + (1#32 <<< idx) ≠ (2#32 <<< g1.lastIdx) - 1#32) :
    let g2 := mkFreedKeepGroup g1 idx
    let bv2 := writeBytesToMap st1.byteVal g1.metaPtr g2.metaBytes
    let st2 : MallocngSt := { st1 with groups := replaceGroupByMeta st1.groups g1.metaPtr g2, byteVal := bv2 }
    (1#32 <<< idx) + g1.freedMask = g2.freedMask ∧
    ProtNoneByteMap st2.masterDom (OwnedProtNoneByte st2) st2.byteVal =
      ProtNoneByteMap st1.masterDom (OwnedProtNoneByte st1) st1.byteVal ∧
    MappedSet st2.masterDom (OwnedMappedByte st2) =
      MappedSet st1.masterDom (OwnedMappedByte st1) ∧
    (((g1.metaPtr ↦₆₄ g1.prev) ∗ ((g1.metaPtr + 8#64) ↦₆₄ g1.next) ∗
      ((g1.metaPtr + 16#64) ↦₆₄ g1.mem) ∗ ((g1.metaPtr + 24#64) ↦₃₂ g1.availMask) ∗
      ((g1.metaPtr + 28#64) ↦₃₂ g2.freedMask) ∗ ((g1.metaPtr + 32#64) ↦₆₄ g1.packedWord)) ∗
      ByteMap st1.masterDom (fun a => OwnedRwByte st1 a ∧ ¬ InRegion g1.metaPtr 40 a) st1.byteVal =
      ByteMap st2.masterDom (OwnedRwByte st2) st2.byteVal) ∧
    MallocngCountIvsWF bf ivs0 st2 ∧
    MallocngWF base brkStart brk bf.liveCost bf.peakCost st2 := by
  dsimp only []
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
  have hSc48 : g1.sc < 48 := by
    rcases hScCases with h | h63
    · exact h
    · exfalso
      have hLast0 : g1.lastIdx = 0 := hSc63Last0 h63
      have hIdx0 : idx = 0 := by omega
      have hBound : (g1.availMask ||| g1.freedMask).toNat < 2 := by
        have hB := hGWf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        simpa [GroupDesc.cnt, hLast0] using hB
      have hOrLe : g1.freedMask.toNat ≤ (g1.availMask ||| g1.freedMask).toNat := by
        have hUle : g1.freedMask.ule (g1.availMask ||| g1.freedMask) = true := by bv_robdd
        exact BitVec.ule_iff_toNat_le.mp hUle
      have hFrLt2 : g1.freedMask.ult 2#32 = true := by
        rw [BitVec.ult, decide_eq_true_eq]; change g1.freedMask.toNat < 2; omega
      have hFrBit0 : g1.freedMask.getLsbD 0 = false := hIdx0 ▸ hFr0
      have hFrEq0 : g1.freedMask = 0#32 := by revert hFrLt2 hFrBit0; bv_robdd
      exact hFrNe0 hFrEq0
  have hInAct : ∀ hScLt : g1.sc < st1.activeLists.length, g1.metaPtr ∈ st1.activeLists[g1.sc]'hScLt := by
    intro hScLt
    apply Classical.byContradiction
    intro hNotMem
    have hAct := hwf1.active_wf g1.sc (by rw [hwf1.ctx_lens.1]; exact hSc48) hScLt
    exact hFrNe0 ((hAct.2.2.2.1 g1 hg1 rfl).2 hNotMem).2.1
  have hKeep := free_set_freedMask_keep (k := 0) hwf1 hg1 hIdx1 hSlot1 hSc48 hInAct (Or.inl hNotAll)
  have hAddEq : (1#32 <<< idx) + g1.freedMask = g1.freedMask ||| (1#32 <<< idx) := by
    have hDisj : (1#32 <<< idx) &&& g1.freedMask = 0#32 := by
      have h1 : (g1.availMask ||| g1.freedMask) &&& (1#32 <<< idx) = 0#32 := hMP.2.1
      revert h1; bv_robdd
    have hOr : (1#32 <<< idx) + g1.freedMask = (1#32 <<< idx) ||| g1.freedMask := by
      revert hDisj; bv_robdd
    rw [hOr, BitVec.or_comm]
  let g2 := mkFreedKeepGroup g1 idx
  have hG2Meta : (g1.metaPtr ↦ₛ g2.metaBytes) =
      ((g1.metaPtr ↦₆₄ g1.prev) ∗ ((g1.metaPtr + 8#64) ↦₆₄ g1.next) ∗
       ((g1.metaPtr + 16#64) ↦₆₄ g1.mem) ∗ ((g1.metaPtr + 24#64) ↦₃₂ g1.availMask) ∗
       ((g1.metaPtr + 28#64) ↦₃₂ g2.freedMask) ∗ ((g1.metaPtr + 32#64) ↦₆₄ g1.packedWord)) := by
    have hp : g2.metaPtr = g1.metaPtr := rfl
    rw [← hp, pointsTo_metaBytes_eq g2]
    dsimp only [g2, mkFreedKeepGroup, GroupDesc.packedWord]
  refine ⟨hAddEq, hKeep.1, hKeep.2.1, ?_, ?_, hKeep.2.2.2.2.2.1⟩
  · rw [← hG2Meta]; exact hKeep.2.2.1
  · refine ⟨hCnt1.1, by rw [hKeep.2.2.2.2.1]; exact hCnt1.2.1, ?_, ?_⟩
    · rw [hKeep.2.2.2.1]; exact hCnt1.2.2.1
    · exact ⟨hCnt1.2.2.2.1, hCnt1.2.2.2.2.1,
        groupsGrpBound_replaceGroupByMeta hCnt1.2.2.2.2.2 hg1 _ rfl rfl⟩

theorem libcFree_epilogue_ok [RlpTierCHeapPlaced] {b : BitVec 64} (hb : b = tierCFreePl24.base)
    (sp0 w5 : BitVec 64) (Rest : SepProp) (s0 s : State)
    (hpc : s.pc = b + 0x280#64) (hrun : s.status = .Running)
    (hsp : s.sp = sp0 - 48#64) (hsp0 : s0.sp = sp0) (hspAl0 : s0.spAligned = true)
    (hcs : CalleeSaved22_28 s0 s) :
    SepWP (tierCFreePC24.rebase b (fun _ => none)) (s0.readReg64 .lr) s
      (Rest ∗ stackFrameAt (sp0 - 48#64) 224 ∗ LibcFreeSpillSlots sp0 s0 w5)
      (fun sf Pf =>
        (Pf ⊢ Rest ∗ stackFrameAt sp0 272) ∧
        sf.physMemAvail = s.physMemAvail ∧ sf.mem = s.mem ∧ sf.brk = s.brk ∧ MallocngProcPreserved s sf ∧
        sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf)
      (fun _ => ⌜False⌝) := by
  subst b
  have hspAl0' : (sp0 &&& 15#64 == 0#64) = true := by simpa [State.spAligned, hsp0] using hspAl0
  have hspAl : s.spAligned = true := by
    rw [State.spAligned, hsp]; revert hspAl0'; bv_robdd
  have ha1 : sp0 - 48#64 + 16#64 = sp0 - 32#64 := by bv_arith
  have ha2 : sp0 - 32#64 + 8#64 = sp0 - 24#64 := by bv_arith
  have ha3 : sp0 - 48#64 + 32#64 = sp0 - 16#64 := by bv_arith
  have ha4 : sp0 - 48#64 + 8#64 = sp0 - 40#64 := by bv_arith
  dsimp only [LibcFreeSpillSlots]
  wp_step; wp_step; wp_step; wp_step
  refine SepWP.done (by simp [arm64_norm]) (by simp [arm64_norm, hrun])
    ⟨?_, rfl, by simp [arm64_norm], by simp [arm64_norm],
     ⟨rfl, rfl, rfl, rfl, rfl, rfl, by simp⟩,
     by simp [arm64_norm, hsp0], ?_⟩
  · refine sepConj_mono_right ?_
    exact stackFrameAt_272_repack_48 sp0
      (s0.readReg64 (.gpr 29#5)) (s0.readReg64 (.gpr 30#5))
      (s0.readReg64 (.gpr 19#5)) (s0.readReg64 (.gpr 20#5))
      (s0.readReg64 (.gpr 21#5)) w5
  · exact ⟨by simp [arm64_norm], by simp [arm64_norm], by simp [arm64_norm],
      by simpa [arm64_norm] using hcs.1, by simpa [arm64_norm] using hcs.2.1,
      by simpa [arm64_norm] using hcs.2.2.1, by simpa [arm64_norm] using hcs.2.2.2.1,
      by simpa [arm64_norm] using hcs.2.2.2.2.1, by simpa [arm64_norm] using hcs.2.2.2.2.2.1,
      by simpa [arm64_norm] using hcs.2.2.2.2.2.2.1, by simp [arm64_norm],
      by simpa [calleeSavedVRegs] using hcs.2.2.2.2.2.2.2⟩

/-! ## Stage 2a (`+0x200` to `+0x228`): In-Band Header Clear and `.liveUser ↦ .claimed` Update -/

theorem libcFree_release_ib_ok [RlpTierCHeapPlaced] {b : BitVec 64} (hb : b = tierCFreePl24.base)
    (γ : GhostName) (brkStart p : BitVec 64) (n effCost idx : Nat)
    (bud : MallocngBudget) (ivs0 : List (BitVec 64 × Nat))
    {st : MallocngSt} {g : GroupDesc} {bs : List (BitVec 8)} {s7 : State}
    (hwf : MallocngWF tierCEnframeStoreAddrs.base brkStart s7.brk bud.liveCost bud.peakCost st)
    (hCnt : MallocngCountIvsWF bud ivs0 st)
    (hg : g ∈ st.groups) (hIdx : idx < g.slots.length)
    (hSlot : g.slots[idx]'hIdx = .liveUser p n effCost)
    (hBsLen : bs.length = n)
    (hLast31 : g.lastIdx ≤ 31) (hIdxLe : idx ≤ g.lastIdx)
    (Rest : SepProp)
    (hcl7 : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s7.mem)
    (hpc : s7.pc = b + 0x200#64) (hrun : s7.status = .Running)
    (hx0 : s7.readReg64 .x0 = p)
    (hx9 : s7.readReg64 .x9 = BitVec.ofNat 64 g.lastIdx)
    (hx19 : s7.readReg64 .x19 = g.metaPtr)
    (hx20 : s7.readReg64 .x20 = (BitVec.ofNat 32 idx).zeroExtend 64) :
    let bf := mallocngFreeBudget false n bud
    let g1 := mkReleasedGroup g idx
    let st1 := mkReleasedSt st g idx p bs
    SepWP (tierCFreePC24.rebase b (fun _ => none)) (b + 0x228#64) s7
      (MallocngRoTablesA tierCEnframeStoreAddrs ∗
       MallocngCoreStA γ tierCEnframeStoreAddrs brkStart s7.brk bud.liveCost bud.peakCost st ∗
       (p ↦ₛ bs) ∗ mallocngIface.Block γ p n ∗ Rest)
      (fun s8 P8 =>
        ∃ (hIdx1 : idx < g1.slots.length),
          g1 ∈ st1.groups ∧
          g1.slots[idx]'hIdx1 = .claimed ∧
          MallocngCountIvsWF bf ivs0 st1 ∧
          (P8 ⊢ MallocngRoTablesA tierCEnframeStoreAddrs ∗
            MallocngCoreStInflightA 1 γ tierCEnframeStoreAddrs brkStart s8.brk bf.liveCost bf.peakCost st1 ∗ Rest) ∧
          alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s8.mem ∧
          s8.physMemAvail = s7.physMemAvail ∧ s8.mem.perm = s7.mem.perm ∧ s8.brk = s7.brk ∧
          MallocngProcPreserved s7 s8 ∧
          s8.sp = s7.sp ∧ s8.spAligned = s7.spAligned ∧
          CalleeSaved22_28 s7 s8 ∧
          s8.readReg32 .x5 = 1#32 <<< idx ∧
          s8.readReg32 .x6 = (2#32 <<< g1.lastIdx) - 1#32 ∧
          s8.readReg64 .x7 = tierCEnframeStoreAddrs.libc ∧
          s8.readReg64 .x19 = g1.metaPtr ∧
          s8.readReg64 .x20 = (BitVec.ofNat 32 idx).zeroExtend 64)
      (fun _ => ⌜False⌝) := by
  intro bf g1 st1
  subst b
  have hSpat := free_release_userSlot_spatial γ hwf hg hIdx hSlot hBsLen
  have hWf1 := free_release_userSlot_wf γ hwf hCnt hg hIdx hSlot hBsLen
  have hIdx31 : idx ≤ 31 := Nat.le_trans hIdxLe hLast31
  have ⟨hSelf1, _⟩ := self_lsl_idx hIdx31
  have ⟨hAll1, _⟩ := allMask_lsl_last hLast31
  have hExt3 := ByteMap_extract_slice hwf.masterDom_wf.1 st.byteVal (p - 3#64) (by decide : 3 ≤ 2 ^ 64)
    (fun a ha => (hSpat.1 a ha).2) (fun a ha => (hSpat.1 a ha).1)
  obtain ⟨b0, w12, hSplit3⟩ :=
    pointsToBytes3_split_8_16 p (readBytesFromMap st.byteVal (p - 3#64) 3) (readBytesFromMap_length _ _ _)
  conv =>
    arg 4
    dsimp only [MallocngCoreStA, MallocngCoreStInflightA]
    rw [hExt3, hSplit3]
  wp_step; wp_step; wp_step; wp_step; wp_step; wp_step; wp_step; wp_step
  apply step_str8_perm_kf (ea := p - 3#64) (wb := none) (val := 0xff#8)
  · wp_norm_lhs
  · wp_norm_lhs
  · wp_close_fetch_cl
  · first | wp_norm_lhs | wp_norm_goal
  · simp only [evalAddrMode, arm64_norm, hx0]
  · simp [arm64_norm]
  · wp_sep_access
  · wp_norm_lhs
  intro m1 hm1 hkf1
  have hcl8a := hcl7.of_keepsFrozen hkf1; clear hkf1
  try wp_norm_state
  apply step_str16_perm_kf (ea := p - 2#64) (wb := none) (val := 0#16)
  · wp_norm_lhs
  · wp_norm_lhs
  · wp_close_fetch_cl
  · first | wp_norm_lhs | wp_norm_goal
  · simp only [evalAddrMode, arm64_norm, hx0]
  · simp [arm64_norm]
  · wp_sep_access
  · wp_norm_lhs
  intro m2 hm2 hkf2
  have hcl8 := hcl8a.of_keepsFrozen hkf2; clear hkf2
  try wp_norm_state
  let CoreRest :=
    (tierCEnframeStoreAddrs.ctx ↦ₛ st.ctx.toBytes) ∗ (tierCEnframeStoreAddrs.lock ↦₃₂ 0#32) ∗
    (tierCEnframeStoreAddrs.replaced ↦₃₂ 0#32) ∗ (tierCEnframeStoreAddrs.aaReplaced ↦₃₂ 0#32) ∗
    ((tierCEnframeStoreAddrs.libc + 8#64) ↦₆₄ st.auxvPtr) ∗ MallocngAuxvState γ st.auxvPtr st.auxvSnap ∗
    ProtNoneByteMap st.masterDom (OwnedProtNoneByte st) st.byteVal ∗
    MappedSet st.masterDom (OwnedMappedByte st)
  refine sepWP_bupd_pre
    (Q := MallocngRoTablesA tierCEnframeStoreAddrs ∗
      MallocngCoreStInflightA 1 γ tierCEnframeStoreAddrs brkStart s7.brk bf.liveCost bf.peakCost st1 ∗ Rest) ?_ ?_
  · refine Entails.trans ?_
      (Entails.trans (sepConj_mono_left hSpat.2.2.2.2)
        (Entails.trans (bupd_frame_r _ (MallocngRoTablesA tierCEnframeStoreAddrs ∗ CoreRest ∗ Rest)) (bupd_mono ?_)))
    · rw [pointsTo8_16_repack_hdr3 p]
      dsimp only [mallocngIface, CoreRest]
      rw [pure_sepConj_of_true hwf]
      sep_frame
    · dsimp only [MallocngCoreStInflightA, CoreRest, bf, st1]
      rw [pure_sepConj_of_true hWf1.2.2.2.2.1, ← hSpat.2.2.1, ← hSpat.2.2.2.1]
      dsimp only [mkReleasedSt]
      sep_frame
  · have hIdx1 : idx < g1.slots.length := by rw [hWf1.2.1]; exact hIdx
    refine SepWP.done (by simp [arm64_norm]) (by simp [arm64_norm, hrun])
      ⟨hIdx1, hWf1.1, hWf1.2.2.1 hIdx1, hWf1.2.2.2.1, Entails.refl _,
       hcl8, rfl, hm2.trans hm1, rfl,
       ⟨rfl, rfl, rfl, rfl, rfl, rfl, by simp⟩,
       by simp [arm64_norm], by simp [State.spAligned, arm64_norm],
       ⟨by simp [arm64_norm], by simp [arm64_norm], by simp [arm64_norm], by simp [arm64_norm],
        by simp [arm64_norm], by simp [arm64_norm], by simp [arm64_norm], by simp [calleeSavedVRegs]⟩,
       ?_, ?_, by simp [arm64_norm], by simp [arm64_norm, hx19, g1, mkReleasedGroup],
       by simp [arm64_norm, hx20]⟩
    · rw [← hSelf1]; simp [arm64_norm, BitVec.shiftLeft_eq']
    · have hG1Last : g1.lastIdx = g.lastIdx := rfl
      rw [hG1Last, ← hAll1]; simp [arm64_norm]


end CaseStudies.AlloyRlp.Proofs.TierCFree
