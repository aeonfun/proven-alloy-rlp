module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawSlotFastPop
public import VerifiedLibraries.Mallocng.Proofs.PlacedAllocSlotProof
import all VerifiedLibraries.Mallocng.Proofs.PlacedAllocSlotProof

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
set_option Elab.async false

/-- Pure caller fields shared by concrete alloc_slot return proofs. -/
def RawSlotFullFields
    (sc req peakCount : Nat) (st0 st' : MallocngSt) (s0 sf : State) (idx : Nat) : Prop :=
  MallocngProcPreserved s0 sf ∧ st'.reservedMetas = st0.reservedMetas ∧ st'.liveMap = st0.liveMap ∧
     totalLiveEffCost st' = totalLiveEffCost st0 ∧ totalLiveCount st' = totalLiveCount st0 ∧
     st'.metaAreas.length ≤ max st0.metaAreas.length (1 + (88 + 8 * peakCount) / 101) ∧
     (∀ k : Nat, k < sc → ∀ hk1 : k < st'.ctx.active.length, ∀ hk0 : k < st0.ctx.active.length,
       st'.ctx.active[k]'hk1 = st0.ctx.active[k]'hk0) ∧
     sf.readReg32 .x0 = BitVec.ofNat 32 idx ∧ idx ≤ 31 ∧
     (∃ g ∈ st'.groups, ∃ hAct : sc < st'.ctx.active.length, ∃ hIdx : idx < g.slots.length,
       g.sc = sc ∧ req + 4 ≤ g.stride ∧ g.metaPtr = st'.ctx.active[sc]'hAct ∧ g.slots[idx]'hIdx = .claimed ∧
       (g.isMmapped = true → ∀ a : BitVec 64, InRegion (g.slotStart idx) g.stride a → st'.byteVal a = 0#8)) ∧
     MallocngNoOrphanMappings (dynamicRootRegions st0) (dynamicRootRegions st') s0.mem sf.mem ∧
     MallocngMappedDelta (2 * (allocSlotDepthBound sc + 1)) (allocSlotPlacedByteBound sc peakCount) s0.mem sf.mem ∧
     (totalClaimedSlots st0 = 0 → ∀ U : Nat, peakCount ≤ U →
       Cost.GroupsGrpBound U st0.groups → Cost.GroupsGrpBound U st'.groups)

/-- Internal concrete alloc_slot return vocabulary. It retains the full
stock caller fields, exact core and stack, at the actual Tier C placement.
This is not a change to any reviewed decoder or allocator contract. -/
abbrev rawSlotFullPostProp [RlpRawPlaced]
    (sc req inflight : Nat) (γ : GhostName) (tp brkStart : BitVec 64)
    (liveCost peakCost peakCount : Nat) (st0 : MallocngSt) (s0 sf : State) : SepProp :=
  ∃∗ st' : MallocngSt, ∃∗ idx : Nat,
    ⌜MallocngProcPreserved s0 sf ∧ st'.reservedMetas = st0.reservedMetas ∧ st'.liveMap = st0.liveMap ∧
     totalLiveEffCost st' = totalLiveEffCost st0 ∧ totalLiveCount st' = totalLiveCount st0 ∧
     st'.metaAreas.length ≤ max st0.metaAreas.length (1 + (88 + 8 * peakCount) / 101) ∧
     (∀ k : Nat, k < sc → ∀ hk1 : k < st'.ctx.active.length, ∀ hk0 : k < st0.ctx.active.length,
       st'.ctx.active[k]'hk1 = st0.ctx.active[k]'hk0) ∧
     sf.readReg32 .x0 = BitVec.ofNat 32 idx ∧ idx ≤ 31 ∧
     (∃ g ∈ st'.groups, ∃ hAct : sc < st'.ctx.active.length, ∃ hIdx : idx < g.slots.length,
       g.sc = sc ∧ req + 4 ≤ g.stride ∧ g.metaPtr = st'.ctx.active[sc]'hAct ∧ g.slots[idx]'hIdx = .claimed ∧
       (g.isMmapped = true → ∀ a : BitVec 64, InRegion (g.slotStart idx) g.stride a → st'.byteVal a = 0#8)) ∧
     MallocngNoOrphanMappings (dynamicRootRegions st0) (dynamicRootRegions st') s0.mem sf.mem ∧
     MallocngMappedDelta (2 * (allocSlotDepthBound sc + 1)) (allocSlotPlacedByteBound sc peakCount) s0.mem sf.mem ∧
     (totalClaimedSlots st0 = 0 → ∀ U : Nat, peakCount ≤ U →
       Cost.GroupsGrpBound U st0.groups → Cost.GroupsGrpBound U st'.groups)⌝ ∗
    stackFrame s0 ((allocSlotDepthBound sc + 1) * 96 + 224) ∗ MallocngRoTablesA (rawAllocatorAddrs rawMpl) ∗
    MallocngRuntime (rawAllocatorAddrs rawMpl) tp ∗ MallocngCoreStInflightA (inflight + 1) γ (rawAllocatorAddrs rawMpl) brkStart sf.brk liveCost peakCost st'

theorem raw_slot_fast_pop_full [RlpRawPlaced]
    {sc req inflight : Nat} (hsc : sc < 48) (hReq : req ≤ nominalSlotCap sc)
    {γ : GhostName} {tp brkStart v19 v20 v27 v28 : BitVec 64}
    {liveCost peakCost peakCount : Nat}
    {st0 st : MallocngSt} {g : GroupDesc}
    (hg : g ∈ st.groups) (hScEq : g.sc = sc)
    (hHead : ∀ h1 : sc < st.ctx.active.length, st.ctx.active[sc]'h1 = g.metaPtr)
    (hAvNe : g.availMask ≠ 0#32) (hPres : AllocSlotStPres sc st0 st)
    (s0 s : State)
    (hpc : s.pc = rawPl26.base + allocSlotOff_fast_pop) (hrun : s.status = .Running)
    (hsp : s.sp = s0.sp - 96#64) (hsAl : s.spAligned = true)
    (hpsp : RawSlotPureStatePres s0 s) (hperm : s.mem.perm = s0.mem.perm)
    (hw0 : s.readReg32 .x0 = g.availMask) (hx2 : s.readReg64 .x2 = g.metaPtr)
    (hx19 : s.readReg64 .x19 = s0.readReg64 .x19) (hx20 : s.readReg64 .x20 = s0.readReg64 .x20)
    (hx27 : s.readReg64 .x27 = s0.readReg64 .x27) (hx28 : s.readReg64 .x28 = s0.readReg64 .x28)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl s.mem) :
    SepWP (rawPC26.rebase rawPl26.base (fun _ => none)) (s0.readReg64 .x30) s
      (SlotSaved8 s0.sp (s0.readReg64 .x29) (s0.readReg64 .x30)
        (s0.readReg64 .x21) (s0.readReg64 .x22) (s0.readReg64 .x23) (s0.readReg64 .x24)
        (s0.readReg64 .x25) (s0.readReg64 .x26) ∗
       MallocngRoTablesA (rawAllocatorAddrs rawMpl) ∗
       MallocngCoreStInflightA inflight γ (rawAllocatorAddrs rawMpl) brkStart s.brk liveCost peakCost st ∗
       (SlotSaved4 s0.sp v19 v20 v27 v28 ∗
        stackFrameAt (s0.sp - 96#64) (allocSlotDepthBound sc * 96 + 224) ∗
        MallocngRuntime (rawAllocatorAddrs rawMpl) tp))
      (fun sf Q => RawSlotPureStatePres s0 sf ∧
        (Q ⊢ rawSlotFullPostProp sc req inflight γ tp brkStart liveCost peakCost peakCount st0 s0 sf) ∧
        sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf)
      (fun _ => ⌜False⌝) := by
  refine SepWP.mono
    (raw_slot_fast_pop_ret hsc hReq hg hScEq hHead hAvNe s _
      hpc hrun hsp hsAl hw0 hx2 hcl) ?_
  rintro sf P_f _ _ ⟨st1, idx, _, hsp_f, _, hpsp_f, hRes1, hLive1, hEff1, hCnt1, hMa1, hDyn1,
    hAct1, hGM1, hx0_f, hIdxLe, hGrpEx, h19f, h20f, h21f, h22f, h23f, h24f, h25f, h26f, h27f, h28f,
    h29f, _, hPf⟩
  have hpsp0 : RawSlotPureStatePres s0 sf := hpsp.trans hpsp_f
  have hperm0 : sf.mem.perm = s0.mem.perm := hpsp_f.2.2.trans hperm
  refine ⟨hpsp0, ?_, hsp_f, calleeSaved_of_epilogue (h19f.trans hx19) (h20f.trans hx20)
    h21f h22f h23f h24f h25f h26f (h27f.trans hx27) (h28f.trans hx28) h29f hpsp0.1.2.2⟩
  subst hPf
  refine Entails.trans ?_ (Entails.sepExists_intro st1)
  refine Entails.trans ?_ (Entails.sepExists_intro idx)
  have hPure :
      MallocngProcPreserved s0 sf ∧ st1.reservedMetas = st0.reservedMetas ∧
      st1.liveMap = st0.liveMap ∧ totalLiveEffCost st1 = totalLiveEffCost st0 ∧
      totalLiveCount st1 = totalLiveCount st0 ∧
      st1.metaAreas.length ≤ max st0.metaAreas.length (1 + (88 + 8 * peakCount) / 101) ∧
      (∀ k : Nat, k < sc → ∀ hk1 : k < st1.ctx.active.length, ∀ hk0 : k < st0.ctx.active.length,
        st1.ctx.active[k]'hk1 = st0.ctx.active[k]'hk0) ∧
      sf.readReg32 .x0 = BitVec.ofNat 32 idx ∧ idx ≤ 31 ∧
      (∃ g' ∈ st1.groups, ∃ hAct : sc < st1.ctx.active.length, ∃ hIdx : idx < g'.slots.length,
        g'.sc = sc ∧ req + 4 ≤ g'.stride ∧ g'.metaPtr = st1.ctx.active[sc]'hAct ∧
        g'.slots[idx]'hIdx = .claimed ∧
        (g'.isMmapped = true → ∀ a : BitVec 64, InRegion (g'.slotStart idx) g'.stride a → st1.byteVal a = 0#8)) ∧
      MallocngNoOrphanMappings (dynamicRootRegions st0) (dynamicRootRegions st1) s0.mem sf.mem ∧
      MallocngMappedDelta (2 * (allocSlotDepthBound sc + 1)) (allocSlotPlacedByteBound sc peakCount) s0.mem sf.mem ∧
      (totalClaimedSlots st0 = 0 → ∀ U : Nat, peakCount ≤ U →
        Cost.GroupsGrpBound U st0.groups → Cost.GroupsGrpBound U st1.groups) := by
    refine ⟨hpsp0.1.1, hRes1.trans hPres.1, hLive1.trans hPres.2.1, hEff1.trans hPres.2.2.1,
      hCnt1.trans hPres.2.2.2.1,
      by rw [hMa1, hPres.2.2.2.2.1]; exact Nat.le_max_left _ _,
      fun k hk hk1 hk0 => ?_, hx0_f, hIdxLe, hGrpEx,
      mallocngNoOrphanMappings_of_perm_eq (hDyn1.trans hPres.2.2.2.2.2.1) hperm0,
      mappedDelta_of_perm_eq hperm0,
      fun _ U _ hU => hGM1 U (hPres.2.2.2.2.2.2.2.2 U hU)⟩
    have hk_st : k < st.ctx.active.length := hAct1 ▸ hk1
    simpa [hAct1] using hPres.2.2.2.2.2.2.2.1 k hk hk_st hk0
  rw [pure_sepConj_of_true hPure]
  have hJoin := saved12_rejoin_stackFrame s0 sc
    (s0.readReg64 .x29) (s0.readReg64 .x30) v19 v20
    (s0.readReg64 .x21) (s0.readReg64 .x22) (s0.readReg64 .x23) (s0.readReg64 .x24)
    (s0.readReg64 .x25) (s0.readReg64 .x26) v27 v28
  have hS12 :
      (SlotSaved8 s0.sp (s0.readReg64 .x29) (s0.readReg64 .x30)
        (s0.readReg64 .x21) (s0.readReg64 .x22) (s0.readReg64 .x23) (s0.readReg64 .x24)
        (s0.readReg64 .x25) (s0.readReg64 .x26) ∗
       SlotSaved4 s0.sp v19 v20 v27 v28) =
      AllocSlotSaved12 s0.sp (s0.readReg64 .x29) (s0.readReg64 .x30)
        v19 v20 (s0.readReg64 .x21) (s0.readReg64 .x22)
        (s0.readReg64 .x23) (s0.readReg64 .x24) (s0.readReg64 .x25) (s0.readReg64 .x26)
        v27 v28 := by
    rw [sepConj_comm (SlotSaved8 _ _ _ _ _ _ _ _ _), ← slotSaved12_eq_8_4]; rfl
  refine Entails.trans (Entails.of_eq ?_) (sepConj_mono_left hJoin)
  rw [← hS12]
  generalize SlotSaved8 s0.sp (s0.readReg64 .x29) (s0.readReg64 .x30)
    (s0.readReg64 .x21) (s0.readReg64 .x22) (s0.readReg64 .x23) (s0.readReg64 .x24)
    (s0.readReg64 .x25) (s0.readReg64 .x26) = S8
  generalize SlotSaved4 s0.sp v19 v20 v27 v28 = S4
  generalize stackFrameAt (s0.sp - 96#64) (allocSlotDepthBound sc * 96 + 224) = ST
  generalize MallocngRoTablesA (rawAllocatorAddrs rawMpl) = RO
  generalize MallocngRuntime (rawAllocatorAddrs rawMpl) tp = RT
  generalize MallocngCoreStInflightA (inflight + 1) γ (rawAllocatorAddrs rawMpl) brkStart sf.brk liveCost peakCost st1 = CS1
  ac_rfl


end CaseStudies.AlloyRlp.Proofs.Raw
