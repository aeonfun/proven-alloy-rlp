module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawSlotAvailable
import all VerifiedLibraries.Mallocng.Proofs.PlacedAllocSlotStage2

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

open ProofLib.ProgramReflection ProofLib.GenPlacedFetches

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
set_option Elab.async false

@[simp, arm64_norm] theorem raw_slot_add_116_fetch [RlpRawPlaced]
    (b : BitVec 64) (X : String → Option (State → State)) :
    (rawPC26.rebase b X).fetch (b + 116#64) =
      some (.addSubImm .W64 .ADD (.gpr 0#5) (.gpr 22#5)
        ((lo12Of (rawPl26.ρ "__malloc_context")).truncate 12) false) := by
  exact fetch_rebase_addLo12_of_placeable
    (r := {off := 116, kind := .addLo12, sym := "__malloc_context"})
    (w := 0x910002c0#32) rawPlaceable26 (by rfl_kernel) rfl
    (Or.inr (blk_relaxableAt_false_first_none (by rfl_kernel)))
    (hookAtOff?_rebase_of_placeable (b := b) (X := X)
      raw26_code_eq raw26_tree_size rawPlaceable26 (by decide))
    (by rfl_kernel) rfl
    (blk_target_ext_zero (lib := rawLib26) (pl := rawPl26)
      (sym := "__malloc_context") rfl (by rfl_kernel) rfl) rfl rfl

@[simp, arm64_norm] theorem raw_slot_add_248_fetch [RlpRawPlaced]
    (b : BitVec 64) (X : String → Option (State → State)) :
    (rawPC26.rebase b X).fetch (b + 248#64) =
      some (.addSubImm .W64 .ADD (.gpr 0#5) (.gpr 22#5)
        ((lo12Of (rawPl26.ρ "__malloc_context")).truncate 12) false) := by
  exact fetch_rebase_addLo12_of_placeable
    (r := {off := 248, kind := .addLo12, sym := "__malloc_context"})
    (w := 0x910002c0#32) rawPlaceable26 (by rfl_kernel) rfl
    (Or.inr (blk_relaxableAt_false_first_none (by rfl_kernel)))
    (hookAtOff?_rebase_of_placeable (b := b) (X := X)
      raw26_code_eq raw26_tree_size rawPlaceable26 (by decide))
    (by rfl_kernel) rfl
    (blk_target_ext_zero (lib := rawLib26) (pl := rawPl26)
      (sym := "__malloc_context") rfl (by rfl_kernel) rfl) rfl rfl

@[simp, arm64_norm] theorem raw_slot_add_312_fetch [RlpRawPlaced]
    (b : BitVec 64) (X : String → Option (State → State)) :
    (rawPC26.rebase b X).fetch (b + 312#64) =
      some (.addSubImm .W64 .ADD (.gpr 0#5) (.gpr 22#5)
        ((lo12Of (rawPl26.ρ "__malloc_context")).truncate 12) false) := by
  exact fetch_rebase_addLo12_of_placeable
    (r := {off := 312, kind := .addLo12, sym := "__malloc_context"})
    (w := 0x910002c0#32) rawPlaceable26 (by rfl_kernel) rfl
    (Or.inr (blk_relaxableAt_false_first_none (by rfl_kernel)))
    (hookAtOff?_rebase_of_placeable (b := b) (X := X)
      raw26_code_eq raw26_tree_size rawPlaceable26 (by decide))
    (by rfl_kernel) rfl
    (blk_target_ext_zero (lib := rawLib26) (pl := rawPl26)
      (sym := "__malloc_context") rfl (by rfl_kernel) rfl) rfl rfl

@[simp, arm64_norm] theorem raw_slot_add_596_fetch [RlpRawPlaced]
    (b : BitVec 64) (X : String → Option (State → State)) :
    (rawPC26.rebase b X).fetch (b + 596#64) =
      some (.addSubImm .W64 .ADD (.gpr 3#5) (.gpr 22#5)
        ((lo12Of (rawPl26.ρ "__malloc_context")).truncate 12) false) := by
  exact fetch_rebase_addLo12_of_placeable
    (r := {off := 596, kind := .addLo12, sym := "__malloc_context"})
    (w := 0x910002c3#32) rawPlaceable26 (by rfl_kernel) rfl
    (Or.inr (blk_relaxableAt_false_first_none (by rfl_kernel)))
    (hookAtOff?_rebase_of_placeable (b := b) (X := X)
      raw26_code_eq raw26_tree_size rawPlaceable26 (by decide))
    (by rfl_kernel) rfl
    (blk_target_ext_zero (lib := rawLib26) (pl := rawPl26)
      (sym := "__malloc_context") rfl (by rfl_kernel) rfl) rfl rfl

/-! Actual zero-availability dispatch: singleton dequeue, multiple-node
unlink and active-list rotation, retaining complete allocator cores and
exact physical/permission preservation. -/

theorem raw_slot_030_to_044 [RlpRawPlaced]
    {inflight : Nat} {γ : GhostName} {sp0 u19 u20 u27 u28 brkStart : BitVec 64}
    {liveCost peakCost : Nat} {st : MallocngSt} {g : GroupDesc}
    (hg : g ∈ st.groups) (hAv0 : g.availMask = 0#32)
    (s : State) (Frame : SepProp)
    (hpc : s.pc = rawPl26.base + allocSlotOff_030) (hrun : s.status = .Running)
    (hsp : s.sp = sp0 - 96#64) (hsAl : s.spAligned = true)
    (hx2 : s.readReg64 .x2 = g.metaPtr)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl s.mem) :
    SepWP (rawPC26.rebase rawPl26.base (fun _ => none))
      (rawPl26.base + allocSlotOff_044) s
      (SlotSaved4 sp0 u19 u20 u27 u28 ∗
       MallocngCoreStInflightA inflight γ (rawAllocatorAddrs rawMpl) brkStart s.brk liveCost peakCost st ∗ Frame)
      (fun sf P_f =>
        sf.status = .Running ∧ sf.sp = sp0 - 96#64 ∧ sf.spAligned = true ∧
        RawSlotPureStatePres s sf ∧
        (∀ r, r ≠ .x0 → sf.readReg64 r = s.readReg64 r) ∧
        P_f = (SlotSaved4 sp0 (s.readReg64 .x19) (s.readReg64 .x20)
          (s.readReg64 .x27) (s.readReg64 .x28) ∗
          MallocngCoreStInflightA inflight γ (rawAllocatorAddrs rawMpl) brkStart sf.brk liveCost peakCost st ∗ Frame))
      (fun _ => ⌜False⌝) := by
  conv => arg 4; rw [← sepConj_assoc, sepConj_comm (SlotSaved4 _ _ _ _ _), sepConj_assoc]
  apply sepWP_coreSt_wf; intro hwf
  have hMetaNe0 : g.metaPtr ≠ 0#64 := by
    intro h0; have hLo := (meta_ownedRw_of_mem_groups hwf hg).1; rw [h0] at hLo; simp at hLo
  obtain ⟨RestMeta, hBmMeta⟩ := byteMap_focus_meta hwf hg
  conv => arg 4; rw [coreSt_eq_parts hwf, hBmMeta, GroupDesc.metaBytes_pointsTo, hAv0]; simp only [SlotSaved4, sepConj_assoc]
  dsimp only [allocSlotOff_030, allocSlotOff_044] at hpc ⊢
  iterate 3 wp_step
  wp_stp64_cl m1 hm1 hcl hcl1
  wp_stp64_cl m2 hm2 hcl1 hcl2
  have hperm := hm2.trans hm1
  refine SepWP.done (by simp) (by simp [hrun])
    ⟨by simp [hrun], by simpa using hsp, by simpa [State.spAligned] using hsAl, (by simp [RawSlotPureStatePres, PureStatePres, MallocngProcPreserved, hperm]),
     fun r r0 => by
       simp only [State.readReg64_setPC, State.readReg64_setMem,
         State.readReg64_writeReg64_ne, ne_eq, r0, not_false_eq_true], ?_⟩
  simp only [State.setPC, State.setMem, State.writeReg64]
  conv => rhs; rw [← sepConj_assoc, sepConj_comm (SlotSaved4 _ _ _ _ _), sepConj_assoc, coreSt_eq_parts hwf, hBmMeta, GroupDesc.metaBytes_pointsTo, hAv0]; simp only [SlotSaved4, sepConj_assoc]

theorem raw_slot_030_deq_singleton_to_ag [RlpRawPlaced]
    {inflight sc : Nat} (hsc : sc < 48) {γ : GhostName}
    {sp0 u19 u20 u27 u28 brkStart : BitVec 64}
    {liveCost peakCost : Nat} {st : MallocngSt} {g : GroupDesc}
    (hg : g ∈ st.groups) (hScEq : g.sc = sc)
    (hHead : ∀ h1 : sc < st.ctx.active.length, st.ctx.active[sc]'h1 = g.metaPtr)
    (hAv0 : g.availMask = 0#32) (hFr0 : g.freedMask = 0#32) (hNxSelf : g.next = g.metaPtr)
    (s : State) (Frame : SepProp)
    (hpc : s.pc = rawPl26.base + allocSlotOff_030) (hrun : s.status = .Running)
    (hsp : s.sp = sp0 - 96#64) (hsAl : s.spAligned = true)
    (hx1 : s.readReg64 .x1 = BitVec.ofNat 64 sc + 10#64)
    (hx2 : s.readReg64 .x2 = g.metaPtr)
    (hx3 : s.readReg64 .x3 = (rawAllocatorAddrs rawMpl).ctx)
    (hx22 : s.readReg64 .x22 = Obj.pageOf (rawAllocatorAddrs rawMpl).ctx)
    (hx23 : s.readReg64 .x23 = BitVec.ofNat 64 sc)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl s.mem) :
    SepWP (rawPC26.rebase rawPl26.base (fun _ => none))
      (rawPl26.base + allocSlotOff_ag) s
      (SlotSaved4 sp0 u19 u20 u27 u28 ∗
       MallocngCoreStInflightA inflight γ (rawAllocatorAddrs rawMpl) brkStart s.brk liveCost peakCost st ∗ Frame)
      (fun sf P_f =>
        ∃ st1 : MallocngSt,
          sf.status = .Running ∧ sf.sp = sp0 - 96#64 ∧ sf.spAligned = true ∧
          RawSlotPureStatePres s sf ∧
          AllocSlotStPres sc st st1 ∧ totalClaimedSlots st1 = totalClaimedSlots st ∧
          st1.ctx.usageByClass = st.ctx.usageByClass ∧ st1.ctx.initDone = st.ctx.initDone ∧
          (∀ h1' : sc < st1.ctx.active.length, st1.ctx.active[sc]'h1' = 0#64) ∧
          (∀ r, r ≠ .x0 → r ≠ .x1 → r ≠ .x2 → r ≠ .x4 → sf.readReg64 r = s.readReg64 r) ∧
          P_f = (SlotSaved4 sp0 (s.readReg64 .x19) (s.readReg64 .x20)
            (s.readReg64 .x27) (s.readReg64 .x28) ∗
            MallocngCoreStInflightA inflight γ (rawAllocatorAddrs rawMpl) brkStart sf.brk liveCost peakCost st1 ∗ Frame))
      (fun _ => ⌜False⌝) := by
  have hf116 := raw_slot_add_116_fetch rawPl26.base (fun _ => none)
  refine raw_slot_seq_loaded hcl (raw_slot_030_to_044 hg hAv0 s Frame hpc hrun hsp hsAl hx2 hcl) ?_
  rintro s1 P1 hpc1 hrun1 ⟨_, hsp1, hal1, hpsp1, hr1, rfl⟩ hcl1
  conv => arg 4; rw [← sepConj_assoc, sepConj_comm (SlotSaved4 _ _ _ _ _), sepConj_assoc]
  apply sepWP_coreSt_wf; intro hwf
  have h1 : sc < st.ctx.active.length := by rw [hwf.ctx_lens.1]; exact hsc
  obtain ⟨hwf1, hCnt1, hEff1, hDyn1, hPn1, hMp1, hBmFoc, hBmAbs⟩ :=
    tryAvail_dequeue_singleton_absorb hwf hsc hg hScEq (hHead h1) hAv0 hFr0 hNxSelf
  obtain ⟨RestAct, hCtxFoc, hCtxAbs⟩ := ctx_focus_active (rawAllocatorAddrs rawMpl).ctx st.ctx hwf.ctx_lens.1 hsc 0#64
  have hActAddr := active_slot_addr_eq (rawAllocatorAddrs rawMpl).ctx hsc
  have hs1_1 : s1.readReg64 .x1 = BitVec.ofNat 64 sc + 10#64 := (hr1 .x1 (by decide)).trans hx1
  have hs1_2 : s1.readReg64 .x2 = g.metaPtr := (hr1 .x2 (by decide)).trans hx2
  have hs1_3 : s1.readReg64 .x3 = (rawAllocatorAddrs rawMpl).ctx := (hr1 .x3 (by decide)).trans hx3
  have hs1_22 : s1.readReg64 .x22 = Obj.pageOf (rawAllocatorAddrs rawMpl).ctx := (hr1 .x22 (by decide)).trans hx22
  have hs1_23 : s1.readReg64 .x23 = BitVec.ofNat 64 sc := (hr1 .x23 (by decide)).trans hx23
  conv => arg 4; rw [coreSt_eq_parts hwf, hCtxFoc, hBmFoc, GroupDesc.metaBytes_pointsTo, hFr0, hNxSelf]; simp only [sepConj_assoc]
  dsimp only [allocSlotOff_044, allocSlotOff_ag] at hpc1 ⊢
  iterate 5 wp_step
  wp_str64_cl m1 hm1 hcl1 hcl2
  iterate 3 wp_step
  wp_stp64_cl m2 hm2 hcl2 hcl3
  wp_steps
  have hperm := hm2.trans hm1
  let g' : GroupDesc := { g with prev := 0#64, next := 0#64 }
  let fG : GroupDesc → GroupDesc := fun u => if u.metaPtr == g.metaPtr then g' else u
  let st1 : MallocngSt :=
    { st with
      ctx := { st.ctx with active := st.ctx.active.set sc 0#64 }
      groups := st.groups.map fG
      activeLists := st.activeLists.set sc []
      byteVal := writeBytesToMap st.byteVal g.metaPtr g'.metaBytes }
  refine SepWP.done (by simp) (by simp [hrun1])
    ⟨st1, by simp [hrun1], by simpa using hsp1, by simpa [State.spAligned] using hal1,
     hpsp1.trans (by simp [RawSlotPureStatePres, PureStatePres, MallocngProcPreserved, hperm]),
     ⟨rfl, rfl, hEff1, hCnt1, rfl, hDyn1, by simp [st1],
      fun k hk hk1 _ => List.getElem_set_ne (by omega : sc ≠ k) hk1,
      groupsGrpMono_map_ite hg g.metaPtr rfl (Nat.le_refl _)⟩,
     by
       show (List.map _ (List.map fG st.groups)).sum = (List.map _ st.groups).sum
       rw [List.map_map]; congr 1; apply List.map_congr_left; intro u hu
       dsimp only [Function.comp, fG]; split
       · rename_i hm; rw [mem_groups_eq_of_metaPtr hwf.groups_nodup.1 hu hg (beq_iff_eq.mp hm)]
       · rfl,
     rfl, rfl, fun h1' => by simp [st1],
     fun r r0 r1 r2 r4 => by
       refine Eq.trans ?_ (hr1 r r0)
       simp only [State.readReg64_setPC, State.readReg64_setMem, State.readReg64_setPState,
         State.readReg64_writeReg64_ne, ne_eq, r0, r1, r2, r4, not_false_eq_true], ?_⟩
  simp only [State.setPC, State.setMem, State.setPState, State.writeReg64] at hwf1 ⊢
  have hFix : MallocngCoreFixedA γ (rawAllocatorAddrs rawMpl) st = MallocngCoreFixedA γ (rawAllocatorAddrs rawMpl) st1 := rfl
  (conv => rhs; rw [← sepConj_assoc, sepConj_comm (SlotSaved4 _ _ _ _ _), sepConj_assoc, coreSt_eq_parts hwf1, ← hCtxAbs, ← hBmAbs, ← hPn1, ← hMp1, ← hFix]; dsimp only [g']; rw [GroupDesc.metaBytes_pointsTo, hFr0]; simp only [sepConj_assoc]); rfl

theorem raw_slot_030_slow_to_a8 [RlpRawPlaced]
    {inflight sc : Nat} (hsc : sc < 48) {γ : GhostName}
    {sp0 u19 u20 u27 u28 brkStart : BitVec 64}
    {liveCost peakCost : Nat} {st : MallocngSt} {g : GroupDesc}
    (hg : g ∈ st.groups) (hScEq : g.sc = sc)
    (hHead : ∀ h1 : sc < st.ctx.active.length, st.ctx.active[sc]'h1 = g.metaPtr)
    (hAv0 : g.availMask = 0#32) (hSlow : g.freedMask ≠ 0#32 ∨ g.next ≠ g.metaPtr)
    (s : State) (Frame : SepProp)
    (hpc : s.pc = rawPl26.base + allocSlotOff_030) (hrun : s.status = .Running)
    (hsp : s.sp = sp0 - 96#64) (hsAl : s.spAligned = true)
    (hx1 : s.readReg64 .x1 = BitVec.ofNat 64 sc + 10#64)
    (hx2 : s.readReg64 .x2 = g.metaPtr)
    (hx3 : s.readReg64 .x3 = (rawAllocatorAddrs rawMpl).ctx)
    (hx22 : s.readReg64 .x22 = Obj.pageOf (rawAllocatorAddrs rawMpl).ctx)
    (hx23 : s.readReg64 .x23 = BitVec.ofNat 64 sc)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl s.mem) :
    SepWP (rawPC26.rebase rawPl26.base (fun _ => none))
      (rawPl26.base + allocSlotOff_a8) s
      (SlotSaved4 sp0 u19 u20 u27 u28 ∗
       MallocngCoreStInflightA inflight γ (rawAllocatorAddrs rawMpl) brkStart s.brk liveCost peakCost st ∗ Frame)
      (fun sf P_f =>
        ∃ st1 : MallocngSt, ∃ g1 ∈ st1.groups,
          sf.status = .Running ∧ sf.sp = sp0 - 96#64 ∧ sf.spAligned = true ∧
          RawSlotPureStatePres s sf ∧
          AllocSlotStPres sc st st1 ∧
          g1.sc = sc ∧ g1.availMask = 0#32 ∧ g1.freedMask ≠ 0#32 ∧
          (∀ h1' : sc < st1.ctx.active.length, st1.ctx.active[sc]'h1' = g1.metaPtr) ∧
          sf.readReg64 .x2 = g1.metaPtr ∧
          (∀ r, r ≠ .x0 → r ≠ .x1 → r ≠ .x2 → r ≠ .x4 → sf.readReg64 r = s.readReg64 r) ∧
          P_f = (SlotSaved4 sp0 (s.readReg64 .x19) (s.readReg64 .x20)
            (s.readReg64 .x27) (s.readReg64 .x28) ∗
            MallocngCoreStInflightA inflight γ (rawAllocatorAddrs rawMpl) brkStart sf.brk liveCost peakCost st1 ∗ Frame))
      (fun _ => ⌜False⌝) := by
  have hf116 := raw_slot_add_116_fetch rawPl26.base (fun _ => none)
  refine raw_slot_seq_loaded hcl (raw_slot_030_to_044 hg hAv0 s Frame hpc hrun hsp hsAl hx2 hcl) ?_
  rintro s1 P1 hpc1 hrun1 ⟨_, hsp1, hal1, hpsp1, hr1, rfl⟩ hcl1
  conv => arg 4; rw [← sepConj_assoc, sepConj_comm (SlotSaved4 _ _ _ _ _), sepConj_assoc]
  apply sepWP_coreSt_wf; intro hwf
  have h1 : sc < st.ctx.active.length := by rw [hwf.ctx_lens.1]; exact hsc
  have hHead1 := hHead h1
  obtain ⟨RestAct, hCtxFoc, hCtxAbs⟩ := ctx_focus_active (rawAllocatorAddrs rawMpl).ctx st.ctx hwf.ctx_lens.1 hsc g.next
  have hActAddr := active_slot_addr_eq (rawAllocatorAddrs rawMpl).ctx hsc
  have hs1_1 : s1.readReg64 .x1 = BitVec.ofNat 64 sc + 10#64 := (hr1 .x1 (by decide)).trans hx1
  have hs1_2 : s1.readReg64 .x2 = g.metaPtr := (hr1 .x2 (by decide)).trans hx2
  have hs1_3 : s1.readReg64 .x3 = (rawAllocatorAddrs rawMpl).ctx := (hr1 .x3 (by decide)).trans hx3
  have hs1_22 : s1.readReg64 .x22 = Obj.pageOf (rawAllocatorAddrs rawMpl).ctx := (hr1 .x22 (by decide)).trans hx22
  have hs1_23 : s1.readReg64 .x23 = BitVec.ofNat 64 sc := (hr1 .x23 (by decide)).trans hx23
  dsimp only [allocSlotOff_044, allocSlotOff_a8] at hpc1 ⊢
  by_cases hFr0 : g.freedMask = 0#32
  · have hNxNe : g.next ≠ g.metaPtr := hSlow.resolve_left (fun h => h hFr0)
    have hNeSelf : g.metaPtr ≠ g.next := hNxNe.symm
    obtain ⟨gNext, gPrev, msTl, _, hgNxM, hgNxNe, _, hgPvM, hgPvNe, hGNxNe0, _, _,
      hg1Mem, hg1Meta, hg1Sc, hg1Av0, hg1FrNe, hwf1, hCnt1, hEff1, hDyn1, hPn1, hMp1, hCaseEq, hCaseNe⟩ :=
      tryAvail_dequeue_multi_absorb hwf hsc hg hScEq hHead1 hAv0 hFr0 hNxNe
    let fG : GroupDesc → GroupDesc := fun u =>
      if u.metaPtr == g.metaPtr then { u with prev := 0#64, next := 0#64 }
      else { u with
        prev := if u.metaPtr == g.next then g.prev else u.prev
        next := if u.metaPtr == g.prev then g.next else u.next }
    let bv1 :=
      if g.prev = g.next then
        writeBytesToMap (writeBytesToMap st.byteVal gNext.metaPtr (fG gNext).metaBytes)
          g.metaPtr (fG g).metaBytes
      else
        writeBytesToMap
          (writeBytesToMap (writeBytesToMap st.byteVal gPrev.metaPtr (fG gPrev).metaBytes)
            gNext.metaPtr (fG gNext).metaBytes)
          g.metaPtr (fG g).metaBytes
    let st1 : MallocngSt :=
      { st with
        ctx := { st.ctx with active := st.ctx.active.set sc g.next }
        groups := st.groups.map fG
        activeLists := st.activeLists.set sc (g.next :: msTl)
        byteVal := bv1 }
    have hFgG : fG g = { g with prev := 0#64, next := 0#64 } := by dsimp only [fG]; simp
    have hNxNeM : (gNext.metaPtr == g.metaPtr) = false :=
      beq_false_of_ne (by rw [hgNxM]; exact hNxNe)
    have hEqNx : (gNext.metaPtr == g.next) = true := by simp [hgNxM]
    dsimp only [fG] at hFgG
    by_cases hPN : g.prev = g.next
    · obtain ⟨_, hBmFoc2, hBmAbs2⟩ := hCaseEq hPN
      have hEqPvNx : (gNext.metaPtr == g.prev) = true := by simp [hgNxM, hPN]
      have hFgNx : fG gNext = { gNext with prev := g.next, next := g.next } := by
        dsimp only [fG]; simp only [hNxNeM, Bool.false_eq_true, ↓reduceIte, hEqNx, hPN]
      dsimp only [fG] at hFgNx
      conv => arg 4; rw [coreSt_eq_parts hwf, hCtxFoc, hHead1, hBmFoc2, GroupDesc.metaBytes_pointsTo, GroupDesc.metaBytes_pointsTo, hgNxM, hFr0, hPN]; simp only [sepConj_assoc]
      iterate 5 wp_step
      wp_simp_pre [hNeSelf]
      wp_step
      wp_str64_cl m1 hm1 hcl1 hcl2
      wp_step
      wp_str64_cl m2 hm2 hcl2 hcl3
      iterate 4 wp_step
      wp_str64_cl m3 hm3 hcl3 hcl4
      iterate 3 wp_step
      wp_stp64_cl m4 hm4 hcl4 hcl5
      wp_steps
      have hperm := hm4.trans (hm3.trans (hm2.trans hm1))
      refine SepWP.done (by simp) (by simp [hrun1])
        ⟨st1, fG gNext, hg1Mem, by simp [hrun1], by simpa using hsp1, by simpa [State.spAligned] using hal1,
         hpsp1.trans (by simp [RawSlotPureStatePres, PureStatePres, MallocngProcPreserved, hperm]),
         ⟨rfl, rfl, hEff1, hCnt1, rfl, hDyn1, by simp [st1],
          fun k hk hk1 _ => List.getElem_set_ne (by omega : sc ≠ k) hk1,
          groupsGrpMono_map fG fun u _ => by dsimp only [fG]; split <;> exact ⟨rfl, Nat.le_refl _⟩⟩,
         hg1Sc, hg1Av0, hg1FrNe,
         fun h1' => (by simp [st1] : (st1.ctx.active[sc]'h1') = g.next).trans hg1Meta.symm,
         (by simp : _ = g.next).trans hg1Meta.symm,
         fun r r0 r1 r2 r4 => by
           refine Eq.trans ?_ (hr1 r r0)
           simp only [State.readReg64_setPC, State.readReg64_setMem, State.readReg64_setPState,
             State.readReg64_writeReg64_ne, ne_eq, r0, r1, r2, r4, not_false_eq_true], ?_⟩
      simp only [State.setPC, State.setMem, State.setPState, State.writeReg64] at hwf1 ⊢
      have hFix : MallocngCoreFixedA γ (rawAllocatorAddrs rawMpl) st = MallocngCoreFixedA γ (rawAllocatorAddrs rawMpl) st1 := rfl
      (conv => rhs; rw [← sepConj_assoc, sepConj_comm (SlotSaved4 _ _ _ _ _), sepConj_assoc, coreSt_eq_parts hwf1, ← hCtxAbs, ← hBmAbs2, ← hPn1, ← hMp1, ← hFix]; dsimp only; rw [hFgG, hFgNx]; simp only [GroupDesc.metaBytes_pointsTo, hgNxM, hFr0, sepConj_assoc]); rfl
    · obtain ⟨_, hBmFoc3, hBmAbs3⟩ := hCaseNe hPN
      have hPvNeG : g.prev ≠ g.metaPtr := fun hE => hgPvNe (mem_groups_eq_of_metaPtr hwf.groups_nodup.1 ‹gPrev ∈ st.groups› hg (hgPvM.trans hE))
      have hPvNeM : (gPrev.metaPtr == g.metaPtr) = false := beq_false_of_ne (hgPvM ▸ hPvNeG)
      have hNxNePv' : (gNext.metaPtr == g.prev) = false := beq_false_of_ne (by rw [hgNxM]; exact Ne.symm hPN)
      have hEqPv : (gPrev.metaPtr == g.prev) = true := by simp [hgPvM]
      have hPvNeNx' : (gPrev.metaPtr == g.next) = false := beq_false_of_ne (by rw [hgPvM]; exact hPN)
      have hFgNx : fG gNext = { gNext with prev := g.prev } := by
        dsimp only [fG]; simp only [hNxNeM, Bool.false_eq_true, ↓reduceIte, hEqNx, hNxNePv']
      have hFgPv : fG gPrev = { gPrev with next := g.next } := by
        dsimp only [fG]; simp only [hPvNeM, Bool.false_eq_true, ↓reduceIte, hPvNeNx', hEqPv]
      dsimp only [fG] at hFgNx hFgPv
      conv => arg 4; rw [coreSt_eq_parts hwf, hCtxFoc, hHead1, hBmFoc3, GroupDesc.metaBytes_pointsTo, GroupDesc.metaBytes_pointsTo, GroupDesc.metaBytes_pointsTo, hgNxM, hgPvM, hFr0]; simp only [sepConj_assoc]
      iterate 5 wp_step
      wp_simp_pre [hNeSelf]
      wp_step
      wp_str64_cl m1 hm1 hcl1 hcl2
      wp_step
      wp_str64_cl m2 hm2 hcl2 hcl3
      iterate 4 wp_step
      wp_str64_cl m3 hm3 hcl3 hcl4
      iterate 3 wp_step
      wp_stp64_cl m4 hm4 hcl4 hcl5
      wp_steps
      have hperm := hm4.trans (hm3.trans (hm2.trans hm1))
      refine SepWP.done (by simp) (by simp [hrun1])
        ⟨st1, fG gNext, hg1Mem, by simp [hrun1], by simpa using hsp1, by simpa [State.spAligned] using hal1,
         hpsp1.trans (by simp [RawSlotPureStatePres, PureStatePres, MallocngProcPreserved, hperm]),
         ⟨rfl, rfl, hEff1, hCnt1, rfl, hDyn1, by simp [st1],
          fun k hk hk1 _ => List.getElem_set_ne (by omega : sc ≠ k) hk1,
          groupsGrpMono_map fG fun u _ => by dsimp only [fG]; split <;> exact ⟨rfl, Nat.le_refl _⟩⟩,
         hg1Sc, hg1Av0, hg1FrNe,
         fun h1' => (by simp [st1] : (st1.ctx.active[sc]'h1') = g.next).trans hg1Meta.symm,
         (by simp : _ = g.next).trans hg1Meta.symm,
         fun r r0 r1 r2 r4 => by
           refine Eq.trans ?_ (hr1 r r0)
           simp only [State.readReg64_setPC, State.readReg64_setMem, State.readReg64_setPState,
             State.readReg64_writeReg64_ne, ne_eq, r0, r1, r2, r4, not_false_eq_true], ?_⟩
      simp only [State.setPC, State.setMem, State.setPState, State.writeReg64] at hwf1 ⊢
      have hFix : MallocngCoreFixedA γ (rawAllocatorAddrs rawMpl) st = MallocngCoreFixedA γ (rawAllocatorAddrs rawMpl) st1 := rfl
      (conv => rhs; rw [← sepConj_assoc, sepConj_comm (SlotSaved4 _ _ _ _ _), sepConj_assoc, coreSt_eq_parts hwf1, ← hCtxAbs, ← hBmAbs3, ← hPn1, ← hMp1, ← hFix]; dsimp only; rw [hFgG, hFgNx, hFgPv]; simp only [GroupDesc.metaBytes_pointsTo, hgNxM, hgPvM, hFr0, sepConj_assoc]); rfl
  · obtain ⟨hwfRot, g1, hg1Mem, hg1Meta, hg1Sc, hg1Av0, hg1FrNe, _⟩ :=
      tryAvail_rotate_wf hwf hsc hg hScEq hHead1 hAv0 hFr0
    obtain ⟨RestMeta, hBmMeta⟩ := byteMap_focus_meta hwf hg
    conv => arg 4; rw [coreSt_eq_parts hwf, hCtxFoc, hBmMeta, GroupDesc.metaBytes_pointsTo]; simp only [sepConj_assoc]
    iterate 4 wp_step
    wp_str64_cl m1 hm1 hcl1 hcl2
    wp_steps
    have hperm := hm1
    let h2 : sc < st.activeLists.length := by rw [hwf.ctx_lens.2.2.2.2.2]; exact hsc
    let st1 : MallocngSt :=
      { st with
        ctx := { st.ctx with active := st.ctx.active.set sc g.next }
        activeLists := st.activeLists.set sc ((st.activeLists[sc]'h2).tail ++ [g.metaPtr]) }
    refine SepWP.done (by simp) (by simp [hrun1])
      ⟨st1, g1, hg1Mem, by simp [hrun1], by simpa using hsp1, by simpa [State.spAligned] using hal1,
       hpsp1.trans (by simp [RawSlotPureStatePres, PureStatePres, MallocngProcPreserved, hperm]),
       ⟨rfl, rfl, rfl, rfl, rfl, rfl, by simp [st1],
        fun k hk hk1 _ => List.getElem_set_ne (by omega : sc ≠ k) hk1, Cost.GroupsGrpMono.refl _⟩,
       hg1Sc, hg1Av0, hg1FrNe, fun h1' => by simp [st1, hg1Meta], by simp [hg1Meta],
       fun r r0 r1 r2 r4 => by
         refine Eq.trans ?_ (hr1 r r0)
         simp only [State.readReg64_setPC, State.readReg64_setMem,
           State.readReg64_writeReg64_ne, ne_eq, r0, r2, r4, not_false_eq_true], ?_⟩
    simp only [State.setPC, State.setMem, State.writeReg64] at hwfRot ⊢
    have hFix : MallocngCoreFixedA γ (rawAllocatorAddrs rawMpl) st = MallocngCoreFixedA γ (rawAllocatorAddrs rawMpl) st1 := rfl
    have hBmEq : ByteMap st.masterDom (OwnedRwByte st) st.byteVal =
        ByteMap st1.masterDom (OwnedRwByte st1) st1.byteVal := rfl
    have hProtEq : ProtNoneByteMap st.masterDom (OwnedProtNoneByte st) st.byteVal =
        ProtNoneByteMap st1.masterDom (OwnedProtNoneByte st1) st1.byteVal := rfl
    have hMapEq : MappedSet st.masterDom (OwnedMappedByte st) =
        MappedSet st1.masterDom (OwnedMappedByte st1) := rfl
    conv => rhs; rw [← sepConj_assoc, sepConj_comm (SlotSaved4 _ _ _ _ _), sepConj_assoc, coreSt_eq_parts hwfRot, ← hCtxAbs, ← hBmEq, hBmMeta, GroupDesc.metaBytes_pointsTo, ← hProtEq, ← hMapEq, ← hFix]; simp only [sepConj_assoc]


end CaseStudies.AlloyRlp.Proofs.Raw
