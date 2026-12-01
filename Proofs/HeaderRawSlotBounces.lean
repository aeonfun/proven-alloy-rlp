module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawSlotScan
import all VerifiedLibraries.Mallocng.Proofs.PlacedAllocSlotStage2

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
set_option Elab.async false

/-! Actual bounces-byte update and restoration of the four extra saves. -/

theorem raw_slot_bounces_tail [RlpRawPlaced]
    {inflight sc : Nat} (hsc : sc < 48) {γ : GhostName}
    {sp0 r19 r20 r27 r28 brkStart : BitVec 64}
    {liveCost peakCost : Nat} {st : MallocngSt} {g : GroupDesc}
    (hg : g ∈ st.groups) (hScEq : g.sc = sc)
    (s : State) (Frame : SepProp)
    (hpc : s.pc = rawPl26.base + allocSlotOff_bounces_chk) (hrun : s.status = .Running)
    (hsp : s.sp = sp0 - 96#64) (hsAl : s.spAligned = true)
    (hx2 : s.readReg64 .x2 = g.metaPtr)
    (hx22 : s.readReg64 .x22 = Obj.pageOf (rawAllocatorAddrs rawMpl).ctx)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl s.mem) :
    SepWP (rawPC26.rebase rawPl26.base (fun _ => none))
      (rawPl26.base + allocSlotOff_fast_pop) s
      (SlotSaved4 sp0 r19 r20 r27 r28 ∗
       MallocngCoreStInflightA inflight γ (rawAllocatorAddrs rawMpl) brkStart s.brk liveCost peakCost st ∗ Frame)
      (fun sf P_f =>
        ∃ st1 : MallocngSt,
          sf.status = .Running ∧ sf.sp = sp0 - 96#64 ∧ sf.spAligned = true ∧
          RawSlotPureStatePres s sf ∧
          AllocSlotStPres sc st st1 ∧
          st1.groups = st.groups ∧ st1.ctx.active = st.ctx.active ∧
          sf.readReg64 .x0 = s.readReg64 .x0 ∧ sf.readReg64 .x2 = g.metaPtr ∧
          sf.readReg64 .x19 = r19 ∧ sf.readReg64 .x20 = r20 ∧
          sf.readReg64 .x27 = r27 ∧ sf.readReg64 .x28 = r28 ∧
          P_f = (SlotSaved4 sp0 r19 r20 r27 r28 ∗
            MallocngCoreStInflightA inflight γ (rawAllocatorAddrs rawMpl) brkStart sf.brk liveCost peakCost st1 ∗ Frame))
      (fun _ => ⌜False⌝) := by
  have hf596 := raw_slot_add_596_fetch rawPl26.base (fun _ => none)
  conv => arg 4; rw [← sepConj_assoc, sepConj_comm (SlotSaved4 _ _ _ _ _), sepConj_assoc]
  apply sepWP_coreSt_wf; intro hwf
  obtain ⟨hLast, hMapLt⟩ := group_lastIdx_maplen_bounds hwf hg
  obtain ⟨RestMeta, hBmMeta⟩ := byteMap_focus_meta hwf hg
  have hPkdSc := (GroupDesc.packedWord_fields g hLast (by omega) hMapLt).2.2.2
  refine SepWP.seq (mid := rawPl26.base + allocSlotOff_1f4)
    (Mid := fun s1 P1 =>
      s1.sp = sp0 - 96#64 ∧ s1.spAligned = true ∧ RawSlotPureStatePres s s1 ∧ s1.mem = s.mem ∧
      s1.readReg64 .x0 = s.readReg64 .x0 ∧
      s1.readReg64 .x1 = BitVec.ofNat 64 sc ∧
      s1.readReg64 .x2 = g.metaPtr ∧
      s1.readReg64 .x22 = Obj.pageOf (rawAllocatorAddrs rawMpl).ctx ∧
      P1 = (MallocngCoreStInflightA inflight γ (rawAllocatorAddrs rawMpl) brkStart s.brk liveCost peakCost st ∗
        SlotSaved4 sp0 r19 r20 r27 r28 ∗ Frame)) ?_ ?_
  · conv => arg 4; rw [coreSt_eq_parts hwf, hBmMeta, GroupDesc.metaBytes_pointsTo]; simp only [sepConj_assoc]; rw [split_m32 g.metaPtr g.packedWord]; simp only [sepConj_assoc]
    dsimp only [allocSlotOff_bounces_chk, allocSlotOff_1f4] at hpc ⊢
    wp_steps
    refine SepWP.done rfl (by simp [hrun])
      ⟨by simpa using hsp, by simpa [State.spAligned] using hsAl, (by simp [RawSlotPureStatePres, PureStatePres, MallocngProcPreserved]), rfl,
       by simp, by simp [← hScEq], by simpa using hx2, by simpa using hx22, ?_⟩
    conv => rhs; rw [coreSt_eq_parts hwf, hBmMeta, GroupDesc.metaBytes_pointsTo]; simp only [sepConj_assoc]; rw [split_m32 g.metaPtr g.packedWord]; simp only [sepConj_assoc]
  · rintro s1 P1 hpc1 hrun1 ⟨hsp1, hal1, hpsp1, hmem1, hs1_0, hs1_1, hs1_2, hs1_22, rfl⟩
    have hcl1 : alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl s1.mem := hmem1 ▸ hcl
    have hTruncSc : BitVec.setWidth 32 (BitVec.ofNat 64 sc) = BitVec.ofNat 32 sc := by bv_omega
    dsimp only [allocSlotOff_1f4, allocSlotOff_fast_pop] at hpc1 ⊢
    wp_steps
    wp_if hLs
    · obtain ⟨hBncIff, hBncProps⟩ := bounces_bv_props (rawAllocatorAddrs rawMpl).ctx hsc
      obtain ⟨hScLo, hScHi⟩ := hBncIff.mp hLs
      obtain ⟨hk32, hBncAddr⟩ := hBncProps hScLo hScHi
      have hkB : sc - 7 < st.ctx.bounces.length := hwf.ctx_lens.2.2.2.1 ▸ hk32
      obtain ⟨RestBnc, hCtxFoc, hCtxAbs⟩ :=
        ctx_focus_bounces (rawAllocatorAddrs rawMpl).ctx st.ctx hwf.ctx_lens.1 hwf.ctx_lens.2.1
          hwf.ctx_lens.2.2.1 hwf.ctx_lens.2.2.2.1 hk32 ((st.ctx.bounces[sc - 7]'hkB) - 1#8)
      by_cases hBz : st.ctx.bounces[sc - 7]'hkB = 0#8
      · have hCtxFoc0 : ((rawAllocatorAddrs rawMpl).ctx ↦ₛ st.ctx.toBytes) =
            ((((rawAllocatorAddrs rawMpl).ctx + 880#64 + BitVec.ofNat 64 (sc - 7)) ↦₈ 0#8) ∗ RestBnc) := by
          simpa [hBz] using hCtxFoc
        conv => arg 4; rw [coreSt_eq_parts hwf, hCtxFoc0]; simp only [SlotSaved4, sepConj_assoc]
        wp_steps
        have hBrkEq : s1.brk = s.brk := hpsp1.1.2.1
        have hwf' : MallocngWFInflight inflight (rawAllocatorAddrs rawMpl).base brkStart s1.brk liveCost peakCost st :=
          hBrkEq.symm ▸ hwf
        refine SepWP.done rfl (by simp [hrun1])
          ⟨st, by simp [hrun1], by simpa using hsp1, by simpa [State.spAligned] using hal1,
           hpsp1.trans (by simp [RawSlotPureStatePres, PureStatePres, MallocngProcPreserved]), AllocSlotStPres.rfl, rfl, rfl,
           by simpa using hs1_0, by simpa using hs1_2,
           by simp, by simp, by simp, by simp, ?_⟩
        simp only [State.setPC, State.setPState, State.writeReg64] at hwf' ⊢
        conv => rhs; rw [← sepConj_assoc, sepConj_comm (SlotSaved4 _ _ _ _ _), sepConj_assoc, coreSt_eq_parts hwf', hCtxFoc0]; simp only [SlotSaved4, sepConj_assoc]
      · have hwf1 := tryAvail_dec_bounces_wf hwf hg hk32 hBz
        conv => arg 4; rw [coreSt_eq_parts hwf, hCtxFoc]; simp only [SlotSaved4, sepConj_assoc]
        iterate 5 wp_step
        wp_str8_cl m hm hcl1 hcl2
        wp_steps
        let st1 : MallocngSt :=
          { st with ctx := { st.ctx with bounces := st.ctx.bounces.set (sc - 7) ((st.ctx.bounces[sc - 7]'hkB) - 1#8) } }
        have hBrkEq : s1.brk = s.brk := hpsp1.1.2.1
        have hwf1' : MallocngWFInflight inflight (rawAllocatorAddrs rawMpl).base brkStart s1.brk liveCost peakCost st1 :=
          hBrkEq.symm ▸ hwf1
        refine SepWP.done rfl (by simp [hrun1])
          ⟨st1, by simp [hrun1], by simpa using hsp1, by simpa [State.spAligned] using hal1,
           hpsp1.trans (by simp [RawSlotPureStatePres, PureStatePres, MallocngProcPreserved, hm]),
           ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ _ _ => rfl, Cost.GroupsGrpMono.refl _⟩,
           rfl, rfl,
           by simpa using hs1_0, by simpa using hs1_2,
           by simp, by simp, by simp, by simp, ?_⟩
        simp only [State.setPC, State.setMem, State.setPState, State.writeReg64] at hwf1' ⊢
        have hFix : MallocngCoreFixedA γ (rawAllocatorAddrs rawMpl) st = MallocngCoreFixedA γ (rawAllocatorAddrs rawMpl) st1 := rfl
        have hBmEq : ByteMap st.masterDom (OwnedRwByte st) st.byteVal =
            ByteMap st1.masterDom (OwnedRwByte st1) st1.byteVal := rfl
        have hProtEq : ProtNoneByteMap st.masterDom (OwnedProtNoneByte st) st.byteVal =
            ProtNoneByteMap st1.masterDom (OwnedProtNoneByte st1) st1.byteVal := rfl
        have hMapEq : MappedSet st.masterDom (OwnedMappedByte st) =
            MappedSet st1.masterDom (OwnedMappedByte st1) := rfl
        rw [sub1_w32_byte]
        conv => rhs; rw [← sepConj_assoc, sepConj_comm (SlotSaved4 _ _ _ _ _), sepConj_assoc, coreSt_eq_parts hwf1', ← hCtxAbs, ← hBmEq, ← hProtEq, ← hMapEq, ← hFix]; dsimp only [st1]; simp only [SlotSaved4, sepConj_assoc]
    · conv => arg 4; simp only [SlotSaved4, sepConj_assoc]
      wp_steps
      have hBrkEq : s1.brk = s.brk := hpsp1.1.2.1
      refine SepWP.done rfl (by simp [hrun1])
        ⟨st, by simp [hrun1], by simpa using hsp1, by simpa [State.spAligned] using hal1,
         hpsp1.trans (by simp [RawSlotPureStatePres, PureStatePres, MallocngProcPreserved]), AllocSlotStPres.rfl, rfl, rfl,
         by simpa using hs1_0, by simpa using hs1_2,
         by simp, by simp, by simp, by simp, ?_⟩
      simp only [State.setPC, State.setPState, State.writeReg64, hBrkEq]
      simp only [SlotSaved4, sepConj_assoc]
      generalize MallocngCoreStInflightA inflight γ (rawAllocatorAddrs rawMpl) brkStart s.brk liveCost peakCost st = CS
      ac_rfl


end CaseStudies.AlloyRlp.Proofs.Raw
