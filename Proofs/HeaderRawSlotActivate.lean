module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawSlotBump
import all VerifiedLibraries.Mallocng.Proofs.PlacedAllocSlotStage1

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
set_option Elab.async false

/-! Real group activation, including actual exclusive-store retries and
complete core reseal; all physical and permission facts are retained. -/

theorem raw_slot_activate [RlpRawPlaced]
    {inflight sc : Nat} (hsc : sc < 48) {γ : GhostName} {brkStart : BitVec 64}
    {liveCost peakCost : Nat} {st : MallocngSt} {g : GroupDesc}
    (hg : g ∈ st.groups) (hScEq : g.sc = sc)
    (hHead : ∀ h1 : sc < st.ctx.active.length, st.ctx.active[sc]'h1 = g.metaPtr)
    (hAv0 : g.availMask = 0#32)
    (hActFrNe : ((2#32 <<< g.activeIdx) - 1#32) &&& g.freedMask ≠ 0#32)
    (s : State) (Frame : SepProp)
    (hpc : s.pc = rawPl26.base + allocSlotOff_activate) (hrun : s.status = .Running)
    (hx2 : s.readReg64 .x2 = g.metaPtr)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl s.mem) :
    SepWP (rawPC26.rebase rawPl26.base (fun _ => none))
      (rawPl26.base + allocSlotOff_bounces_chk) s
      (MallocngCoreStInflightA inflight γ (rawAllocatorAddrs rawMpl) brkStart s.brk liveCost peakCost st ∗ Frame)
      (fun sf P_f =>
        ∃ st1 : MallocngSt, ∃ g1 ∈ st1.groups,
          sf.status = .Running ∧ sf.sp = s.sp ∧ sf.spAligned = s.spAligned ∧
          RawSlotPureStatePres s sf ∧
          AllocSlotStPres sc st st1 ∧
          g1.metaPtr = g.metaPtr ∧ g1.sc = sc ∧ g1.availMask ≠ 0#32 ∧
          (∀ h1 : sc < st1.ctx.active.length, st1.ctx.active[sc]'h1 = g1.metaPtr) ∧
          sf.readReg64 .x2 = g1.metaPtr ∧
          sf.readReg64 .x0 = BitVec.zeroExtend 64 g1.availMask ∧
          (∀ r, r ≠ .x0 → r ≠ .x1 → r ≠ .x3 → r ≠ .x4 → r ≠ .x5 → r ≠ .x6 →
            sf.readReg64 r = s.readReg64 r) ∧
          P_f = (MallocngCoreStInflightA inflight γ (rawAllocatorAddrs rawMpl) brkStart sf.brk liveCost peakCost st1 ∗ Frame))
      (fun _ => ⌜False⌝) := by
  apply sepWP_coreSt_wf; intro hwf
  have h1 : sc < st.ctx.active.length := by rw [hwf.ctx_lens.1]; exact hsc
  obtain ⟨_, hMod8, hMBnd, _, _⟩ := meta_ownedRw_of_mem_groups hwf hg
  have hAlign28 := metaPtr_add28_aligned hMod8 hMBnd
  obtain ⟨RestAct, hBmAct⟩ := byteMap_focus_activeByte hwf hg
  obtain ⟨hg1Mem, hwf1, hCnt1, hEff1, hDyn1, hProt1, hMap1, hBmExt, hBmAbs⟩ :=
    tryAvail_activate_group_absorb hwf hsc hg hScEq (hHead h1) hAv0
  let cntMask : BitVec 32 := (2#32 <<< g.activeIdx) - 1#32
  let hiMask : BitVec 32 := -(2#32 <<< g.activeIdx)
  let newAvail : BitVec 32 := cntMask &&& g.freedMask
  let newFreed : BitVec 32 := g.freedMask &&& hiMask
  refine SepWP.seq (mid := rawPl26.base + allocSlotOff_11c)
    (Mid := fun s1 P1 =>
      s1.sp = s.sp ∧ s1.spAligned = s.spAligned ∧ RawSlotPureStatePres s s1 ∧ s1.mem = s.mem ∧
      s1.readReg64 .x0 = g.mem ∧ s1.readReg64 .x2 = g.metaPtr ∧
      s1.readReg64 .x3 = 2#64 ∧ s1.readReg64 .x5 = g.metaPtr + 28#64 ∧
      (∀ r, r ≠ .x0 → r ≠ .x3 → r ≠ .x5 → s1.readReg64 r = s.readReg64 r) ∧
      P1 = (MallocngCoreStInflightA inflight γ (rawAllocatorAddrs rawMpl) brkStart s.brk liveCost peakCost st ∗ Frame)) ?_ ?_
  · conv => arg 4; rw [coreSt_eq_parts hwf, hBmExt, GroupDesc.metaBytes_pointsTo, hAv0]; simp only [sepConj_assoc]
    dsimp only [allocSlotOff_activate, allocSlotOff_11c] at hpc ⊢
    wp_steps
    refine SepWP.done rfl (by simp [hrun])
      ⟨by simp, by simp [State.spAligned], (by simp [RawSlotPureStatePres, PureStatePres, MallocngProcPreserved]), rfl,
       by simp, by simpa using hx2, by simp, by simp,
       fun r r0 r3 r5 => ?_,
       by rw [coreSt_eq_parts hwf, hBmExt, GroupDesc.metaBytes_pointsTo, hAv0]; simp only [sepConj_assoc]⟩
    simp only [State.readReg64_setPC,
      State.readReg64_writeReg64_ne _ _ _ _ r5, State.readReg64_writeReg64_ne _ _ _ _ r3,
      State.readReg64_writeReg64_ne _ _ _ _ r0]
  · rintro s1 P1 hpc1 hrun1 ⟨hsp1, hal1, hpsp1, hmem1, hs1_0, hs1_2, hs1_3, hs1_5, hr1, rfl⟩
    refine SepWP.seq (mid := rawPl26.base + allocSlotOff_stxr_entry)
      (Mid := fun s2 P2 =>
        s2.sp = s.sp ∧ s2.spAligned = s.spAligned ∧ RawSlotPureStatePres s s2 ∧ s2.mem = s.mem ∧
        s2.readReg64 .x0 = BitVec.zeroExtend 64 cntMask ∧
        s2.readReg64 .x2 = g.metaPtr ∧
        s2.readReg64 .x3 = BitVec.zeroExtend 64 hiMask ∧
        s2.readReg64 .x5 = g.metaPtr + 28#64 ∧
        (∀ r, r ≠ .x0 → r ≠ .x3 → r ≠ .x5 → s2.readReg64 r = s.readReg64 r) ∧
        P2 = (MallocngCoreStInflightA inflight γ (rawAllocatorAddrs rawMpl) brkStart s.brk liveCost peakCost st ∗ Frame)) ?_ ?_
    · have hw1_3 : BitVec.setWidth 32 (s1.readReg64 (Reg.gpr 3#5)) = 2#32 := by simp [hs1_3]
      have hIdxNat : (g.activeByte.toNat % 4294967296 &&& 31) % 32 = g.activeByte.toNat &&& 31 := by
        have hLt4G : g.activeByte.toNat < 4294967296 := Nat.lt_trans g.activeByte.isLt (by decide)
        rw [Nat.mod_eq_of_lt hLt4G]
        have hAndLt : (g.activeByte.toNat &&& 31) < 32 := by
          rw [show (31 : Nat) = 2 ^ 5 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
          exact Nat.mod_lt _ (by decide)
        exact Nat.mod_eq_of_lt hAndLt
      conv => arg 4; rw [coreSt_eq_parts hwf, hBmAct]; simp only [sepConj_assoc]
      dsimp only [allocSlotOff_11c, allocSlotOff_stxr_entry] at hpc1 ⊢
      wp_steps
      refine SepWP.done rfl (by simp [hrun1])
        ⟨by simpa using hsp1, by simpa [State.spAligned] using hal1, hpsp1.trans (by simp [RawSlotPureStatePres, PureStatePres, MallocngProcPreserved]), hmem1,
         by simp [cntMask, GroupDesc.activeIdx, hIdxNat],
         by simpa using hs1_2,
         by simp [hiMask, GroupDesc.activeIdx, hIdxNat],
         by simpa using hs1_5,
         fun r r0 r3 r5 => ?_,
         by rw [coreSt_eq_parts hwf, hBmAct]; simp only [sepConj_assoc]⟩
      refine Eq.trans ?_ (hr1 r r0 r3 r5)
      simp only [State.readReg64_setPC,
        State.readReg64_writeReg64_ne _ _ _ _ r3, State.readReg64_writeReg64_ne _ _ _ _ r0]
    · rintro s2 P2 hpc2 hrun2 ⟨hsp2, hal2, hpsp2, hmem2, hs2_0, hs2_2, hs2_3, hs2_5, hr2, rfl⟩
      refine SepWP.seq (mid := rawPl26.base + allocSlotOff_stxr_loop)
        (Mid := fun s3 P3 =>
          s3.sp = s.sp ∧ s3.spAligned = s.spAligned ∧ RawSlotPureStatePres s s3 ∧ s3.mem = s.mem ∧
          s3.readReg64 .x0 = BitVec.zeroExtend 64 cntMask ∧
          s3.readReg64 .x1 = BitVec.zeroExtend 64 g.freedMask ∧
          s3.readReg64 .x2 = g.metaPtr ∧
          s3.readReg64 .x4 = BitVec.zeroExtend 64 newFreed ∧
          s3.readReg64 .x5 = g.metaPtr + 28#64 ∧
          (∀ r, r ≠ .x0 → r ≠ .x1 → r ≠ .x3 → r ≠ .x4 → r ≠ .x5 → s3.readReg64 r = s.readReg64 r) ∧
          P3 = (MallocngCoreStInflightA inflight γ (rawAllocatorAddrs rawMpl) brkStart s.brk liveCost peakCost st ∗ Frame)) ?_ ?_
      · have hw2_3 : BitVec.setWidth 32 (s2.readReg64 (Reg.gpr 3#5)) = hiMask := by simp [hs2_3]
        conv => arg 4; rw [coreSt_eq_parts hwf, hBmExt, GroupDesc.metaBytes_pointsTo]; simp only [sepConj_assoc]
        dsimp only [allocSlotOff_stxr_entry, allocSlotOff_stxr_loop] at hpc2 ⊢
        wp_steps
        refine SepWP.done rfl (by simp [hrun2])
          ⟨by simpa using hsp2, by simpa [State.spAligned] using hal2, hpsp2.trans (by simp [RawSlotPureStatePres, PureStatePres, MallocngProcPreserved]), hmem2,
           by simpa using hs2_0, by simp, by simpa using hs2_2,
           by simp [newFreed, hiMask], by simpa using hs2_5,
           fun r r0 r1 r3 r4 r5 => ?_,
           by rw [coreSt_eq_parts hwf, hBmExt, GroupDesc.metaBytes_pointsTo]; simp only [sepConj_assoc]⟩
        refine Eq.trans ?_ (hr2 r r0 r3 r5)
        simp only [State.readReg64_setPC,
          State.readReg64_writeReg64_ne _ _ _ _ r4, State.readReg64_writeReg64_ne _ _ _ _ r1]
      · rintro s3 P3 hpc3 hrun3 ⟨hsp3, hal3, hpsp3, hmem3, hs3_0, hs3_1, hs3_2, hs3_4, hs3_5, hr3, rfl⟩
        let RestBm := ByteMap st.masterDom (fun a => OwnedRwByte st a ∧ ¬ InRegion g.metaPtr 40 a) st.byteVal
        let StxrFrame : SepProp :=
          (g.metaPtr ↦₆₄ g.prev) ∗ ((g.metaPtr + 8#64) ↦₆₄ g.next) ∗
          ((g.metaPtr + 16#64) ↦₆₄ g.mem) ∗ ((g.metaPtr + 24#64) ↦₃₂ g.availMask) ∗
          ((g.metaPtr + 32#64) ↦₆₄ g.packedWord) ∗
          RestBm ∗
          ((rawAllocatorAddrs rawMpl).ctx ↦ₛ st.ctx.toBytes) ∗
          ProtNoneByteMap st.masterDom (OwnedProtNoneByte st) st.byteVal ∗
          MappedSet st.masterDom (OwnedMappedByte st) ∗
          MallocngCoreFixedA γ (rawAllocatorAddrs rawMpl) st ∗ Frame
        have hPreStxr : (MallocngCoreStInflightA inflight γ (rawAllocatorAddrs rawMpl) brkStart s.brk liveCost peakCost st ∗ Frame) =
            (((g.metaPtr + 28#64) ↦₃₂ g.freedMask) ∗ StxrFrame) := by
          rw [coreSt_eq_parts hwf, hBmExt, GroupDesc.metaBytes_pointsTo]
          simp only [StxrFrame, RestBm, sepConj_assoc]
          ac_rfl
        rw [hPreStxr]
        refine raw_slot_seq_loaded (hmem3 ▸ hcl)
          (raw_slot_stxr_loop (s3.exclFails.length + 1) s3
            (g.metaPtr + 28#64) g.freedMask newFreed StxrFrame (Nat.lt_succ_self _)
            hpc3 hrun3 hAlign28 hs3_5 hs3_1 hs3_4) ?_
        rintro s4 P4 hpc4 hrun4 ⟨_, hsp4, hal4, hpsp4, hperm4, hr4, rfl⟩ hcl4
        have hs4_0 : s4.readReg64 .x0 = BitVec.zeroExtend 64 cntMask := (hr4 .x0 (by decide)).trans hs3_0
        have hs4_1 : s4.readReg64 .x1 = BitVec.zeroExtend 64 g.freedMask := (hr4 .x1 (by decide)).trans hs3_1
        have hs4_2 : s4.readReg64 .x2 = g.metaPtr := (hr4 .x2 (by decide)).trans hs3_2
        have hw4_0 : BitVec.setWidth 32 (s4.readReg64 (Reg.gpr 0#5)) = cntMask := by simp [hs4_0]
        have hw4_1 : BitVec.setWidth 32 (s4.readReg64 (Reg.gpr 1#5)) = g.freedMask := by simp [hs4_1]
        conv => arg 4; simp only [StxrFrame, sepConj_assoc]
        dsimp only [allocSlotOff_act_store, allocSlotOff_bounces_chk] at hpc4 ⊢
        wp_step
        wp_str32_cl m hm hcl4 hcl5
        wp_steps
        let newSlots : List SlotState :=
          List.ofFn fun i : Fin g.slots.length =>
            if i.1 ≤ g.activeIdx ∧ g.slots[i.1]'i.2 = .freeInactive then .freeAvail else g.slots[i.1]'i.2
        let g1 : GroupDesc := { g with availMask := newAvail, freedMask := newFreed, slots := newSlots }
        let fG : GroupDesc → GroupDesc := fun u => if u.metaPtr == g.metaPtr then g1 else u
        let h2L : sc < st.activeLists.length := by rw [hwf.ctx_lens.2.2.2.2.2]; exact hsc
        let st1 : MallocngSt :=
          { st with
            ctx := { st.ctx with active := st.ctx.active.set sc g.metaPtr }
            groups := st.groups.map fG
            activeLists := st.activeLists.set sc (st.activeLists[sc]'h2L)
            byteVal := writeBytesToMap st.byteVal g.metaPtr g1.metaBytes }
        have hCtxEq : st1.ctx = st.ctx := by
          have hSetId : st.ctx.active.set sc g.metaPtr = st.ctx.active := by
            rw [← hHead h1, List.set_getElem_self]
          cases hc : st.ctx; simp [st1, hc] at hSetId ⊢; exact hSetId
        have hBrkEq : s4.brk = s.brk := (hpsp3.trans hpsp4).1.2.1
        have hwf1' : MallocngWFInflight inflight (rawAllocatorAddrs rawMpl).base brkStart s4.brk liveCost peakCost st1 :=
          hBrkEq.symm ▸ hwf1
        refine SepWP.done rfl (by simp [hrun4])
          ⟨st1, g1, hg1Mem, by simp [hrun4], by simpa using hsp4.trans hsp3,
           by simpa [State.spAligned] using hal4.trans hal3,
           (hpsp3.trans hpsp4).trans (by simp [RawSlotPureStatePres, PureStatePres, MallocngProcPreserved, hm]),
           ⟨rfl, rfl, hEff1, hCnt1, rfl, hDyn1, by simp [hCtxEq], fun _ _ _ _ => by simp [hCtxEq],
            groupsGrpMono_map_ite hg g.metaPtr rfl (Nat.le_refl _)⟩,
           rfl, hScEq, hActFrNe,
           fun h1' => by simp [st1, g1],
           by simpa using hs4_2,
           by simp [g1, newAvail, cntMask, BitVec.and_comm],
           fun r r0 r1 r3 r4 r5 r6 => ?_, ?_⟩
        · refine Eq.trans ?_ ((hr4 r r6).trans (hr3 r r0 r1 r3 r4 r5))
          simp only [State.readReg64_setPC, State.readReg64_setMem,
            State.readReg64_writeReg64_ne _ _ _ _ r0]
        · simp only [State.setPC, State.setMem, State.writeReg64] at hwf1' ⊢
          have hMetaFold : (((g.metaPtr + 28#64) ↦₃₂ newFreed) ∗
              (g.metaPtr ↦₆₄ g.prev) ∗ ((g.metaPtr + 8#64) ↦₆₄ g.next) ∗
              (g.metaPtr + 16#64) ↦₆₄ g.mem ∗ ((g.metaPtr + 24#64) ↦₃₂ newAvail) ∗
              ((g.metaPtr + 32#64) ↦₆₄ g.packedWord)) = (g.metaPtr ↦ₛ g1.metaBytes) := by
            rw [GroupDesc.metaBytes_pointsTo g.metaPtr g1]
            have hPkd : g1.packedWord = g.packedWord := rfl
            rw [hPkd]; dsimp only [g1]; ac_rfl
          have hFix : MallocngCoreFixedA γ (rawAllocatorAddrs rawMpl) st = MallocngCoreFixedA γ (rawAllocatorAddrs rawMpl) st1 := rfl
          have hCtxPts : ((rawAllocatorAddrs rawMpl).ctx ↦ₛ st.ctx.toBytes) = ((rawAllocatorAddrs rawMpl).ctx ↦ₛ st1.ctx.toBytes) := by
            rw [hCtxEq]
          dsimp only [newAvail, cntMask] at hMetaFold
          rw [coreSt_eq_parts hwf1', ← hBmAbs, ← hMetaFold, hCtxPts, hProt1, hMap1, hFix]
          dsimp only [RestBm, st1, g1, fG, newSlots, newAvail, newFreed, cntMask, hiMask]
          simp only [sepConj_assoc]; ac_rfl


end CaseStudies.AlloyRlp.Proofs.Raw
