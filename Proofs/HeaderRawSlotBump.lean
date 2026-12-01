module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawSlotAtomic
import all VerifiedLibraries.Mallocng.Proofs.PlacedAllocSlotStage1

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
set_option Elab.async false

theorem raw_slot_resolve_size_classes [RlpRawPlaced] :
    alloyRlpTierCHeapMultiLib.resolve rawMpl "__malloc_size_classes" =
      (rawAllocatorAddrs rawMpl).sizeClasses := by
  rw [raw_allocator_addrs]
  have hl : lookupBlockSym "__malloc_size_classes" alloyRlpTierCHeapMultiLib.blocks = none := by decide
  simp [MultiPlacedLib.resolve, hl, heapMallocngAddrs, mallocngAddrsOfPlacement]

@[simp, arm64_norm, wp_norm] theorem raw_slot_size_classes_addr [RlpRawPlaced] :
    rawPl26.ρ "__malloc_size_classes" = (rawAllocatorAddrs rawMpl).sizeClasses :=
  raw_slot_resolve_size_classes

/-- Isolated readonly table load, so the load is proved without unfolding
unrelated allocator-core assertions while searching for its cell. -/
theorem raw_slot_stride_load [RlpRawPlaced] (s : State) (table index : BitVec 64)
    (v : BitVec 16) (F : SepProp)
    (hpc : s.pc = rawPl26.base + 356#64) (hrun : s.status = .Running)
    (hx0 : s.readReg64 .x0 = table) (hx1 : s.readReg64 .x1 = index) :
    SepWP (rawPC26.rebase rawPl26.base (fun _ => none)) (rawPl26.base + 360#64) s
      (((table + (index <<< 1)) ↦₁₆ᵣ v) ∗ F)
      (sepPost (fun sf => sf =
        (s.writeReg64 .x6 (BitVec.zeroExtend 64 v)).setPC (rawPl26.base + 360#64))
        (((table + (index <<< 1)) ↦₁₆ᵣ v) ∗ F)) := by
  wp_steps
  wp_done

theorem raw_slot_pageSpan_loop [RlpRawPlaced]
    {fuel : Nat} {stride cnt span cntF spanF : BitVec 32}
    (hps : pageSpanSteps stride fuel cnt span = some (cntF, spanF))
    (s : State) (Frame : SepProp)
    (hpc : s.pc = rawPl26.base + allocSlotOff_ps_body) (hrun : s.status = .Running)
    (hw6 : s.readReg32 .x6 = stride)
    (hw3 : s.readReg32 .x3 = cnt)
    (hw1 : s.readReg32 .x1 = span) :
    SepWP (rawPC26.rebase rawPl26.base (fun _ => none))
      (rawPl26.base + allocSlotOff_ps_done) s Frame
      (fun sf P_f =>
        sf.status = .Running ∧ sf.sp = s.sp ∧ sf.spAligned = s.spAligned ∧
        RawSlotPureStatePres s sf ∧ sf.mem = s.mem ∧
        sf.readReg32 .x3 = cntF ∧
        (∀ r, r ≠ .x0 → r ≠ .x1 → r ≠ .x2 → r ≠ .x3 → sf.readReg64 r = s.readReg64 r) ∧
        P_f = Frame)
      (fun _ => ⌜False⌝) := by
  induction fuel generalizing cnt span s with
  | zero => simp [pageSpanSteps] at hps
  | succ fuel ih =>
    have hw6' : BitVec.setWidth 32 (s.readReg64 (Reg.gpr 6#5)) = stride := hw6
    have hw3' : BitVec.setWidth 32 (s.readReg64 (Reg.gpr 3#5)) = cnt := hw3
    have hw1' : BitVec.setWidth 32 (s.readReg64 (Reg.gpr 1#5)) = span := hw1
    simp only [pageSpanSteps] at hps
    dsimp only [allocSlotOff_ps_body, allocSlotOff_ps_done] at hpc ⊢
    wp_sym_steps
    wp_if hle
    · have hCond : ((stride + span - 1#32) ^^^ span).slt 4096#32 = true := by
        rw [← pageSpan_cond_eq]; exact hle
      simp only [hCond, ↓reduceIte] at hps
      refine SepWP.seq (mid := rawPl26.base + allocSlotOff_ps_body)
        (Mid := fun sj Pj =>
          sj.sp = s.sp ∧ sj.spAligned = s.spAligned ∧ RawSlotPureStatePres s sj ∧ sj.mem = s.mem ∧
          sj.readReg32 .x6 = stride ∧ sj.readReg32 .x3 = cnt + 1#32 ∧
          sj.readReg32 .x1 = stride + span ∧
          (∀ r, r ≠ .x0 → r ≠ .x1 → r ≠ .x2 → r ≠ .x3 → sj.readReg64 r = s.readReg64 r) ∧
          Pj = Frame) ?_ ?_
      · dsimp only [allocSlotOff_ps_body]
        wp_sym_steps
        refine SepWP.done rfl (by simp [hrun])
          ⟨by simp, by simp [State.spAligned], (by simp [RawSlotPureStatePres, PureStatePres, MallocngProcPreserved]), rfl,
           by simpa [State.readReg32] using hw6',
           by simp [State.readReg32, BitVec.truncate_eq_setWidth, hw3'],
           by simp [State.readReg32, BitVec.truncate_eq_setWidth],
           fun r r0 r1 r2 r3 => ?_, rfl⟩
        simp only [State.readReg64_setPC, State.readReg64_setPState,
          State.readReg64_writeReg64_ne _ _ _ _ r1, State.readReg64_writeReg64_ne _ _ _ _ r3,
          State.readReg64_writeReg64_ne _ _ _ _ r0, State.readReg64_writeReg64_ne _ _ _ _ r2]
      · rintro sj Pj hjpc hjrun ⟨hsp1, hal1, hpsp1, hmem1, hj6, hj3, hj1, hr1, rfl⟩
        refine SepWP.mono (ih hps sj hjpc hjrun hj6 hj3 hj1) ?_
        rintro sf P_f _ _ ⟨hf1, hf2, hf3, hpsp2, hmem2, hcF, hr2, hPf⟩
        refine ⟨hf1, hf2.trans hsp1, hf3.trans hal1, hpsp1.trans hpsp2, hmem2.trans hmem1, hcF,
          fun r r0 r1 r2 r3 => (hr2 r r0 r1 r2 r3).trans (hr1 r r0 r1 r2 r3), hPf⟩
    · have hCond : ((stride + span - 1#32) ^^^ span).slt 4096#32 = false := by
        rw [← pageSpan_cond_eq]; exact Bool.eq_false_iff.mpr hle
      simp only [hCond, Bool.false_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hps
      rcases hps with ⟨rfl, rfl⟩
      refine SepWP.done rfl (by simp [hrun])
        ⟨by simp [hrun], by simp, by simp [State.spAligned], (by simp [RawSlotPureStatePres, PureStatePres, MallocngProcPreserved]), rfl,
         by simpa [State.readReg32] using hw3', fun r r0 r1 r2 r3 => ?_, rfl⟩
      simp only [State.readReg64_setPC, State.readReg64_setPState,
        State.readReg64_writeReg64_ne _ _ _ _ r0, State.readReg64_writeReg64_ne _ _ _ _ r2]

theorem raw_slot_bump_active [RlpRawPlaced]
    {inflight sc : Nat} (hsc : sc < 48) {γ : GhostName} {brkStart : BitVec 64}
    {liveCost peakCost : Nat} {st : MallocngSt} {g : GroupDesc}
    (hg : g ∈ st.groups) (hScEq : g.sc = sc)
    (hHead : ∀ h1 : sc < st.ctx.active.length, st.ctx.active[sc]'h1 = g.metaPtr)
    (hAv0 : g.availMask = 0#32) (hLt : g.activeIdx < g.lastIdx)
    (s : State) (Frame : SepProp)
    (hpc : s.pc = rawPl26.base + allocSlotOff_bump) (hrun : s.status = .Running)
    (hx4 : s.readReg64 .x4 = g.metaPtr) (hx5 : s.readReg64 .x5 = g.mem)
    (hw3 : s.readReg32 .x3 = BitVec.ofNat 32 g.activeIdx)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl s.mem) :
    SepWP (rawPC26.rebase rawPl26.base (fun _ => none))
      (rawPl26.base + allocSlotOff_activate) s
      (MallocngCoreStInflightA inflight γ (rawAllocatorAddrs rawMpl) brkStart s.brk liveCost peakCost st ∗
       MallocngRoTablesA (rawAllocatorAddrs rawMpl) ∗ Frame)
      (fun sf P_f =>
        ∃ st1 : MallocngSt, ∃ g1 ∈ st1.groups,
          sf.status = .Running ∧ sf.sp = s.sp ∧ sf.spAligned = s.spAligned ∧
          RawSlotPureStatePres s sf ∧
          AllocSlotStPres sc st st1 ∧
          g1.metaPtr = g.metaPtr ∧ g1.sc = sc ∧ g1.availMask = 0#32 ∧
          ((2#32 <<< g1.activeIdx) - 1#32) &&& g1.freedMask ≠ 0#32 ∧
          (∀ h1 : sc < st1.ctx.active.length, st1.ctx.active[sc]'h1 = g1.metaPtr) ∧
          sf.readReg64 .x2 = g1.metaPtr ∧
          (∀ r, r ≠ .x0 → r ≠ .x1 → r ≠ .x2 → r ≠ .x3 → r ≠ .x6 → sf.readReg64 r = s.readReg64 r) ∧
          P_f = (MallocngCoreStInflightA inflight γ (rawAllocatorAddrs rawMpl) brkStart sf.brk liveCost peakCost st1 ∗
            MallocngRoTablesA (rawAllocatorAddrs rawMpl) ∗ Frame))
      (fun _ => ⌜False⌝) := by
  apply sepWP_coreSt_wf; intro hwf
  have h1 : sc < st.ctx.active.length := by rw [hwf.ctx_lens.1]; exact hsc
  have h2 : sc < st.activeLists.length := by rw [hwf.ctx_lens.2.2.2.2.2]; exact hsc
  obtain ⟨hLast, hMapLt⟩ := group_lastIdx_maplen_bounds hwf hg
  have hScPos : 1 ≤ sc := ((hwf.active_wf sc h1 h2).2.2.2.2.2.2 g hg hScEq hLt).2
  obtain ⟨cntF, spanF, hPs, hCntLo, hCntHi⟩ :=
    pageSpanSteps_terminates hScPos hsc (by omega : g.activeIdx < 31)
  obtain ⟨RestMeta, hBmMeta⟩ := byteMap_focus_meta hwf hg
  refine SepWP.seq (mid := rawPl26.base + allocSlotOff_164)
    (Mid := fun s1 P1 =>
      s1.sp = s.sp ∧ s1.spAligned = s.spAligned ∧ RawSlotPureStatePres s s1 ∧ s1.mem = s.mem ∧
      s1.readReg64 .x0 = (rawAllocatorAddrs rawMpl).sizeClasses ∧
      s1.readReg64 .x1 = BitVec.ofNat 64 sc ∧
      s1.readReg32 .x3 = BitVec.ofNat 32 (g.activeIdx + 2) ∧
      (∀ r, r ≠ .x0 → r ≠ .x1 → r ≠ .x3 → s1.readReg64 r = s.readReg64 r) ∧
      P1 = (MallocngCoreStInflightA inflight γ (rawAllocatorAddrs rawMpl) brkStart s.brk liveCost peakCost st ∗
        MallocngRoTablesA (rawAllocatorAddrs rawMpl) ∗ Frame)) ?_ ?_
  · have hw0_3 : BitVec.setWidth 32 (s.readReg64 (Reg.gpr 3#5)) = BitVec.ofNat 32 g.activeIdx := hw3
    have hPkdSc := (GroupDesc.packedWord_fields g hLast (by omega) hMapLt).2.2.2
    conv => arg 4; rw [coreSt_eq_parts hwf, hBmMeta, GroupDesc.metaBytes_pointsTo]; simp only [sepConj_assoc]; rw [split_m32 g.metaPtr g.packedWord]; simp only [sepConj_assoc]
    dsimp only [allocSlotOff_bump, allocSlotOff_164] at hpc ⊢
    wp_steps
    refine SepWP.done rfl (by simp [hrun])
      ⟨by simp, by simp [State.spAligned], (by simp [RawSlotPureStatePres, PureStatePres, MallocngProcPreserved]), rfl,
       by simp,
       by simp,
       by simp [State.readReg32, BitVec.truncate_eq_setWidth, hw0_3, BitVec.ofNat_add],
       fun r r0 r1 r3 => ?_,
       by rw [coreSt_eq_parts hwf, hBmMeta, GroupDesc.metaBytes_pointsTo]; simp only [sepConj_assoc]; rw [split_m32 g.metaPtr g.packedWord]⟩
    simp only [State.readReg64_setPC,
      State.readReg64_writeReg64_ne _ _ _ _ r1, State.readReg64_writeReg64_ne _ _ _ _ r3,
      State.readReg64_writeReg64_ne _ _ _ _ r0]
  · rintro s1 P1 hpc1 hrun1 ⟨hsp1, hal1, hpsp1, hmem1, hs1_0, hs1_1, hs1_3, hr1, rfl⟩
    obtain ⟨RestSc, hRoSc⟩ := split_roTables_sizeClass (rawAllocatorAddrs rawMpl) hsc Frame
    obtain ⟨hScOff, hStrideShift⟩ := sizeClass_stride_props hsc
    refine SepWP.seq (mid := rawPl26.base + allocSlotOff_ps_body)
      (Mid := fun s2 P2 =>
        s2.sp = s.sp ∧ s2.spAligned = s.spAligned ∧ RawSlotPureStatePres s s2 ∧ s2.mem = s.mem ∧
        s2.readReg32 .x6 = BitVec.ofNat 32 (slotStride sc) ∧
        s2.readReg32 .x3 = BitVec.ofNat 32 (g.activeIdx + 2) ∧
        s2.readReg32 .x1 = BitVec.ofNat 32 (g.activeIdx + 2) * BitVec.ofNat 32 (slotStride sc) + 16#32 ∧
        (∀ r, r ≠ .x0 → r ≠ .x1 → r ≠ .x3 → r ≠ .x6 → s2.readReg64 r = s.readReg64 r) ∧
        P2 = (MallocngCoreStInflightA inflight γ (rawAllocatorAddrs rawMpl) brkStart s.brk liveCost peakCost st ∗
          MallocngRoTablesA (rawAllocatorAddrs rawMpl) ∗ Frame)) ?_ ?_
    · have hw1_3 : BitVec.setWidth 32 (s1.readReg64 (Reg.gpr 3#5)) = BitVec.ofNat 32 (g.activeIdx + 2) := hs1_3
      conv => arg 4; rw [sepConj_comm (MallocngCoreStInflightA inflight γ (rawAllocatorAddrs rawMpl) brkStart s.brk liveCost peakCost st), hRoSc, hScOff]; simp only [sepConj_assoc]
      dsimp only [allocSlotOff_164, allocSlotOff_ps_body] at hpc1 ⊢
      refine SepWP.seq
        (raw_slot_stride_load s1 (rawAllocatorAddrs rawMpl).sizeClasses (BitVec.ofNat 64 sc)
          (BitVec.ofNat 16 (sizeClass sc)) _ hpc1 hrun1 hs1_0 hs1_1) ?_
      rintro sl Q hlpc hlrun ⟨rfl, hQ⟩
      apply SepWP.weaken_pre hQ
      wp_sym_steps
      refine SepWP.done rfl (by simp [hrun1])
        ⟨by simpa using hsp1, by simpa [State.spAligned] using hal1, hpsp1.trans (by simp [RawSlotPureStatePres, PureStatePres, MallocngProcPreserved]), hmem1,
         by simpa [State.readReg32, BitVec.truncate_eq_setWidth] using hStrideShift,
         by simpa [State.readReg32] using hs1_3,
         by simp [State.readReg32, BitVec.truncate_eq_setWidth, hw1_3, hStrideShift],
         fun r r0 r1 r3 r6 => ?_,
         by rw [sepConj_comm (MallocngCoreStInflightA inflight γ (rawAllocatorAddrs rawMpl) brkStart s.brk liveCost peakCost st), hRoSc, hScOff]; simp only [sepConj_assoc]⟩
      refine Eq.trans ?_ (hr1 r r0 r1 r3)
      simp only [State.readReg64_setPC,
        State.readReg64_writeReg64_ne _ _ _ _ r1, State.readReg64_writeReg64_ne _ _ _ _ r0,
        State.readReg64_writeReg64_ne _ _ _ _ r6]
    · rintro s2 P2 hpc2 hrun2 ⟨hsp2, hal2, hpsp2, hmem2, hs2_6, hs2_3, hs2_1, hr2, rfl⟩
      refine SepWP.seq
        (raw_slot_pageSpan_loop hPs s2 _ hpc2 hrun2 hs2_6 hs2_3 hs2_1) ?_
      rintro s3 P3 hpc3 hrun3 ⟨_, hsp3, hal3, hpsp3, hmem3, hs3_3, hr3, rfl⟩
      have hs3_4 : s3.readReg64 .x4 = g.metaPtr :=
        (hr3 .x4 (by decide) (by decide) (by decide) (by decide)).trans
          ((hr2 .x4 (by decide) (by decide) (by decide) (by decide)).trans hx4)
      have hs3_5 : s3.readReg64 .x5 = g.mem :=
        (hr3 .x5 (by decide) (by decide) (by decide) (by decide)).trans
          ((hr2 .x5 (by decide) (by decide) (by decide) (by decide)).trans hx5)
      refine SepWP.seq (mid := rawPl26.base + allocSlotOff_19c)
        (Mid := fun s4 P4 =>
          s4.sp = s.sp ∧ s4.spAligned = s.spAligned ∧ RawSlotPureStatePres s s4 ∧ s4.mem = s.mem ∧
          s4.readReg64 .x0 = BitVec.zeroExtend 64 (g.packedWord.extractLsb' 0 8) ∧
          s4.readReg64 .x2 = g.metaPtr ∧
          s4.readReg32 .x3 = cntF ∧
          s4.readReg64 .x5 = g.mem ∧
          (∀ r, r ≠ .x0 → r ≠ .x1 → r ≠ .x2 → r ≠ .x3 → r ≠ .x6 → s4.readReg64 r = s.readReg64 r) ∧
          P4 = (MallocngCoreStInflightA inflight γ (rawAllocatorAddrs rawMpl) brkStart s.brk liveCost peakCost st ∗
            MallocngRoTablesA (rawAllocatorAddrs rawMpl) ∗ Frame)) ?_ ?_
      · conv => arg 4; rw [coreSt_eq_parts hwf, hBmMeta, GroupDesc.metaBytes_pointsTo]; simp only [sepConj_assoc]; rw [split_m32_byte0 g.metaPtr g.packedWord]; simp only [sepConj_assoc]
        dsimp only [allocSlotOff_ps_done, allocSlotOff_19c] at hpc3 ⊢
        wp_sym_steps
        refine SepWP.done rfl (by simp [hrun3])
          ⟨by simpa using hsp3.trans hsp2, by simpa [State.spAligned] using hal3.trans hal2,
           (hpsp2.trans hpsp3).trans (by simp [RawSlotPureStatePres, PureStatePres, MallocngProcPreserved]), hmem3.trans hmem2,
           by simp, by simp,
           by simpa [State.readReg32] using hs3_3, by simpa using hs3_5,
           fun r r0 r1 r2 r3 r6 => ?_,
           by rw [coreSt_eq_parts hwf, hBmMeta, GroupDesc.metaBytes_pointsTo]; simp only [sepConj_assoc]; rw [split_m32_byte0 g.metaPtr g.packedWord]⟩
        refine Eq.trans ?_ ((hr3 r r0 r1 r2 r3).trans (hr2 r r0 r1 r3 r6))
        simp only [State.readReg64_setPC,
          State.readReg64_writeReg64_ne _ _ _ _ r2, State.readReg64_writeReg64_ne _ _ _ _ r0]
      · rintro s4 P4 hpc4 hrun4 ⟨hsp4, hal4, hpsp4, hmem4, hs4_0, hs4_2, hs4_3, hs4_5, hr4, rfl⟩
        let wMax := BitVec.ofNat 32 (g.lastIdx + 1)
        let wSel := if wMax.sle cntF then wMax else cntF
        let wNew := wSel - 1#32
        let newActB : BitVec 8 := (g.activeByte &&& 0xe0#8) ||| (wNew.truncate 8 &&& 0x1f#8)
        obtain ⟨hClampLo, hClampHi⟩ := bump_clamp_props g.activeByte hLast hLt hCntLo hCntHi
        obtain ⟨hg1Mem, hActFrNe1, hwf1, hCnt1, hEff1, hDyn1, hProt1, hMap1, hBmExt1, hBmAbs1⟩ :=
          tryAvail_bump_activeIdx_absorb hwf hsc hg hScEq (hHead h1) hLt
            (newActByte := newActB) hClampLo hClampHi
        have hw4_3 : BitVec.setWidth 32 (s4.readReg64 (Reg.gpr 3#5)) = cntF := hs4_3
        have hByte0Last : (g.packedWord.extractLsb' 0 8).zeroExtend 32 &&& 0x1f#32 =
            BitVec.ofNat 32 g.lastIdx := (GroupDesc.packedWord_byte0 g hLast).2
        conv => arg 4; rw [coreSt_eq_parts hwf, hBmExt1, pointsToBytes_singleton]; simp only [sepConj_assoc]
        dsimp only [allocSlotOff_19c, allocSlotOff_activate] at hpc4 ⊢
        have hcl4 : alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl s4.mem := hmem4 ▸ hcl
        wp_sym_steps 7
        wp_str8_cl m hm hcl4 hcl5
        wp_sym_steps
        have hMaxAdd : BitVec.ofNat 32 g.lastIdx + 1#32 = BitVec.ofNat 32 (g.lastIdx + 1) := by
          simp [BitVec.ofNat_add]
        let g1 : GroupDesc := { g with activeByte := newActB }
        let fG : GroupDesc → GroupDesc := fun u => if u.metaPtr == g.metaPtr then g1 else u
        let st1 : MallocngSt :=
          { st with groups := st.groups.map fG, byteVal := writeBytesToMap st.byteVal (g.mem + 8#64) [newActB] }
        have hBrkEq : s4.brk = s.brk := hpsp4.1.2.1
        have hwf1' : MallocngWFInflight inflight (rawAllocatorAddrs rawMpl).base brkStart s4.brk liveCost peakCost st1 :=
          hBrkEq.symm ▸ hwf1
        refine SepWP.done rfl (by simp [hrun4])
          ⟨st1, g1, hg1Mem, by simp [hrun4], by simpa using hsp4,
           by simpa [State.spAligned] using hal4, hpsp4.trans (by simp [RawSlotPureStatePres, PureStatePres, MallocngProcPreserved, hm]),
           ⟨rfl, rfl, hEff1, hCnt1, rfl, hDyn1, rfl, fun _ _ _ _ => rfl,
            groupsGrpMono_map_ite hg g.metaPtr rfl (Nat.le_refl _)⟩,
           rfl, hScEq, hAv0, hActFrNe1, fun h1' => hHead h1',
           by simpa using hs4_2,
           fun r r0 r1 r2 r3 r6 => ?_, ?_⟩
        · refine Eq.trans ?_ (hr4 r r0 r1 r2 r3 r6)
          simp only [State.readReg64_setPC, State.readReg64_setMem, State.readReg64_setPState,
            State.readReg64_writeReg64_ne _ _ _ _ r1, State.readReg64_writeReg64_ne _ _ _ _ r0]
        · simp only [State.setPC, State.setMem, State.setPState, State.writeReg64] at hwf1' ⊢
          have hFix : MallocngCoreFixedA γ (rawAllocatorAddrs rawMpl) st = MallocngCoreFixedA γ (rawAllocatorAddrs rawMpl) st1 := rfl
          have hCtxPts : ((rawAllocatorAddrs rawMpl).ctx ↦ₛ st.ctx.toBytes) = ((rawAllocatorAddrs rawMpl).ctx ↦ₛ st1.ctx.toBytes) := rfl
          simp only [BitVec.truncate_eq_setWidth]
          rw [and_imm32_0x1f_byte, hByte0Last, hMaxAdd]
          have hBfx := bfxil_w32_0_5_byte g.activeByte wNew
          simp only [BitVec.zeroExtend_eq_setWidth, BitVec.truncate_eq_setWidth] at hBfx
          rw [hBfx]
          rw [← pointsToBytes_singleton (g.mem + 8#64) newActB]
          rw [coreSt_eq_parts hwf1', ← hBmAbs1, hCtxPts, hProt1, hMap1, hFix]
          dsimp only [st1, g1, fG, newActB, wNew, wSel, wMax]
          simp only [sepConj_assoc]


end CaseStudies.AlloyRlp.Proofs.Raw
