module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawSlotRootPrep
import all VerifiedLibraries.Mallocng.Proofs.PlacedAllocGroupStage3
import all VerifiedLibraries.Mallocng.Proofs.PlacedAllocGroupStage4
import all VerifiedLibraries.Mallocng.Proofs.PlacedAllocGroupStage7

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
set_option Elab.async false

/-! Real block26 root-group size selection, retaining exact permissions and
physical budget. Arithmetic facts reuse the verified allocator model; all
instruction steps run on the linked Tier C program with standard SVC. -/

set_option maxHeartbeats 800000 in
theorem raw_slot_root_size_select_core [RlpRawPlaced]
    (s : State) (sc cnt' : Nat) (Frame : SepProp) (Post : State → SepProp → Prop)
    (hsc : sc < 48) (hhi : cnt' ≤ 32) (hprod : cnt' * slotStride sc ≤ 1048575)
    (hpc : s.pc = rawPl26.base + allocSlotOff_bounces_cap) (hrun : s.status = .Running)
    (hx0 : s.readReg64 .x0 = BitVec.ofNat 64 (cnt' * slotStride sc))
    (hx4 : s.readReg64 .x4 = 4096#64)
    (hx6 : s.readReg64 .x6 = BitVec.ofNat 64 (4 * cnt'))
    (hx7 : 38 < sc → s.readReg64 .x7 = 1#64)
    (hx21 : s.readReg64 .x21 = BitVec.ofNat 64 sc)
    (hprep : Cost.RootCntRel sc cnt' cnt' (s.readReg64 .x2) → ∀ (sm : State), sm.pc = rawPl26.base + allocSlotOff_mmap_prep → sm.status = .Running →
      sm.sp = s.sp → sm.spAligned = s.spAligned → RawSlotPureStatePres s sm →
      (∀ r, r ≠ .x1 → sm.readReg64 r = s.readReg64 r) →
      SepWP (rawPC26.rebase rawPl26.base (fun _ => none)) (rawPl26.base + allocSlotOff_mmap_go)
        sm Frame Post (fun _ => ⌜False⌝))
    (hmul : ∀ (c : Nat) (sm : State), 2 ≤ c → c ≤ 5 → Cost.RootCntRel sc cnt' c (s.readReg64 .x2) →
      sm.pc = rawPl26.base + allocSlotOff_cnt_mul → sm.status = .Running →
      sm.sp = s.sp → sm.spAligned = s.spAligned → RawSlotPureStatePres s sm →
      sm.readReg64 .x0 = BitVec.ofNat 64 c → sm.readReg64 .x20 = BitVec.ofNat 64 c →
      (∀ r, r ≠ .x0 → r ≠ .x1 → r ≠ .x20 → sm.readReg64 r = s.readReg64 r) →
      SepWP (rawPC26.rebase rawPl26.base (fun _ => none)) (rawPl26.base + allocSlotOff_mmap_go)
        sm Frame Post (fun _ => ⌜False⌝)) :
    SepWP (rawPC26.rebase rawPl26.base (fun _ => none)) (rawPl26.base + allocSlotOff_mmap_go) s Frame Post
      (fun _ => ⌜False⌝) := by
  have hjoin_mul : ∀ (c : Nat) (sj : State), 2 ≤ c → c ≤ 5 → Cost.RootCntRel sc cnt' c (s.readReg64 .x2) →
      SepWP (rawPC26.rebase rawPl26.base (fun _ => none)) (rawPl26.base + allocSlotOff_cnt_mul)
        sj Frame
        (fun sm Pm =>
          (sm.sp = s.sp ∧ sm.spAligned = s.spAligned ∧ RawSlotPureStatePres s sm ∧
           sm.readReg64 .x0 = BitVec.ofNat 64 c ∧ sm.readReg64 .x20 = BitVec.ofNat 64 c ∧
           ∀ r, r ≠ .x0 → r ≠ .x1 → r ≠ .x20 → sm.readReg64 r = s.readReg64 r) ∧ Pm = Frame)
        (fun _ => ⌜False⌝) →
      SepWP (rawPC26.rebase rawPl26.base (fun _ => none)) (rawPl26.base + allocSlotOff_mmap_go)
        sj Frame Post (fun _ => ⌜False⌝) := by
    intro c sj hclo hchi hrel h1
    refine SepWP.seq h1 ?_
    intro sm Pm hmp hmrun ⟨⟨hsp, hal, hpsp, hm0, hm20, hmr⟩, hPm⟩
    rw [hPm]; exact hmul c sm hclo hchi hrel hmp hmrun hsp hal hpsp hm0 hm20 hmr
  have hA : cnt' * slotStride sc < 2 ^ 64 := Nat.lt_of_le_of_lt hprod (by decide)
  have hd := sc_and3_decode (x := BitVec.ofNat 64 sc) rfl hsc
  have hred : (if BitVec.setWidth 32 (s.readReg64 .x7) ≠ 0#32 then
        (s.readReg64 .x2).ult (BitVec.ofNat 64 (4 * cnt'))
      else ConditionHolds CondCode.CC { c := true }) = true →
      ∀ c, c = Cost.reduceCnt sc cnt' → Cost.RootCntRel sc cnt' c (s.readReg64 .x2) := fun h c hc =>
    Cost.rootCntRel_reduce hc (root_blo_lt hhi hx7 h)
  dsimp only [allocSlotOff_bounces_cap] at hpc
  wp_sym_steps
  wp_if hblo
  · wp_sym_steps
    wp_if heq1
    · wp_sym_steps
      wp_if hls1
      · have hm := hd.1.mp heq1
        have hP := (bv64_cmp_decode (a := cnt' * slotStride sc) (b := 32768) hA (by decide)).1.mp hls1
        have hrel := hred hblo cnt' (by simp only [Cost.reduceCnt, Nat.mul_comm (slotStride sc) cnt']; (repeat' split) <;> omega)
        exact hprep hrel _ (by dsimp only [allocSlotOff_mmap_prep]; rfl) (by simp [hrun]) (by simp)
          (by simp [State.spAligned]) (by simp [RawSlotPureStatePres, PureStatePres, MallocngProcPreserved]) fun r h1 => by simp [State.readReg64_writeReg64_ne _ _ _ _ h1]
      · have hm := hd.1.mp heq1
        have hP := (not_congr (bv64_cmp_decode (a := cnt' * slotStride sc) (b := 32768) hA (by decide)).1).mp hls1
        have hrel := hred hblo 2 (by simp only [Cost.reduceCnt, Nat.mul_comm (slotStride sc) cnt']; (repeat' split) <;> omega)
        refine hjoin_mul 2 _ (by omega) (by omega) hrel ?_
        dsimp only [allocSlotOff_cnt_mul]; wp_sym_steps
        refine SepWP.done rfl (by simp [hrun]) ⟨⟨by simp, by simp [State.spAligned], (by simp [RawSlotPureStatePres, PureStatePres, MallocngProcPreserved]),
          by simp, by simp, fun r h0 h1 h20 => by
            simp [State.readReg64_writeReg64_ne _ _ _ _ h20, State.readReg64_writeReg64_ne _ _ _ _ h0,
              State.readReg64_writeReg64_ne _ _ _ _ h1]⟩, rfl⟩
    · wp_sym_steps
      wp_if heq2
      · wp_sym_steps
        wp_if hls2
        · have hm := hd.2.1.mp heq2
          have hP := (bv64_cmp_decode (a := cnt' * slotStride sc) (b := 16384) hA (by decide)).1.mp hls2
          have hrel := hred hblo cnt' (by simp only [Cost.reduceCnt, Nat.mul_comm (slotStride sc) cnt']; (repeat' split) <;> omega)
          exact hprep hrel _ (by dsimp only [allocSlotOff_mmap_prep]; rfl) (by simp [hrun]) (by simp)
            (by simp [State.spAligned]) (by simp [RawSlotPureStatePres, PureStatePres, MallocngProcPreserved]) fun r h1 => by simp [State.readReg64_writeReg64_ne _ _ _ _ h1]
        · have hm := hd.2.1.mp heq2
          have hP := (not_congr (bv64_cmp_decode (a := cnt' * slotStride sc) (b := 16384) hA (by decide)).1).mp hls2
          have hrel := hred hblo 3 (by simp only [Cost.reduceCnt, Nat.mul_comm (slotStride sc) cnt']; (repeat' split) <;> omega)
          refine hjoin_mul 3 _ (by omega) (by omega) hrel ?_
          dsimp only [allocSlotOff_cnt_mul]; wp_sym_steps
          refine SepWP.done rfl (by simp [hrun]) ⟨⟨by simp, by simp [State.spAligned], (by simp [RawSlotPureStatePres, PureStatePres, MallocngProcPreserved]),
            by simp, by simp, fun r h0 h1 h20 => by
              simp [State.readReg64_writeReg64_ne _ _ _ _ h20, State.readReg64_writeReg64_ne _ _ _ _ h0,
                State.readReg64_writeReg64_ne _ _ _ _ h1]⟩, rfl⟩
      · wp_sym_steps
        wp_if hcbnz
        · have hm1 := (not_congr hd.1).mp heq1
          have hm2 := (not_congr hd.2.1).mp heq2
          have hm0 := (not_congr hd.2.2).mp hcbnz
          have hrel := hred hblo cnt' (by simp only [Cost.reduceCnt, Nat.mul_comm (slotStride sc) cnt']; (repeat' split) <;> omega)
          exact hprep hrel _ (by dsimp only [allocSlotOff_mmap_prep]; rfl) (by simp [hrun]) (by simp)
            (by simp [State.spAligned]) (by simp [RawSlotPureStatePres, PureStatePres, MallocngProcPreserved]) fun r h1 => by simp [State.readReg64_writeReg64_ne _ _ _ _ h1]
        · wp_sym_steps
          wp_if hhi3
          · have hm := hd.2.2.mp hcbnz
            have hP := (bv64_cmp_decode (a := 32768) (b := cnt' * slotStride sc) (by decide) hA).2.mp hhi3
            have hrel := hred hblo 3 (by simp only [Cost.reduceCnt, Nat.mul_comm (slotStride sc) cnt']; (repeat' split) <;> omega)
            refine hjoin_mul 3 _ (by omega) (by omega) hrel ?_
            dsimp only [allocSlotOff_cnt_mul]; wp_sym_steps
            refine SepWP.done rfl (by simp [hrun]) ⟨⟨by simp, by simp [State.spAligned], (by simp [RawSlotPureStatePres, PureStatePres, MallocngProcPreserved]),
              by simp, by simp, fun r h0 h1 h20 => by
                simp [State.readReg64_writeReg64_ne _ _ _ _ h20, State.readReg64_writeReg64_ne _ _ _ _ h0,
                  State.readReg64_writeReg64_ne _ _ _ _ h1]⟩, rfl⟩
          · wp_sym_steps
            wp_if hls3
            · have hm := hd.2.2.mp hcbnz
              have hP := (not_congr (bv64_cmp_decode (a := 32768) (b := cnt' * slotStride sc) (by decide) hA).2).mp hhi3
              have hQ := (bv64_cmp_decode (a := cnt' * slotStride sc) (b := 8192) hA (by decide)).1.mp hls3
              have hrel := hred hblo cnt' (by simp only [Cost.reduceCnt, Nat.mul_comm (slotStride sc) cnt']; (repeat' split) <;> omega)
              exact hprep hrel _ (by dsimp only [allocSlotOff_mmap_prep]; rfl) (by simp [hrun]) (by simp)
                (by simp [State.spAligned]) (by simp [RawSlotPureStatePres, PureStatePres, MallocngProcPreserved]) fun r h1 => by simp [State.readReg64_writeReg64_ne _ _ _ _ h1]
            · have hm := hd.2.2.mp hcbnz
              have hP := (not_congr (bv64_cmp_decode (a := 32768) (b := cnt' * slotStride sc) (by decide) hA).2).mp hhi3
              have hQ := (not_congr (bv64_cmp_decode (a := cnt' * slotStride sc) (b := 8192) hA (by decide)).1).mp hls3
              have hrel := hred hblo 5 (by simp only [Cost.reduceCnt, Nat.mul_comm (slotStride sc) cnt']; (repeat' split) <;> omega)
              refine hjoin_mul 5 _ (by omega) (by omega) hrel ?_
              dsimp only [allocSlotOff_cnt_mul]; wp_sym_steps
              refine SepWP.done rfl (by simp [hrun]) ⟨⟨by simp, by simp [State.spAligned], (by simp [RawSlotPureStatePres, PureStatePres, MallocngProcPreserved]),
                by simp, by simp, fun r h0 h1 h20 => by
                  simp [State.readReg64_writeReg64_ne _ _ _ _ h20, State.readReg64_writeReg64_ne _ _ _ _ h0,
                    State.readReg64_writeReg64_ne _ _ _ _ h1]⟩, rfl⟩
  · exact hprep (Cost.rootCntRel_keep (root_not_blo_ge hhi hx7 hblo)) _ (by dsimp only [allocSlotOff_mmap_prep]; rfl) (by simp [hrun]) (by simp)
      (by simp [State.spAligned]) (by simp [RawSlotPureStatePres, PureStatePres, MallocngProcPreserved]) fun r _ => by simp

set_option maxHeartbeats 800000 in
theorem raw_slot_root_size_select [RlpRawPlaced]
    (s : State) (sc req cnt' : Nat) (Frame : SepProp)
    (hsc : sc < 48) (hReq : req ≤ nominalSlotCap sc)
    (hlo : 1 ≤ cnt') (hhi : cnt' ≤ 32)
    (hgt2048 : 2048 < cnt' * slotStride sc + 16)
    (hprod : cnt' * slotStride sc ≤ 1048575)
    (h25 : sc ≤ 25 → cnt' * slotStride sc + 20 ≤ 65536)
    (hpc : s.pc = rawPl26.base + allocSlotOff_bounces_cap) (hrun : s.status = .Running)
    (hx0 : s.readReg64 .x0 = BitVec.ofNat 64 (cnt' * slotStride sc))
    (hx4 : s.readReg64 .x4 = 4096#64)
    (hx6 : s.readReg64 .x6 = BitVec.ofNat 64 (4 * cnt'))
    (hx7 : 38 < sc → s.readReg64 .x7 = 1#64)
    (hx20 : s.readReg64 .x20 = BitVec.ofNat 64 cnt')
    (hx21 : s.readReg64 .x21 = BitVec.ofNat 64 sc)
    (hx24 : s.readReg64 .x24 = BitVec.ofNat 64 (slotStride sc))
    (hx25 : s.readReg64 .x25 = BitVec.ofNat 64 req)
    (hx27 : s.readReg64 .x27 = BitVec.ofNat 64 (slotStride sc)) :
    SepWP (rawPC26.rebase rawPl26.base (fun _ => none)) (rawPl26.base + allocSlotOff_mmap_go) s Frame
      (fun sf P_f => ∃ cnt_f len, RootMmapParamsOk sc cnt_f len ∧ (cnt_f = 1 → req + 20 ≤ len) ∧
        (∃ c, Cost.RootCntRel sc cnt' c (s.readReg64 .x2) ∧
          Cost.RootLenOk sc c len (s.readReg64 .x2) (s.readReg64 .x5)) ∧
        sf.status = .Running ∧ sf.sp = s.sp ∧ sf.spAligned = s.spAligned ∧
        RawSlotPureStatePres s sf ∧
        sf.readReg64 .x20 = BitVec.ofNat 64 cnt_f ∧
        sf.readReg64 .x26 = BitVec.ofNat 64 len ∧
        (∀ r, r ≠ .x0 → r ≠ .x1 → r ≠ .x3 → r ≠ .x20 → r ≠ .x25 → r ≠ .x26 → r ≠ .x27 →
          sf.readReg64 r = s.readReg64 r) ∧
        P_f = Frame)
      (fun _ => ⌜False⌝) := by
  let Post : State → SepProp → Prop := fun sf P_f =>
    ∃ cnt_f len, RootMmapParamsOk sc cnt_f len ∧ (cnt_f = 1 → req + 20 ≤ len) ∧
        (∃ c, Cost.RootCntRel sc cnt' c (s.readReg64 .x2) ∧
          Cost.RootLenOk sc c len (s.readReg64 .x2) (s.readReg64 .x5)) ∧
      sf.status = .Running ∧ sf.sp = s.sp ∧ sf.spAligned = s.spAligned ∧
      RawSlotPureStatePres s sf ∧
      sf.readReg64 .x20 = BitVec.ofNat 64 cnt_f ∧
      sf.readReg64 .x26 = BitVec.ofNat 64 len ∧
      (∀ r, r ≠ .x0 → r ≠ .x1 → r ≠ .x3 → r ≠ .x20 → r ≠ .x25 → r ≠ .x26 → r ≠ .x27 →
        sf.readReg64 r = s.readReg64 r) ∧
      P_f = Frame
  have hprep : Cost.RootCntRel sc cnt' cnt' (s.readReg64 .x2) → ∀ (sm : State), sm.pc = rawPl26.base + allocSlotOff_mmap_prep → sm.status = .Running →
      sm.sp = s.sp → sm.spAligned = s.spAligned → RawSlotPureStatePres s sm →
      (∀ r, r ≠ .x1 → sm.readReg64 r = s.readReg64 r) →
      SepWP (rawPC26.rebase rawPl26.base (fun _ => none)) (rawPl26.base + allocSlotOff_mmap_go)
        sm Frame Post (fun _ => ⌜False⌝) := by
    intro hrel sm hmp hmrun hsp hal hpsp hmr
    refine SepWP.mono (raw_slot_root_mmap_prep sm sc req cnt' Frame hsc hReq
      hlo hhi hgt2048 hprod h25 hmp hmrun (by rw [hmr .x4 (by decide), hx4])
      (by rw [hmr .x20 (by decide), hx20]) (by rw [hmr .x24 (by decide), hx24])
      (by rw [hmr .x25 (by decide), hx25]) (by rw [hmr .x27 (by decide), hx27])) ?_
    intro sf P_f _ _ ⟨cnt_f, len, hOk, hRq, hLen, h1, h2, h3, hpsp2, h6, h7, hregs, hPf⟩
    refine ⟨cnt_f, len, hOk, hRq, ⟨cnt', hrel, ?_⟩, h1, h2.trans hsp, h3.trans hal, hpsp.trans hpsp2,
      h6, h7, fun r r0 r1 r3 r20 r25 r26 r27 =>
        (hregs r r0 r1 r3 r20 r25 r26 r27).trans (hmr r r1), hPf⟩
    rw [← hmr .x2 (by decide), ← hmr .x5 (by decide)]; exact hLen
  have hmul : ∀ (c : Nat) (sm : State), 2 ≤ c → c ≤ 5 → Cost.RootCntRel sc cnt' c (s.readReg64 .x2) →
      sm.pc = rawPl26.base + allocSlotOff_cnt_mul → sm.status = .Running →
      sm.sp = s.sp → sm.spAligned = s.spAligned → RawSlotPureStatePres s sm →
      sm.readReg64 .x0 = BitVec.ofNat 64 c → sm.readReg64 .x20 = BitVec.ofNat 64 c →
      (∀ r, r ≠ .x0 → r ≠ .x1 → r ≠ .x20 → sm.readReg64 r = s.readReg64 r) →
      SepWP (rawPC26.rebase rawPl26.base (fun _ => none)) (rawPl26.base + allocSlotOff_mmap_go)
        sm Frame Post (fun _ => ⌜False⌝) := by
    intro c sm hclo hchi hrel hmp hmrun hsp hal hpsp hm0 hm20 hmr
    refine SepWP.mono (raw_slot_root_cnt_mul sm sc req c Frame hsc hReq hclo hchi
      hmp hmrun hm0 (by rw [hmr .x4 (by decide) (by decide) (by decide), hx4]) hm20
      (by rw [hmr .x24 (by decide) (by decide) (by decide), hx24])
      (by rw [hmr .x25 (by decide) (by decide) (by decide), hx25])) ?_
    intro sf P_f _ _ ⟨cnt_f, len, hOk, hRq, hLen, h1, h2, h3, hpsp2, h6, h7, hregs, hPf⟩
    refine ⟨cnt_f, len, hOk, hRq, ⟨c, hrel, ?_⟩, h1, h2.trans hsp, h3.trans hal, hpsp.trans hpsp2,
      h6, h7, fun r r0 r1 r3 r20 r25 r26 _ =>
        (hregs r r0 r3 r20 r25 r26).trans (hmr r r0 r1 r20), hPf⟩
    rw [← hmr .x2 (by decide) (by decide) (by decide)]; exact hLen _
  exact raw_slot_root_size_select_core s sc cnt' Frame Post hsc hhi hprod hpc hrun hx0 hx4 hx6 hx7 hx21 hprep hmul


end CaseStudies.AlloyRlp.Proofs.Raw
