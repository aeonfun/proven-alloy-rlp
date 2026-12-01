module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawSlotRootBounces
import all VerifiedLibraries.Mallocng.Proofs.PlacedAllocGroupStage3

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
set_option Elab.async false

/-- Actual sequence increment/wrap, complete unmap-history zero loop and
optional adjacent-class usage load, with physical/permission equality. -/
theorem raw_slot_root_seq_usage [RlpRawPlaced]
    (s : State) (sc : Nat)
    (usageByClass : List (BitVec 64)) (unmapSeq : List (BitVec 8)) (seq : BitVec 8)
    (Frame : SepProp)
    (hsc : sc < 48) (hUseL : usageByClass.length = 48) (hUnmL : unmapSeq.length = 32)
    (hpc : s.pc = rawPl26.base + allocSlotOff_seq_join) (hrun : s.status = .Running)
    (hx1 : s.readReg64 .x1 = BitVec.zeroExtend 64 seq)
    (hx22 : s.readReg64 .x22 = Obj.pageOf (rawAllocatorAddrs rawMpl).ctx)
    (hx21 : s.readReg64 .x21 = BitVec.ofNat 64 sc)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl s.mem) :
    SepWP (rawPC26.rebase rawPl26.base (fun _ => none)) (rawPl26.base + allocSlotOff_bounces_cap) s
      ((((rawAllocatorAddrs rawMpl).ctx + 464#64) ↦₆₄* usageByClass) ∗ (((rawAllocatorAddrs rawMpl).ctx + 848#64) ↦ₛ unmapSeq) ∗
       (((rawAllocatorAddrs rawMpl).ctx + 912#64) ↦₈ seq) ∗ Frame)
      (fun sf P_f => ∃ unmapSeq' seq', unmapSeq'.length = 32 ∧
        sf.status = .Running ∧ sf.sp = s.sp ∧ sf.spAligned = s.spAligned ∧
        RawSlotPureStatePres s sf ∧
        (∀ r, r ≠ .x1 → r ≠ .x2 → r ≠ .x3 → sf.readReg64 r = s.readReg64 r) ∧
        (31 < sc → sf.readReg64 .x2 = s.readReg64 .x2) ∧
        P_f = ((((rawAllocatorAddrs rawMpl).ctx + 464#64) ↦₆₄* usageByClass) ∗ (((rawAllocatorAddrs rawMpl).ctx + 848#64) ↦ₛ unmapSeq') ∗
               (((rawAllocatorAddrs rawMpl).ctx + 912#64) ↦₈ seq') ∗ Frame))
      (fun _ => ⌜False⌝) := by
  have hf988 := raw_slot_add_988_fetch rawPl26.base (fun _ => none)
  have hf1372 := raw_slot_add_1372_fetch rawPl26.base (fun _ => none)
  refine raw_slot_seq_loaded hcl (mid := rawPl26.base + allocSlotOff_seq_after)
    (post := fun sj Pj => ∃ unmapSeq' seq', unmapSeq'.length = 32 ∧
      sj.sp = s.sp ∧ sj.spAligned = s.spAligned ∧ RawSlotPureStatePres s sj ∧
      (∀ r, r ≠ .x1 → r ≠ .x3 → sj.readReg64 r = s.readReg64 r) ∧
      Pj = ((((rawAllocatorAddrs rawMpl).ctx + 464#64) ↦₆₄* usageByClass) ∗ (((rawAllocatorAddrs rawMpl).ctx + 848#64) ↦ₛ unmapSeq') ∗
            (((rawAllocatorAddrs rawMpl).ctx + 912#64) ↦₈ seq') ∗ Frame)) ?_ ?_
  · dsimp only [allocSlotOff_seq_join] at hpc
    wp_steps
    wp_if heq255
    · refine raw_slot_seq_loaded hcl (mid := rawPl26.base + allocSlotOff_unmap_loop)
        (post := fun sl Pl =>
          (sl.sp = s.sp ∧ sl.spAligned = s.spAligned ∧ RawSlotPureStatePres s sl ∧
           sl.readReg64 .x1 = (rawAllocatorAddrs rawMpl).ctx + 848#64 ∧ sl.readReg64 .x3 = (rawAllocatorAddrs rawMpl).ctx + 880#64 ∧
           sl.readReg64 .x22 = Obj.pageOf (rawAllocatorAddrs rawMpl).ctx ∧
           ∀ r, r ≠ .x1 → r ≠ .x3 → sl.readReg64 r = s.readReg64 r) ∧
          Pl = ((((rawAllocatorAddrs rawMpl).ctx + 464#64) ↦₆₄* usageByClass) ∗ (((rawAllocatorAddrs rawMpl).ctx + 848#64) ↦ₛ unmapSeq) ∗
                (((rawAllocatorAddrs rawMpl).ctx + 912#64) ↦₈ seq) ∗ Frame)) ?_ ?_
      · dsimp only [allocSlotOff_unmap_loop]
        wp_steps
        refine SepWP.done rfl (by simp [hrun]) ⟨⟨by simp, by simp [State.spAligned], (by simp [RawSlotPureStatePres, PureStatePres, MallocngProcPreserved]),
          by simp, by simp, by simpa using hx22, fun r h1 h3 => ?_⟩, rfl⟩
        simp only [State.readReg64_setPC, State.readReg64_setPState,
          State.readReg64_writeReg64_ne _ _ _ _ h3, State.readReg64_writeReg64_ne _ _ _ _ h1]
      · intro sl Pl hlpc hlrun ⟨⟨hsp, hal, hpsp, hl1, hl3, hl22, hlr⟩, hPl⟩ hcll
        subst hPl
        have h848 : (rawAllocatorAddrs rawMpl).ctx + BitVec.ofNat 64 (848 + (32 - 32)) = (rawAllocatorAddrs rawMpl).ctx + 848#64 := rfl
        conv => arg 4; rw [show ((((rawAllocatorAddrs rawMpl).ctx + 464#64) ↦₆₄* usageByClass) ∗
            (((rawAllocatorAddrs rawMpl).ctx + 848#64) ↦ₛ unmapSeq) ∗ (((rawAllocatorAddrs rawMpl).ctx + 912#64) ↦₈ seq) ∗ Frame) =
          ((((rawAllocatorAddrs rawMpl).ctx + BitVec.ofNat 64 (848 + (32 - 32))) ↦ₛ unmapSeq) ∗
            (((rawAllocatorAddrs rawMpl).ctx + 912#64) ↦₈ seq) ∗ ((((rawAllocatorAddrs rawMpl).ctx + 464#64) ↦₆₄* usageByClass) ∗ Frame)) by
          rw [h848]; ac_rfl]
        have hz := raw_slot_unmap_zero_loop
          32 sl unmapSeq seq ((((rawAllocatorAddrs rawMpl).ctx + 464#64) ↦₆₄* usageByClass) ∗ Frame)
          (by omega) (by omega) hUnmL hlpc hlrun hl1 hl3 hl22 hcll
        refine SepWP.mono hz ?_
        intro sj Pj _ _ ⟨_, hsp2, hal2, hpsp2, hregs2, hPj⟩
        refine ⟨List.replicate 32 0#8, 1#8, by simp, hsp2.trans hsp, hal2.trans hal,
          hpsp.trans hpsp2, fun r h1 h3 => (hregs2 r h1 h3).trans (hlr r h1 h3), ?_⟩
        rw [hPj, h848]; ac_rfl
    · dsimp only [allocSlotOff_seq_after]
      wp_step
      wp_str8_cl m hm hcl hcl1
      refine SepWP.done rfl (by simp [hrun]) ⟨unmapSeq, _, hUnmL, by simp,
        by simp [State.spAligned], (by simp [RawSlotPureStatePres, PureStatePres, MallocngProcPreserved, hm]), fun r h1 h3 => ?_, rfl⟩
      simp only [State.readReg64_setPC, State.readReg64_setMem, State.readReg64_setPState,
        State.readReg64_writeReg64_ne _ _ _ _ h1, State.readReg64_writeReg64_ne _ _ _ _ h3]
  · intro sj Pj hjpc hjrun ⟨unmapSeq', seq', hUnmL', hsp1, hal1, hpsp1, hjr, hPj⟩ hclj
    subst hPj
    have hj21 : sj.readReg64 .x21 = BitVec.ofNat 64 sc := by
      rw [hjr .x21 (by decide) (by decide), hx21]
    have hj22 : sj.readReg64 .x22 = Obj.pageOf (rawAllocatorAddrs rawMpl).ctx := by
      rw [hjr .x22 (by decide) (by decide), hx22]
    dsimp only [allocSlotOff_seq_after, allocSlotOff_bounces_cap] at hjpc ⊢
    by_cases hsc31 : sc ≤ 31
    · wp_steps
      wp_if hne
      · have hidx : sc + 1 < usageByClass.length := by omega
        have hoff := sc_next_off_eq (rawAllocatorAddrs rawMpl).ctx hsc31
        conv => arg 4; rw [split_words64 ((rawAllocatorAddrs rawMpl).ctx + 464#64) usageByClass hidx]; simp only [sepConj_assoc]
        wp_steps
        refine SepWP.done rfl (by simp [hjrun]) ⟨unmapSeq', seq', hUnmL', by simp [hjrun],
          (by simp : _ = sj.sp).trans hsp1, (by simpa [State.spAligned] using hal1),
          hpsp1.trans (by simp [RawSlotPureStatePres, PureStatePres, MallocngProcPreserved]), fun r h1 h2 h3 => ?_, fun h => absurd h (by omega), ?_⟩
        · rw [← hjr r h1 h3]
          simp only [State.readReg64_setPC, State.readReg64_setPState,
            State.readReg64_writeReg64_ne _ _ _ _ h2, State.readReg64_writeReg64_ne _ _ _ _ h1,
            State.readReg64_writeReg64_ne _ _ _ _ h3]
        · conv => rhs; rw [split_words64 ((rawAllocatorAddrs rawMpl).ctx + 464#64) usageByClass hidx]
          simp only [sepConj_assoc]
      · refine SepWP.done rfl (by simp [hjrun]) ⟨unmapSeq', seq', hUnmL', by simp [hjrun],
          (by simp : _ = sj.sp).trans hsp1, (by simpa [State.spAligned] using hal1),
          hpsp1.trans (by simp [RawSlotPureStatePres, PureStatePres, MallocngProcPreserved]), fun r h1 _ h3 => ?_, fun h => absurd h (by omega), rfl⟩
        rw [← hjr r h1 h3]
        simp only [State.readReg64_setPC, State.readReg64_setPState,
          State.readReg64_writeReg64_ne _ _ _ _ h1]
    · have hslt := cmp_sc31_slt (by omega) hsc
      wp_steps
      wp_if hne
      · simp at hne
      · refine SepWP.done rfl (by simp [hjrun]) ⟨unmapSeq', seq', hUnmL', by simp [hjrun],
          (by simp : _ = sj.sp).trans hsp1, (by simpa [State.spAligned] using hal1),
          hpsp1.trans (by simp [RawSlotPureStatePres, PureStatePres, MallocngProcPreserved]), fun r h1 _ h3 => ?_, fun _ => ?_, rfl⟩
        · rw [← hjr r h1 h3]
          simp only [State.readReg64_setPC, State.readReg64_setPState,
            State.readReg64_writeReg64_ne _ _ _ _ h1]
        · rw [← hjr .x2 (by decide) (by decide)]
          simp only [State.readReg64_setPC, State.readReg64_setPState,
            State.readReg64_writeReg64_ne _ _ _ _ (show Reg.x2 ≠ Reg.x1 by decide)]


end CaseStudies.AlloyRlp.Proofs.Raw
