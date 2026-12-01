module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawSlotRootUnmap
import all VerifiedLibraries.Mallocng.Proofs.PlacedAllocGroupStage3

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
set_option Elab.async false

/-- Actual root-group bounce update, preserving physical and permission
accounting and every original unrelated byte. -/
theorem raw_slot_root_bounces [RlpRawPlaced]
    (s : State) (sc : Nat)
    (unmapSeq bounces : List (BitVec 8)) (seq : BitVec 8) (Frame : SepProp)
    (hsc : sc < 48) (hUnmL : unmapSeq.length = 32) (hBncL : bounces.length = 32)
    (hBnc : ∀ b ∈ bounces, b.toNat ≤ 150)
    (hpc : s.pc = rawPl26.base + allocSlotOff_root) (hrun : s.status = .Running)
    (hx22 : s.readReg64 .x22 = Obj.pageOf (rawAllocatorAddrs rawMpl).ctx)
    (hx21 : s.readReg64 .x21 = BitVec.ofNat 64 sc)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl s.mem) :
    SepWP (rawPC26.rebase rawPl26.base (fun _ => none)) (rawPl26.base + allocSlotOff_seq_join) s
      ((((rawAllocatorAddrs rawMpl).ctx + 848#64) ↦ₛ unmapSeq) ∗ (((rawAllocatorAddrs rawMpl).ctx + 880#64) ↦ₛ bounces) ∗
       (((rawAllocatorAddrs rawMpl).ctx + 912#64) ↦₈ seq) ∗ Frame)
      (fun sf P_f => ∃ bounces', bounces'.length = 32 ∧ (∀ b ∈ bounces', b.toNat ≤ 150) ∧
        sf.status = .Running ∧ sf.sp = s.sp ∧ sf.spAligned = s.spAligned ∧
        RawSlotPureStatePres s sf ∧ sf.readReg64 .x1 = BitVec.zeroExtend 64 seq ∧
        (∀ r, r ≠ .x1 → r ≠ .x3 → r ≠ .x5 → r ≠ .x7 → r ≠ .x8 → r ≠ .x9 →
          sf.readReg64 r = s.readReg64 r) ∧
        (38 < sc → sf.readReg64 .x5 = 0#64 ∧ sf.readReg64 .x7 = 1#64) ∧
        P_f = ((((rawAllocatorAddrs rawMpl).ctx + 848#64) ↦ₛ unmapSeq) ∗ (((rawAllocatorAddrs rawMpl).ctx + 880#64) ↦ₛ bounces') ∗
               (((rawAllocatorAddrs rawMpl).ctx + 912#64) ↦₈ seq) ∗ Frame))
      (fun _ => ⌜False⌝) := by
  have hf860 := raw_slot_add_860_fetch rawPl26.base (fun _ => none)
  dsimp only [allocSlotOff_root, allocSlotOff_seq_join] at hpc ⊢
  wp_steps
  wp_if hhi
  · wp_steps
    refine SepWP.done rfl (by simp [hrun]) ⟨bounces, hBncL, hBnc, by simp [hrun], by simp,
      by simp [State.spAligned], (by simp [RawSlotPureStatePres, PureStatePres, MallocngProcPreserved]), by simp, fun r h1 h3 h5 h7 _ _ => ?_, fun _ => ⟨by simp, by simp⟩, rfl⟩
    simp only [State.readReg64_setPC, State.readReg64_setPState,
      State.readReg64_writeReg64_ne _ _ _ _ h5, State.readReg64_writeReg64_ne _ _ _ _ h7,
      State.readReg64_writeReg64_ne _ _ _ _ h1, State.readReg64_writeReg64_ne _ _ _ _ h3]
  · obtain ⟨hsc7, hsc38, hsx⟩ := sub7_ule_31 hsc hhi
    have hidxU : sc - 7 < unmapSeq.length := by omega
    have hidxB : sc - 7 < bounces.length := by omega
    conv =>
      arg 4
      rw [split_rw_byte ((rawAllocatorAddrs rawMpl).ctx + 848#64) unmapSeq hidxU,
          split_rw_byte ((rawAllocatorAddrs rawMpl).ctx + 880#64) bounces hidxB]
      simp only [sepConj_assoc]
    wp_steps
    wp_if hcbz
    · refine SepWP.done rfl (by simp [hrun]) ⟨bounces, hBncL, hBnc, by simp [hrun], by simp,
        by simp [State.spAligned], (by simp [RawSlotPureStatePres, PureStatePres, MallocngProcPreserved]), by simp, fun r h1 h3 h5 h7 h8 h9 => ?_,
        fun h => absurd h (by omega), ?_⟩
      · simp only [State.readReg64_setPC, State.readReg64_setPState,
          State.readReg64_writeReg64_ne _ _ _ _ h7, State.readReg64_writeReg64_ne _ _ _ _ h5,
          State.readReg64_writeReg64_ne _ _ _ _ h8, State.readReg64_writeReg64_ne _ _ _ _ h9,
          State.readReg64_writeReg64_ne _ _ _ _ h3, State.readReg64_writeReg64_ne _ _ _ _ h1]
      · conv => rhs; rw [split_rw_byte ((rawAllocatorAddrs rawMpl).ctx + 848#64) unmapSeq hidxU,
            split_rw_byte ((rawAllocatorAddrs rawMpl).ctx + 880#64) bounces hidxB]
        simp only [sepConj_assoc]
    · wp_steps
      wp_if hgt9
      · refine SepWP.done rfl (by simp [hrun]) ⟨bounces, hBncL, hBnc, by simp [hrun], by simp,
          by simp [State.spAligned], (by simp [RawSlotPureStatePres, PureStatePres, MallocngProcPreserved]), by simp, fun r h1 h3 h5 h7 h8 h9 => ?_,
          fun h => absurd h (by omega), ?_⟩
        · simp only [State.readReg64_setPC, State.readReg64_setPState,
            State.readReg64_writeReg64_ne _ _ _ _ h9, State.readReg64_writeReg64_ne _ _ _ _ h7,
            State.readReg64_writeReg64_ne _ _ _ _ h5, State.readReg64_writeReg64_ne _ _ _ _ h8,
            State.readReg64_writeReg64_ne _ _ _ _ h3, State.readReg64_writeReg64_ne _ _ _ _ h1]
        · conv => rhs; rw [split_rw_byte ((rawAllocatorAddrs rawMpl).ctx + 848#64) unmapSeq hidxU,
              split_rw_byte ((rawAllocatorAddrs rawMpl).ctx + 880#64) bounces hidxB]
          simp only [sepConj_assoc]
      · iterate 4 wp_step
        wp_str8_cl m hm hcl hcl1
        wp_steps
        let bNew : BitVec 8 :=
          if (99#64).ule (BitVec.zeroExtend 64 (bounces[sc - 7]'hidxB)) = true
          then 150#8 else (bounces[sc - 7]'hidxB) + 1#8
        refine SepWP.done rfl (by simp [hrun]) ⟨bounces.set (sc - 7) bNew, by simp [hBncL], ?_,
          by simp [hrun], by simp, by simp [State.spAligned], (by simp [RawSlotPureStatePres, PureStatePres, MallocngProcPreserved, hm]), by simp,
          fun r h1 h3 h5 h7 h8 h9 => ?_, fun h => absurd h (by omega), ?_⟩
        · intro b hb
          rcases List.mem_or_eq_of_mem_set hb with hmem | rfl
          · exact hBnc b hmem
          · exact bounce_inc_le_150 _
        · simp only [State.readReg64_setPC, State.readReg64_setMem, State.readReg64_setPState,
            State.readReg64_writeReg64_ne _ _ _ _ h8, State.readReg64_writeReg64_ne _ _ _ _ h9,
            State.readReg64_writeReg64_ne _ _ _ _ h7, State.readReg64_writeReg64_ne _ _ _ _ h5,
            State.readReg64_writeReg64_ne _ _ _ _ h3, State.readReg64_writeReg64_ne _ _ _ _ h1]
        · conv => rhs; dsimp only [bNew]; rw [split_rw_byte ((rawAllocatorAddrs rawMpl).ctx + 848#64) unmapSeq hidxU,
              ← fold_rw_byte_set ((rawAllocatorAddrs rawMpl).ctx + 880#64) bounces hidxB]
          simp only [sepConj_assoc]
  where
    bounce_inc_le_150_check :
        ((List.range 256).all fun n =>
          let b := BitVec.ofNat 8 n
          (if (99#64).ule (BitVec.zeroExtend 64 b) = true then 150#8 else b + 1#8).toNat ≤ 150) = true := by
      decide +kernel
    bounce_inc_le_150 (b : BitVec 8) :
        (if (99#64).ule (BitVec.zeroExtend 64 b) = true then 150#8 else b + 1#8).toNat ≤ 150 := by
      have hb : BitVec.ofNat 8 b.toNat = b := by bv_omega
      have := List.all_eq_true.mp bounce_inc_le_150_check b.toNat (List.mem_range.mpr b.isLt)
      simpa [hb] using this


end CaseStudies.AlloyRlp.Proofs.Raw
