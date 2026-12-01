module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawSlotCountDispatch
import all VerifiedLibraries.Mallocng.Proofs.PlacedAllocGroupStage3

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs
open ProofLib.ProgramReflection ProofLib.GenPlacedFetches

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
set_option Elab.async false

@[simp, arm64_norm] theorem raw_slot_add_860_fetch [RlpRawPlaced]
    (b : BitVec 64) (X : String → Option (State → State)) :
    (rawPC26.rebase b X).fetch (b + 860#64) =
      some (.addSubImm .W64 .ADD (.gpr 5#5) (.gpr 22#5)
        ((lo12Of (rawPl26.ρ "__malloc_context")).truncate 12) false) := by
  exact fetch_rebase_addLo12_of_placeable
    (r := {off := 860, kind := .addLo12, sym := "__malloc_context"})
    (w := 0x910002c5#32) rawPlaceable26 (by rfl_kernel) rfl
    (Or.inr (blk_relaxableAt_false_first_none (by rfl_kernel)))
    (hookAtOff?_rebase_of_placeable (b := b) (X := X)
      raw26_code_eq raw26_tree_size rawPlaceable26 (by decide))
    (by rfl_kernel) rfl
    (blk_target_ext_zero (lib := rawLib26) (pl := rawPl26)
      (sym := "__malloc_context") rfl (by rfl_kernel) rfl) rfl rfl

@[simp, arm64_norm] theorem raw_slot_add_988_fetch [RlpRawPlaced]
    (b : BitVec 64) (X : String → Option (State → State)) :
    (rawPC26.rebase b X).fetch (b + 988#64) =
      some (.addSubImm .W64 .ADD (.gpr 3#5) (.gpr 22#5)
        ((lo12Of (rawPl26.ρ "__malloc_context")).truncate 12) false) := by
  exact fetch_rebase_addLo12_of_placeable
    (r := {off := 988, kind := .addLo12, sym := "__malloc_context"})
    (w := 0x910002c3#32) rawPlaceable26 (by rfl_kernel) rfl
    (Or.inr (blk_relaxableAt_false_first_none (by rfl_kernel)))
    (hookAtOff?_rebase_of_placeable (b := b) (X := X)
      raw26_code_eq raw26_tree_size rawPlaceable26 (by decide))
    (by rfl_kernel) rfl
    (blk_target_ext_zero (lib := rawLib26) (pl := rawPl26)
      (sym := "__malloc_context") rfl (by rfl_kernel) rfl) rfl rfl

@[simp, arm64_norm] theorem raw_slot_add_1352_fetch [RlpRawPlaced]
    (b : BitVec 64) (X : String → Option (State → State)) :
    (rawPC26.rebase b X).fetch (b + 1352#64) =
      some (.addSubImm .W64 .ADD (.gpr 1#5) (.gpr 22#5)
        ((lo12Of (rawPl26.ρ "__malloc_context")).truncate 12) false) := by
  exact fetch_rebase_addLo12_of_placeable
    (r := {off := 1352, kind := .addLo12, sym := "__malloc_context"})
    (w := 0x910002c1#32) rawPlaceable26 (by rfl_kernel) rfl
    (Or.inr (blk_relaxableAt_false_first_none (by rfl_kernel)))
    (hookAtOff?_rebase_of_placeable (b := b) (X := X)
      raw26_code_eq raw26_tree_size rawPlaceable26 (by decide))
    (by rfl_kernel) rfl
    (blk_target_ext_zero (lib := rawLib26) (pl := rawPl26)
      (sym := "__malloc_context") rfl (by rfl_kernel) rfl) rfl rfl

@[simp, arm64_norm] theorem raw_slot_add_1372_fetch [RlpRawPlaced]
    (b : BitVec 64) (X : String → Option (State → State)) :
    (rawPC26.rebase b X).fetch (b + 1372#64) =
      some (.addSubImm .W64 .ADD (.gpr 3#5) (.gpr 22#5)
        ((lo12Of (rawPl26.ρ "__malloc_context")).truncate 12) false) := by
  exact fetch_rebase_addLo12_of_placeable
    (r := {off := 1372, kind := .addLo12, sym := "__malloc_context"})
    (w := 0x910002c3#32) rawPlaceable26 (by rfl_kernel) rfl
    (Or.inr (blk_relaxableAt_false_first_none (by rfl_kernel)))
    (hookAtOff?_rebase_of_placeable (b := b) (X := X)
      raw26_code_eq raw26_tree_size rawPlaceable26 (by decide))
    (by rfl_kernel) rfl
    (blk_target_ext_zero (lib := rawLib26) (pl := rawPl26)
      (sym := "__malloc_context") rfl (by rfl_kernel) rfl) rfl rfl

theorem raw_slot_unmap_zero_loop [RlpRawPlaced] :
    ∀ (rem : Nat) (s : State) (bs : List (BitVec 8)) (seqOld : BitVec 8) (Frame : SepProp),
      1 ≤ rem → rem ≤ 32 → bs.length = rem →
      s.pc = rawPl26.base + allocSlotOff_unmap_loop → s.status = .Running →
      s.readReg64 .x1 = (rawAllocatorAddrs rawMpl).ctx + BitVec.ofNat 64 (848 + (32 - rem)) →
      s.readReg64 .x3 = (rawAllocatorAddrs rawMpl).ctx + 880#64 →
      s.readReg64 .x22 = Obj.pageOf (rawAllocatorAddrs rawMpl).ctx →
      alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl s.mem →
      SepWP (rawPC26.rebase rawPl26.base (fun _ => none)) (rawPl26.base + allocSlotOff_seq_after) s
        ((((rawAllocatorAddrs rawMpl).ctx + BitVec.ofNat 64 (848 + (32 - rem))) ↦ₛ bs) ∗
         (((rawAllocatorAddrs rawMpl).ctx + 912#64) ↦₈ seqOld) ∗ Frame)
        (fun sf P_f => sf.status = .Running ∧ sf.sp = s.sp ∧ sf.spAligned = s.spAligned ∧
          RawSlotPureStatePres s sf ∧
          (∀ r, r ≠ .x1 → r ≠ .x3 → sf.readReg64 r = s.readReg64 r) ∧
          P_f = ((((rawAllocatorAddrs rawMpl).ctx + BitVec.ofNat 64 (848 + (32 - rem))) ↦ₛ List.replicate rem 0#8) ∗
                 (((rawAllocatorAddrs rawMpl).ctx + 912#64) ↦₈ 1#8) ∗ Frame))
        (fun _ => ⌜False⌝) := by
  intro rem
  induction rem with
  | zero => intro _ _ _ _ h1; omega
  | succ k ih =>
    intro s bs seqOld Frame _ hk32 hlen hpc hrun hx1 hx3 hx22 hcl
    have hf1352 := raw_slot_add_1352_fetch rawPl26.base (fun _ => none)
    cases bs with
    | nil => simp at hlen
    | cons b0 rest =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      cases k with
      | zero =>
        cases rest with
        | cons _ _ => simp at hlen
        | nil =>
          have h1eq : (rawAllocatorAddrs rawMpl).ctx + BitVec.ofNat 64 (848 + (32 - 1)) = (rawAllocatorAddrs rawMpl).ctx + 879#64 := rfl
          have h1next : (rawAllocatorAddrs rawMpl).ctx + 879#64 + 1#64 = (rawAllocatorAddrs rawMpl).ctx + 880#64 := by bv_robdd
          dsimp only [allocSlotOff_unmap_loop, allocSlotOff_seq_after] at hpc ⊢
          rw [h1eq] at hx1 ⊢
          conv => arg 4; simp only [pointsToBytes_cons, pointsToBytes_nil, sepConj_emp, sepConj_assoc]
          wp_str8_cl m1 hm1 hcl hcl1
          iterate 4 wp_step
          wp_str8_cl m2 hm2 hcl1 hcl2
          wp_steps
          have hperm := hm2.trans hm1
          refine SepWP.done rfl (by simp [hrun]) ⟨by simp [hrun], by simp, by simp [State.spAligned],
            (by simp [RawSlotPureStatePres, PureStatePres, MallocngProcPreserved, hperm]), ?_, ?_⟩
          · intro r hr1 hr3
            simp only [State.readReg64_setPC, State.readReg64_setMem, State.readReg64_setPState,
              State.readReg64_writeReg64_ne _ _ _ _ hr3, State.readReg64_writeReg64_ne _ _ _ _ hr1]
          · simp [List.replicate, pointsToBytes_cons, pointsToBytes_nil, sepConj_emp]
      | succ m =>
        have hoff0 : 848 + (32 - (m + 1 + 1)) = 878 - m := by omega
        have hoff1 : 848 + (32 - (m + 1)) = 879 - m := by omega
        have hstep_addr : (rawAllocatorAddrs rawMpl).ctx + BitVec.ofNat 64 (878 - m) + 1#64 =
            (rawAllocatorAddrs rawMpl).ctx + BitVec.ofNat 64 (879 - m) := by
          rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega
        rw [hoff0] at hx1 ⊢
        dsimp only [allocSlotOff_unmap_loop, allocSlotOff_seq_after] at hpc ⊢
        conv => arg 4; simp only [pointsToBytes_cons, hstep_addr, sepConj_assoc]
        wp_str8_cl m1 hm1 hcl hcl1
        iterate 2 wp_step
        have hperm := hm1
        wp_if hbr
        · refine raw_slot_seq_loaded hcl1 (mid := rawPl26.base + allocSlotOff_unmap_loop)
            (post := fun sj Pj =>
              (sj.sp = s.sp ∧ sj.spAligned = s.spAligned ∧ RawSlotPureStatePres s sj ∧
                sj.readReg64 .x1 = (rawAllocatorAddrs rawMpl).ctx + BitVec.ofNat 64 (879 - m) ∧
                sj.readReg64 .x3 = (rawAllocatorAddrs rawMpl).ctx + 880#64 ∧ sj.readReg64 .x22 = Obj.pageOf (rawAllocatorAddrs rawMpl).ctx ∧
                ∀ r, r ≠ .x1 → sj.readReg64 r = s.readReg64 r) ∧
              Pj = ((((rawAllocatorAddrs rawMpl).ctx + BitVec.ofNat 64 (879 - m)) ↦ₛ rest) ∗
                (((rawAllocatorAddrs rawMpl).ctx + 912#64) ↦₈ seqOld) ∗
                (((rawAllocatorAddrs rawMpl).ctx + BitVec.ofNat 64 (878 - m)) ↦₈ 0#8) ∗ Frame)) ?_ ?_
          · refine SepWP.done rfl (by simp [hrun]) ⟨⟨by simp, by simp [State.spAligned], (by simp [RawSlotPureStatePres, PureStatePres, MallocngProcPreserved, hperm]),
              by simp, by simpa using hx3, by simpa using hx22, ?_⟩,
              by ac_rfl⟩
            intro r hr1
            simp only [State.readReg64_setPC, State.readReg64_setMem, State.readReg64_setPState,
              State.readReg64_writeReg64_ne _ _ _ _ hr1]
          · intro sj Pj hjpc hjrun ⟨⟨hsp, hal, hpsp, hj1, hj3, hj22, hjr⟩, hPj⟩ hclj
            subst hPj
            rw [← hoff1] at hj1
            conv => arg 4; rw [← hoff1]
            have hrec := ih sj rest seqOld
              ((((rawAllocatorAddrs rawMpl).ctx + BitVec.ofNat 64 (878 - m)) ↦₈ 0#8) ∗ Frame)
              (by omega) (by omega) hlen hjpc hjrun hj1 hj3 hj22 hclj
            dsimp only [allocSlotOff_seq_after] at hrec
            refine SepWP.mono hrec ?_
            intro sf P_f _ _ ⟨hsfrun, hsp2, hal2, hpsp2, hregs2, hPf⟩
            refine ⟨hsfrun, hsp2.trans hsp, hal2.trans hal, hpsp.trans hpsp2,
              fun r hr1 hr3 => (hregs2 r hr1 hr3).trans (hjr r hr1), ?_⟩
            rw [hPf, hoff1]
            simp only [List.replicate_succ, pointsToBytes_cons, hstep_addr]
            ac_rfl
        · exfalso
          bv_omega


end CaseStudies.AlloyRlp.Proofs.Raw
