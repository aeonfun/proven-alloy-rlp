module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawSlotRootSelect
import all VerifiedLibraries.Mallocng.Proofs.PlacedAllocGroupStage4

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs
open ProofLib.ProgramReflection ProofLib.GenPlacedFetches

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
set_option Elab.async false

@[simp, arm64_norm] theorem raw_slot_add_1132_fetch [RlpRawPlaced]
    (b : BitVec 64) (X : String → Option (State → State)) :
    (rawPC26.rebase b X).fetch (b + 1132#64) =
      some (.addSubImm .W64 .ADD (.gpr 4#5) (.gpr 22#5)
        ((lo12Of (rawPl26.ρ "__malloc_context")).truncate 12) false) := by
  exact fetch_rebase_addLo12_of_placeable
    (r := {off := 1132, kind := .addLo12, sym := "__malloc_context"})
    (w := 0x910002c4#32) rawPlaceable26 (by rfl_kernel) rfl
    (Or.inr (blk_relaxableAt_false_first_none (by rfl_kernel)))
    (hookAtOff?_rebase_of_placeable (b := b) (X := X)
      raw26_code_eq raw26_tree_size rawPlaceable26 (by decide))
    (by rfl_kernel) rfl
    (blk_target_ext_zero (lib := rawLib26) (pl := rawPl26)
      (sym := "__malloc_context") rfl (by rfl_kernel) rfl) rfl rfl

/-- Actual post-mmap metadata and counter stores, preserving exact physical
and permission facts for full-core absorption. -/
theorem raw_slot_root_after_mmap [RlpRawPlaced]
    (s : State) (m mb : BitVec 64) (mmapCtr : BitVec 32)
    (sc cnt_f maplen : Nat) (Frame : SepProp)
    (hsc : sc < 48) (hlo : 1 ≤ cnt_f) (hhi : cnt_f ≤ 32)
    (hMapLo : 1 ≤ maplen) (hMapHi : maplen ≤ 256)
    (hMbNeg1 : mb ≠ BitVec.allOnes 64)
    (hpc : s.pc = rawPl26.base + allocSlotOff_after_mmap) (hrun : s.status = .Running)
    (hx0 : s.readReg64 .x0 = mb) (hx19 : s.readReg64 .x19 = m)
    (hx20 : s.readReg64 .x20 = BitVec.ofNat 64 cnt_f)
    (hx22 : s.readReg64 .x22 = Obj.pageOf (rawAllocatorAddrs rawMpl).ctx)
    (hx24 : s.readReg64 .x24 = BitVec.ofNat 64 (slotStride sc))
    (hx26 : s.readReg64 .x26 = BitVec.ofNat 64 (maplen * 4096))
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl s.mem) :
    let lastIdx := cnt_f - 1
    let activeIdx := min (4080 / slotStride sc - 1) (cnt_f - 1)
    SepWP (rawPC26.rebase rawPl26.base (fun _ => none)) (rawPl26.base + allocSlotOff_pub_add) s
      ((((rawAllocatorAddrs rawMpl).ctx + 12#64) ↦₃₂ mmapCtr) ∗ ((m + 32#64) ↦₆₄ 0#64) ∗ Frame)
      (fun sf P_f =>
        sf.status = .Running ∧ sf.sp = s.sp ∧ sf.spAligned = s.spAligned ∧
        RawSlotPureStatePres s sf ∧
        sf.readReg64 .x0 = mb ∧
        sf.readReg64 .x1 = BitVec.ofNat 64 activeIdx ∧
        sf.readReg64 .x2 = BitVec.ofNat 64 lastIdx ∧
        sf.readReg64 .x28 = BitVec.ofNat 64 (lastIdx + 1) ∧
        (∀ r, r ≠ .x1 → r ≠ .x2 → r ≠ .x3 → r ≠ .x4 → r ≠ .x26 → r ≠ .x28 →
          sf.readReg64 r = s.readReg64 r) ∧
        P_f = ((((rawAllocatorAddrs rawMpl).ctx + 12#64) ↦₃₂ (mmapCtr + 1#32)) ∗
               ((m + 32#64) ↦₆₄ (BitVec.ofNat 64 maplen <<< 12)) ∗ Frame))
      (fun _ => ⌜False⌝) := by
  have hf1132 := raw_slot_add_1132_fetch rawPl26.base (fun _ => none)
  intro lastIdx activeIdx
  dsimp only [allocSlotOff_after_mmap, allocSlotOff_pub_add] at hpc ⊢
  have ⟨hsLo, hsHi⟩ := slotStride_bounds_48 hsc
  have hqLt : 4080 / slotStride sc < 256 := Nat.div_lt_of_lt_mul (by omega)
  have hsNe0 : BitVec.ofNat 64 (slotStride sc) ≠ 0#64 := by
    intro h; have ht := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat] at ht; change slotStride sc % 2 ^ 64 = 0 at ht
    rw [Nat.mod_eq_of_lt (by omega)] at ht; omega
  have hMapSh : BitVec.ofNat 64 (maplen * 4096) >>> 12 = BitVec.ofNat 64 maplen := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    change (maplen * 4096 % 2 ^ 64) / 4096 = maplen % 2 ^ 64
    rw [Nat.mod_eq_of_lt (by omega : maplen * 4096 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : maplen < 2 ^ 64), Nat.mul_div_cancel _ (by omega)]
  have hMapHi52 : BitVec.ofNat 64 maplen &&& BitVec.ofNat 64 (2 ^ 52 - 1) = BitVec.ofNat 64 maplen := by
    apply BitVec.eq_of_toNat_eq
    change (maplen % 2 ^ 64) &&& (2 ^ 52 - 1) = maplen % 2 ^ 64
    rw [Nat.mod_eq_of_lt (by omega : maplen < 2 ^ 64), Nat.and_two_pow_sub_one_eq_mod _ 52,
        Nat.mod_eq_of_lt (by omega : maplen < 2 ^ 52)]
  have hDiv : (4080#64 / BitVec.ofNat 64 (slotStride sc)) = BitVec.ofNat 64 (4080 / slotStride sc) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_udiv, BitVec.toNat_ofNat]
    change (4080 / (slotStride sc % (2 ^ 64))) = (4080 / slotStride sc) % (2 ^ 64)
    rw [Nat.mod_eq_of_lt (by omega : slotStride sc < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : 4080 / slotStride sc < 2 ^ 64)]
  have hClamp := root_clamp_eq hqLt hlo hhi
  dsimp only at hClamp
  have hwQ : BitVec.setWidth 32 (BitVec.ofNat 64 (4080 / slotStride sc)) =
      BitVec.ofNat 32 (4080 / slotStride sc) := by bv_omega
  have hwC : BitVec.setWidth 32 (BitVec.ofNat 64 cnt_f) = BitVec.ofNat 32 cnt_f := by bv_omega
  have hwC1 : BitVec.ofNat 32 cnt_f - 1#32 = BitVec.ofNat 32 (cnt_f - 1) := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    change (2 ^ 32 - 1 + cnt_f % 2 ^ 32) % 2 ^ 32 = (cnt_f - 1) % 2 ^ 32
    rw [Nat.mod_eq_of_lt (by omega : cnt_f < 2 ^ 32),
        show (2 ^ 32 - 1 + cnt_f) % 2 ^ 32 = cnt_f - 1 by omega,
        Nat.mod_eq_of_lt (by omega)]
  rw [hwQ, hwC, hwC1] at hClamp
  have h31 : (BitVec.ofNat 64 cnt_f)[31] = false := by
    rw [BitVec.getElem_eq_testBit_toNat, BitVec.toNat_ofNat]
    change Nat.testBit (cnt_f % 2 ^ 64) 31 = false
    rw [Nat.mod_eq_of_lt (by omega : cnt_f < 2 ^ 64)]
    exact Nat.testBit_lt_two_pow (by omega : cnt_f < 2 ^ 31)
  wp_sym_steps
  wp_if hneg1
  · exfalso; apply hMbNeg1
    have hall : (BitVec.allOnes 64).toNat = 2 ^ 64 - 1 := by decide
    apply BitVec.eq_of_toNat_eq; rw [hall]
    have ht := congrArg BitVec.toNat hneg1
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at ht
    change (mb.toNat + 1) % 2 ^ 64 = 0 at ht; omega
  · iterate 8 wp_step
    wp_str64_cl m1 hm1 hcl hcl1
    iterate 6 wp_step
    wp_str32_cl m2 hm2 hcl1 hcl2
    wp_steps
    refine SepWP.done rfl (by simp [hrun]) ⟨by simp [hrun], by simp, by simp [State.spAligned],
      (by simp [RawSlotPureStatePres, PureStatePres, MallocngProcPreserved, hm1, hm2]), by simpa using hx0, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [activeIdx, hsNe0, hDiv, hwQ] using hClamp
    · simp [lastIdx]; bv_omega
    · simp [lastIdx, h31]
      rw [show cnt_f - 1 + 1 = cnt_f by omega]
      apply BitVec.eq_of_toNat_eq
      change (cnt_f % 2 ^ 64) &&& (2 ^ 32 - 1) = cnt_f % 2 ^ 64
      rw [Nat.mod_eq_of_lt (by omega : cnt_f < 2 ^ 64),
          Nat.and_two_pow_sub_one_eq_mod _ 32, Nat.mod_eq_of_lt (by omega : cnt_f < 2 ^ 32)]
    · intro r r1 r2 r3 r4 r26 r28
      simp only [State.readReg64_setPC, State.readReg64_setMem, State.readReg64_setPState,
        State.readReg64_writeReg64_ne _ _ _ _ r1, State.readReg64_writeReg64_ne _ _ _ _ r2,
        State.readReg64_writeReg64_ne _ _ _ _ r3, State.readReg64_writeReg64_ne _ _ _ _ r4,
        State.readReg64_writeReg64_ne _ _ _ _ r26, State.readReg64_writeReg64_ne _ _ _ _ r28]
    · congr 2


end CaseStudies.AlloyRlp.Proofs.Raw
