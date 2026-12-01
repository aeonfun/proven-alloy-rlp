module

public import CaseStudies.AlloyRlp.Proofs.DecodeAppendWrapper

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib ProofLib.ProgramReflection ProofLib.GenPlacedFetches
open VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

gen_block_fetches tch 7 alloyRlpTierCHeapMultiLib RlpTierCHeapPlaced 26 rebase rho sub [0 → 100]
gen_block_fetches tch 8 alloyRlpTierCHeapMultiLib RlpTierCHeapPlaced 64 rebase rho sub [0 → 252]

@[simp, arm64_norm, wp_norm] theorem appendFinishGrow_address [RlpTierCHeapPlaced] (i : Nat) :
    (alloyRlpTierCHeapMultiLib.blockPlacement tchMpl i).ρ
      "<alloc::raw_vec::RawVecInner>::finish_grow [local#1]" = tchPl8.base := by
  have hl : lookupBlockSym "<alloc::raw_vec::RawVecInner>::finish_grow [local#1]"
      alloyRlpTierCHeapMultiLib.blocks = some (8, 0) := by decide
  simp [MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, hl, tchPl8]

@[simp, arm64_norm, wp_norm] theorem appendFinishGrow_call [RlpTierCHeapPlaced] :
    tchPl7.base + 56#64 +
      (tchPl7.ρ "<alloc::raw_vec::RawVecInner>::finish_grow [local#1]" -
        tchPl7.base - 56#64) = tchPl8.base := by
  have ha := appendFinishGrow_address 7
  change tchPl7.ρ _ = _ at ha
  rw [ha]
  bv_arith

def appendGrowStable (s0 sf : State) : Prop :=
  sf.readReg64 .x21 = s0.readReg64 .x21 ∧
    sf.readReg64 .x22 = s0.readReg64 .x22 ∧
    sf.readReg64 .x23 = s0.readReg64 .x23 ∧
    sf.readReg64 .x24 = s0.readReg64 .x24 ∧
    sf.readReg64 .x25 = s0.readReg64 .x25 ∧
    sf.readReg64 .x26 = s0.readReg64 .x26 ∧
    sf.readReg64 .x27 = s0.readReg64 .x27 ∧
    sf.readReg64 .x28 = s0.readReg64 .x28 ∧
    calleeSavedVRegs sf = calleeSavedVRegs s0 ∧ MallocngProcPreserved s0 sf

def appendGrowSaved (sp : BitVec 64) (entry : State) : SepProp :=
  ((sp + 32#64) ↦₆₄ entry.readReg64 .fp) ∗
    ((sp + 40#64) ↦₆₄ entry.readReg64 .lr) ∗
    ((sp + 48#64) ↦₆₄ entry.readReg64 .x20) ∗
    ((sp + 56#64) ↦₆₄ entry.readReg64 .x19)

/-- The real grow_one prologue, capacity selection and BL into finish_grow.
The cutpoint is the actual callee entry, not an allocator hook. -/
theorem append_grow_enter [RlpTierCHeapPlaced] (s0 : State)
    (vec data : BitVec 64) (capacity : Nat) (hcap : capacity < 2^62)
    (hpc : s0.pc = tchPl7.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx0 : s0.readReg64 .x0 = vec) :
    SepWP (tchPC7.rebase tchPl7.base (fun _ => none)) tchPl8.base s0
      ((vec ↦₆₄ BitVec.ofNat 64 capacity) ∗ ((vec + 8#64) ↦₆₄ data) ∗
        memRegion (s0.sp - 64#64) 64)
      (sepPost (fun sf =>
        sf.sp = s0.sp - 64#64 ∧ sf.readReg64 .fp = s0.sp - 32#64 ∧
        sf.readReg64 .lr = tchPl7.base + 60#64 ∧
        sf.readReg64 .x0 = s0.sp - 56#64 ∧
        sf.readReg64 .x1 = BitVec.ofNat 64 capacity ∧ sf.readReg64 .x2 = data ∧
        sf.readReg64 .x3 = BitVec.ofNat 64 (max (2 * capacity) 4) ∧
        sf.readReg64 .x4 = 8#64 ∧ sf.readReg64 .x5 = 8#64 ∧
        sf.readReg64 .x19 = vec ∧
        sf.readReg64 .x20 = BitVec.ofNat 64 (max (2 * capacity) 4) ∧
        appendGrowStable s0 sf)
        ((vec ↦₆₄ BitVec.ofNat 64 capacity) ∗ ((vec + 8#64) ↦₆₄ data) ∗
          memRegion (s0.sp - 64#64) 32 ∗ appendGrowSaved (s0.sp - 64#64) s0)) := by
  simp only [Reg.x0] at hx0
  wp_conv_pre =>
    rw [memRegion_split_sub s0.sp 64 32 32,
      memRegion_split_sub s0.sp 32 8 24,
      memRegion_split_sub s0.sp 24 8 16,
      memRegion_split_sub s0.sp 16 8 8]
  simp only [memRegion_eight, sepExists_sepConj_left, sepExists_sepConj_right]
  repeat' (apply SepWP.exists_elim; intro)
  by_cases hs : 2 * capacity ≤ 4
  · have hmax : max (2 * capacity) 4 = 4 := Nat.max_eq_right hs
    have hguard : (4#64).ult (BitVec.ofNat 64 capacity <<< 1) = false := by bv_arith
    unfold appendGrowSaved appendGrowStable MallocngProcPreserved
    rw [hmax]
    wp_steps
    wp_done
  · have hmax : max (2 * capacity) 4 = 2 * capacity := Nat.max_eq_left (by omega)
    have hguard : (4#64).ult (BitVec.ofNat 64 capacity <<< 1) = true := by bv_arith
    have hdouble : BitVec.ofNat 64 capacity <<< 1 =
        BitVec.ofNat 64 (2 * capacity) := by bv_arith
    unfold appendGrowSaved appendGrowStable MallocngProcPreserved
    rw [hmax]
    wp_steps
    wp_done

/-- The real grow_one success continuation, after finish_grow returned a
successful raw allocation result. This does not assert that allocation
succeeds: that separate callee proof remains an obligation. -/
theorem append_grow_return [RlpTierCHeapPlaced] (entry s0 : State)
    (vec oldData data : BitVec 64) (capacity newCapacity : Nat)
    (hpc : s0.pc = tchPl7.base + 60#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hx19 : s0.readReg64 .x19 = vec)
    (hx20 : s0.readReg64 .x20 = BitVec.ofNat 64 newCapacity)
    (hstable : appendGrowStable entry s0) :
    SepWP (tchPC7.rebase tchPl7.base (fun _ => none)) (entry.readReg64 .lr) s0
      ((vec ↦₆₄ BitVec.ofNat 64 capacity) ∗ ((vec + 8#64) ↦₆₄ oldData) ∗
        memRegion s0.sp 8 ∗ ((s0.sp + 8#64) ↦₆₄ 0#64) ∗
        ((s0.sp + 16#64) ↦₆₄ data) ∗
        ((s0.sp + 24#64) ↦₆₄ BitVec.ofNat 64 (8 * newCapacity)) ∗
        appendGrowSaved s0.sp entry)
      (sepPost (fun sf =>
        sf.sp = s0.sp + 64#64 ∧ CalleeSavedPreserved entry sf ∧
          sf.readReg64 .lr = entry.readReg64 .lr ∧ MallocngProcPreserved entry sf)
        ((vec ↦₆₄ BitVec.ofNat 64 newCapacity) ∗ ((vec + 8#64) ↦₆₄ data) ∗
          memRegion s0.sp 64)) := by
  simp only [Reg.x19, Reg.x20] at hx19 hx20
  rcases hstable with ⟨h21, h22, h23, h24, h25, h26, h27, h28, hv, hproc⟩
  unfold MallocngProcPreserved at hproc
  rcases hproc with ⟨hfs, htrace, htp, hstart, horacle, hsym, hsignal⟩
  unfold appendGrowSaved
  wp_steps
  unfold CalleeSavedPreserved MallocngProcPreserved
  wp_done

end CaseStudies.AlloyRlp.Proofs
