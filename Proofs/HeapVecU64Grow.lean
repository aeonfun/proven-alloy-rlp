module

public import CaseStudies.AlloyRlp.Proofs.HeapVecU8Capacity
public import CaseStudies.AlloyRlp.Proofs.HeapVecU64Placed
public import CaseStudies.AlloyRlp.Proofs.HeapVecU8Grow

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib ProofLib.ProgramReflection ProofLib.GenPlacedFetches
open VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

gen_block_fetches heap 7 alloyRlpHeapMultiLib RlpHeapPlaced 26 rebase rho sub [0 → 100]
gen_block_fetches heap 8 alloyRlpHeapMultiLib RlpHeapPlaced 64 rebase rho sub [0 → 252]

@[simp, arm64_norm, wp_norm] theorem heapU64FinishGrow_address [RlpHeapPlaced] (i : Nat) :
    (alloyRlpHeapMultiLib.blockPlacement heapMpl i).ρ
      "<alloc::raw_vec::RawVecInner>::finish_grow [local#1]" = heapPl8.base := by
  have hl : lookupBlockSym "<alloc::raw_vec::RawVecInner>::finish_grow [local#1]"
      alloyRlpHeapMultiLib.blocks = some (8, 0) := by decide
  simp [MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, hl, heapPl8]

@[simp, arm64_norm, wp_norm] theorem heapU64FinishGrow_call [RlpHeapPlaced] :
    heapPl7.base + 56#64 +
      (heapPl7.ρ "<alloc::raw_vec::RawVecInner>::finish_grow [local#1]" -
        heapPl7.base - 56#64) = heapPl8.base := by
  have ha := heapU64FinishGrow_address 7
  change heapPl7.ρ _ = _ at ha
  rw [ha]
  bv_arith

/-- The reviewed resource domain and the established Vec capacity invariant
imply the machine growth theorem's nonwrapping-doubling bound. -/
theorem heapU64Grow_capacity_domain (h : HeapContext) (n : Nat) (s : State)
    (hf : HeapResourcesFit h n s) (length capacity : Nat)
    (hlen : length < n) (hcap : capacity ≤ 2 * length + 4) :
    8 * max (2 * capacity) 4 < 2^64 := by
  have hn := hf.1
  unfold heapMaxRequest MallocngMaxAllocSize at hn
  have hm : max (2 * capacity) 4 ≤ 4 * length + 8 :=
    Nat.max_le.mpr ⟨by omega, by omega⟩
  omega

/-- The real grow_one prologue, capacity selection and BL into finish_grow.
The cutpoint is the actual callee entry, not an allocator hook. -/
theorem heapVecU64_grow_enter [RlpHeapPlaced] (s0 : State)
    (vec data : BitVec 64) (capacity : Nat) (hcap : capacity < 2^62)
    (hpc : s0.pc = heapPl7.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx0 : s0.readReg64 .x0 = vec) :
    SepWP (heapPC7.rebase heapPl7.base (fun _ => none)) heapPl8.base s0
      ((vec ↦₆₄ BitVec.ofNat 64 capacity) ∗ ((vec + 8#64) ↦₆₄ data) ∗
        memRegion (s0.sp - 64#64) 64)
      (sepPost (fun sf =>
        sf.sp = s0.sp - 64#64 ∧ sf.readReg64 .fp = s0.sp - 32#64 ∧
        sf.readReg64 .lr = heapPl7.base + 60#64 ∧
        sf.readReg64 .x0 = s0.sp - 56#64 ∧
        sf.readReg64 .x1 = BitVec.ofNat 64 capacity ∧ sf.readReg64 .x2 = data ∧
        sf.readReg64 .x3 = BitVec.ofNat 64 (max (2 * capacity) 4) ∧
        sf.readReg64 .x4 = 8#64 ∧ sf.readReg64 .x5 = 8#64 ∧
        sf.readReg64 .x19 = vec ∧
        sf.readReg64 .x20 = BitVec.ofNat 64 (max (2 * capacity) 4) ∧
        heapU8GrowStable s0 sf)
        ((vec ↦₆₄ BitVec.ofNat 64 capacity) ∗ ((vec + 8#64) ↦₆₄ data) ∗
          memRegion (s0.sp - 64#64) 32 ∗ heapU8GrowSaved (s0.sp - 64#64) s0)) := by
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
    unfold heapU8GrowSaved heapU8GrowStable MallocngProcPreserved
    rw [hmax]
    wp_steps
    wp_done
  · have hmax : max (2 * capacity) 4 = 2 * capacity := Nat.max_eq_left (by omega)
    have hguard : (4#64).ult (BitVec.ofNat 64 capacity <<< 1) = true := by bv_arith
    have hdouble : BitVec.ofNat 64 capacity <<< 1 =
        BitVec.ofNat 64 (2 * capacity) := by bv_arith
    unfold heapU8GrowSaved heapU8GrowStable MallocngProcPreserved
    rw [hmax]
    wp_steps
    wp_done

/-- The real grow_one success continuation, after finish_grow returned a
successful raw allocation result. This does not assert that allocation
succeeds: that separate callee proof remains an obligation. -/
theorem heapVecU64_grow_return [RlpHeapPlaced] (entry s0 : State)
    (vec oldData data : BitVec 64) (capacity newCapacity : Nat)
    (hpc : s0.pc = heapPl7.base + 60#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hx19 : s0.readReg64 .x19 = vec)
    (hx20 : s0.readReg64 .x20 = BitVec.ofNat 64 newCapacity)
    (hstable : heapU8GrowStable entry s0) :
    SepWP (heapPC7.rebase heapPl7.base (fun _ => none)) (entry.readReg64 .lr) s0
      ((vec ↦₆₄ BitVec.ofNat 64 capacity) ∗ ((vec + 8#64) ↦₆₄ oldData) ∗
        memRegion s0.sp 8 ∗ ((s0.sp + 8#64) ↦₆₄ 0#64) ∗
        ((s0.sp + 16#64) ↦₆₄ data) ∗
        ((s0.sp + 24#64) ↦₆₄ BitVec.ofNat 64 (8 * newCapacity)) ∗
        heapU8GrowSaved s0.sp entry)
      (sepPost (fun sf =>
        sf.sp = s0.sp + 64#64 ∧ CalleeSavedPreserved entry sf ∧
          sf.readReg64 .lr = entry.readReg64 .lr ∧ MallocngProcPreserved entry sf)
        ((vec ↦₆₄ BitVec.ofNat 64 newCapacity) ∗ ((vec + 8#64) ↦₆₄ data) ∗
          memRegion s0.sp 64)) := by
  simp only [Reg.x19, Reg.x20] at hx19 hx20
  rcases hstable with ⟨h21, h22, h23, h24, h25, h26, h27, h28, hv, hproc⟩
  unfold MallocngProcPreserved at hproc
  rcases hproc with ⟨hfs, htrace, htp, hstart, horacle, hsym, hsignal⟩
  unfold heapU8GrowSaved
  wp_steps
  unfold CalleeSavedPreserved MallocngProcPreserved
  wp_done

end CaseStudies.AlloyRlp.Proofs
