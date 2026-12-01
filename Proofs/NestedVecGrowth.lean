module

public import CaseStudies.AlloyRlp.Proofs.TierCVecU64Growth

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib ProofLib.ProgramReflection ProofLib.GenPlacedFetches
open VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

gen_block_fetches nested 4 alloyRlpTierCHeapMultiLib RlpTierCHeapPlaced 22 rebase rho sub [0 → 84]
gen_block_fetches nested 5 alloyRlpTierCHeapMultiLib RlpTierCHeapPlaced 12 rebase rho sub [0 → 44]
gen_block_fetches nested 45 alloyRlpTierCHeapMultiLib RlpTierCHeapPlaced 26 rebase rho sub [0 → 100]
gen_block_fetches nested 46 alloyRlpTierCHeapMultiLib RlpTierCHeapPlaced 45 rebase rho sub [0 → 176]

/- Actual outer Vec<Vec<u8>> growth: descriptors are 24-byte values with
alignment eight. Every path below is rechecked over Tier C's block 45/46
instruction bytes and relocations; child contents stay in the separating frame. -/
@[simp, arm64_norm, wp_norm] theorem nestedOuterFinishGrow_address [RlpTierCHeapPlaced] (i : Nat) :
    (alloyRlpTierCHeapMultiLib.blockPlacement nestedMpl i).ρ
      "<alloc::raw_vec::RawVecInner>::finish_grow [libstd]" = nestedPl46.base := by
  have hl : lookupBlockSym "<alloc::raw_vec::RawVecInner>::finish_grow [libstd]"
      alloyRlpTierCHeapMultiLib.blocks = some (46, 0) := by decide
  simp [MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, hl, nestedPl46]

@[simp, arm64_norm, wp_norm] theorem nestedOuterFinishGrow_call [RlpTierCHeapPlaced] :
    nestedPl45.base + 56#64 +
      (nestedPl45.ρ "<alloc::raw_vec::RawVecInner>::finish_grow [libstd]" -
        nestedPl45.base - 56#64) = nestedPl46.base := by
  have ha := nestedOuterFinishGrow_address 7
  change nestedPl45.ρ _ = _ at ha
  rw [ha]
  bv_arith


/-- The real grow_one prologue, capacity selection and BL into finish_grow.
The cutpoint is the actual callee entry, not an allocator hook. -/
theorem nestedOuter_grow_enter [RlpTierCHeapPlaced] (s0 : State)
    (vec data : BitVec 64) (capacity : Nat) (hcap : capacity < 2^62)
    (hpc : s0.pc = nestedPl45.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx0 : s0.readReg64 .x0 = vec) :
    SepWP (nestedPC45.rebase nestedPl45.base (fun _ => none)) nestedPl46.base s0
      ((vec ↦₆₄ BitVec.ofNat 64 capacity) ∗ ((vec + 8#64) ↦₆₄ data) ∗
        memRegion (s0.sp - 64#64) 64)
      (sepPost (fun sf =>
        sf.sp = s0.sp - 64#64 ∧ sf.readReg64 .fp = s0.sp - 32#64 ∧
        sf.readReg64 .lr = nestedPl45.base + 60#64 ∧
        sf.readReg64 .x0 = s0.sp - 56#64 ∧
        sf.readReg64 .x1 = BitVec.ofNat 64 capacity ∧ sf.readReg64 .x2 = data ∧
        sf.readReg64 .x3 = BitVec.ofNat 64 (max (2 * capacity) 4) ∧
        sf.readReg64 .x4 = 8#64 ∧ sf.readReg64 .x5 = 24#64 ∧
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
theorem nestedOuter_grow_return [RlpTierCHeapPlaced] (entry s0 : State)
    (vec oldData data : BitVec 64) (capacity newCapacity : Nat)
    (hpc : s0.pc = nestedPl45.base + 60#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hx19 : s0.readReg64 .x19 = vec)
    (hx20 : s0.readReg64 .x20 = BitVec.ofNat 64 newCapacity)
    (hstable : heapU8GrowStable entry s0) :
    SepWP (nestedPC45.rebase nestedPl45.base (fun _ => none)) (entry.readReg64 .lr) s0
      ((vec ↦₆₄ BitVec.ofNat 64 capacity) ∗ ((vec + 8#64) ↦₆₄ oldData) ∗
        memRegion s0.sp 8 ∗ ((s0.sp + 8#64) ↦₆₄ 0#64) ∗
        ((s0.sp + 16#64) ↦₆₄ data) ∗
        ((s0.sp + 24#64) ↦₆₄ BitVec.ofNat 64 (24 * newCapacity)) ∗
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

@[simp, arm64_norm, wp_norm] theorem nestedOuterFinish_realloc_call [RlpTierCHeapPlaced] :
    nestedPl46.base + 88#64 +
      (nestedPl46.ρ "__rustc::__rust_realloc" - nestedPl46.base - 88#64) = nestedPl5.base := by
  have hl : lookupBlockSym "__rustc::__rust_realloc" alloyRlpTierCHeapMultiLib.blocks = some (5, 0) := by decide
  have ha : nestedPl46.ρ "__rustc::__rust_realloc" = nestedPl5.base := by
    simp [nestedPl46, nestedPl5, MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, hl]
  rw [ha]
  bv_arith

/-- The real descriptor finish_grow reaches the Rust reallocation shim with
old/new requests multiplied by 24 and alignment eight. Multiplication overflow
and the size-error tail are excluded by request bounds, not allocator success. -/
theorem nestedOuter_finish_realloc_enter [RlpTierCHeapPlaced] (s0 : State)
    (out data : BitVec 64) (oldCapacity capacity : Nat)
    (hold : 0 < oldCapacity) (holdb : oldCapacity < 2^64)
    (hpos : 0 < capacity) (hcap : capacity < 2^58)
    (hpc : s0.pc = nestedPl46.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hx0 : s0.readReg64 .x0 = out)
    (hx1 : s0.readReg64 .x1 = BitVec.ofNat 64 oldCapacity)
    (hx2 : s0.readReg64 .x2 = data)
    (hx3 : s0.readReg64 .x3 = BitVec.ofNat 64 capacity)
    (hx4 : s0.readReg64 .x4 = 8#64) (hx5 : s0.readReg64 .x5 = 24#64) :
    SepWP (nestedPC46.rebase nestedPl46.base (fun _ => none)) (nestedPl5.base) s0
      (memRegion out 24 ∗ memRegion (s0.sp - 48#64) 48)
      (sepPost (fun sf =>
        sf.sp = s0.sp - 48#64 ∧ sf.readReg64 .fp = s0.sp - 48#64 ∧
        sf.readReg64 .lr = nestedPl46.base + 92#64 ∧
        sf.readReg64 .x0 = data ∧ sf.readReg64 .x1 = BitVec.ofNat 64 (24 * oldCapacity) ∧
        sf.readReg64 .x2 = 8#64 ∧ sf.readReg64 .x3 = BitVec.ofNat 64 (24 * capacity) ∧
        sf.readReg64 .x19 = out ∧ sf.readReg64 .x20 = BitVec.ofNat 64 (24 * capacity) ∧
        sf.readReg64 .x21 = 8#64 ∧ heapU64FinishStable s0 sf)
        (memRegion out 24 ∗ heapU64FinishSaved (s0.sp - 48#64) s0)) := by
  have hhigh : BitVec.truncate 64
      ((24#128 * BitVec.zeroExtend 128 (BitVec.ofNat 64 capacity)) >>> 64) = 0#64 := by
    bv_arith
  have hmul : 24#64 * BitVec.ofNat 64 capacity = BitVec.ofNat 64 (24 * capacity) := by bv_arith
  have hlimit : (BitVec.ofNat 64 (24 * capacity)).ule (9223372036854775800#64) = true := by bv_arith
  have halign : (8#64).ule (BitVec.ofNat 64 (24 * capacity)) = true := by bv_arith
  have hnz : BitVec.ofNat 64 oldCapacity ≠ 0#64 := by bv_arith
  simp only [Reg.x0, Reg.x1, Reg.x2, Reg.x3, Reg.x4, Reg.x5] at hx0 hx1 hx2 hx3 hx4 hx5
  wp_conv_pre =>
    rw [memRegion_split_sub s0.sp 48 8 40, memRegion_split_sub s0.sp 40 8 32,
      memRegion_split_sub s0.sp 32 8 24, memRegion_split_sub s0.sp 24 8 16,
      memRegion_split_sub s0.sp 16 8 8]
  simp only [memRegion_eight, sepExists_sepConj_left, sepExists_sepConj_right]
  repeat' (apply SepWP.exists_elim; intro)
  unfold heapU64FinishSaved heapU64FinishStable MallocngProcPreserved
  wp_steps
  wp_done

/-- The first allocation follows the same checked size arithmetic to the real
compiler-marker call. The allocator frame is untouched throughout this prefix. -/
theorem nestedOuter_finish_alloc_enter [RlpTierCHeapPlaced] (s0 : State)
    (out : BitVec 64) (capacity : Nat) (hpos : 0 < capacity) (hcap : capacity < 2^58)
    (hpc : s0.pc = nestedPl46.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hx0 : s0.readReg64 .x0 = out) (hx1 : s0.readReg64 .x1 = 0#64)
    (hx3 : s0.readReg64 .x3 = BitVec.ofNat 64 capacity)
    (hx4 : s0.readReg64 .x4 = 8#64) (hx5 : s0.readReg64 .x5 = 24#64) :
    SepWP (nestedPC46.rebase nestedPl46.base (fun _ => none)) (nestedPl46.base + 104#64) s0
      (memRegion out 24 ∗ memRegion (s0.sp - 48#64) 48)
      (sepPost (fun sf =>
        sf.sp = s0.sp - 48#64 ∧ sf.readReg64 .fp = s0.sp - 48#64 ∧
        sf.readReg64 .x19 = out ∧ sf.readReg64 .x20 = BitVec.ofNat 64 (24 * capacity) ∧
        sf.readReg64 .x21 = 8#64 ∧ heapU64FinishStable s0 sf)
        (memRegion out 24 ∗ heapU64FinishSaved (s0.sp - 48#64) s0)) := by
  have hhigh : BitVec.truncate 64
      ((24#128 * BitVec.zeroExtend 128 (BitVec.ofNat 64 capacity)) >>> 64) = 0#64 := by
    bv_arith
  have hmul : 24#64 * BitVec.ofNat 64 capacity = BitVec.ofNat 64 (24 * capacity) := by bv_arith
  have hlimit : (BitVec.ofNat 64 (24 * capacity)).ule (9223372036854775800#64) = true := by bv_arith
  have hnz : BitVec.ofNat 64 (24 * capacity) ≠ 0#64 := by bv_arith
  simp only [Reg.x0, Reg.x1, Reg.x3, Reg.x4, Reg.x5] at hx0 hx1 hx3 hx4 hx5
  wp_conv_pre =>
    rw [memRegion_split_sub s0.sp 48 8 40, memRegion_split_sub s0.sp 40 8 32,
      memRegion_split_sub s0.sp 32 8 24, memRegion_split_sub s0.sp 24 8 16,
      memRegion_split_sub s0.sp 16 8 8]
  simp only [memRegion_eight, sepExists_sepConj_left, sepExists_sepConj_right]
  repeat' (apply SepWP.exists_elim; intro)
  unfold heapU64FinishSaved heapU64FinishStable MallocngProcPreserved
  wp_steps
  wp_done

/-- Both real allocator-return cutpoints write the successful result triple,
restore all five saved registers and return through the 48-byte frame.
Non-nullness will come from the allocator contract at composition time. -/
theorem nestedOuter_finish_ok [RlpTierCHeapPlaced] (entry s0 : State)
    (out data request : BitVec 64) (viaMalloc : Bool) (hne : data ≠ 0#64)
    (hpc : s0.pc = nestedPl46.base + (if viaMalloc then 120#64 else 92#64))
    (hrun : s0.status = .Running) (hsp : s0.spAligned = true)
    (hx0 : s0.readReg64 .x0 = data)
    (hx19 : s0.readReg64 .x19 = out) (hx20 : s0.readReg64 .x20 = request)
    (hstable : heapU64FinishStable entry s0) :
    SepWP (nestedPC46.rebase nestedPl46.base (fun _ => none)) (entry.readReg64 .lr) s0
      (memRegion out 24 ∗ heapU64FinishSaved s0.sp entry)
      (sepPost (fun sf =>
        sf.sp = s0.sp + 48#64 ∧ CalleeSavedPreserved entry sf ∧
          sf.readReg64 .lr = entry.readReg64 .lr ∧ MallocngProcPreserved entry sf)
        ((out ↦₆₄ 0#64) ∗ ((out + 8#64) ↦₆₄ data) ∗
          ((out + 16#64) ↦₆₄ request) ∗ memRegion s0.sp 48)) := by
  have hbeq : (data == 0#64) = false := beq_false_of_ne hne
  simp only [Reg.x0, Reg.x19, Reg.x20] at hx0 hx19 hx20
  rcases hstable with ⟨h22, h23, h24, h25, h26, h27, h28, hv, hproc⟩
  unfold MallocngProcPreserved at hproc
  rcases hproc with ⟨hfs, htrace, htp, hstart, horacle, hsym, hsignal⟩
  wp_conv_pre =>
    rw [memRegion_split out 8 16 (by decide),
      memRegion_split (out + 8#64) 8 8 (by decide)]
  simp only [memRegion_eight, sepExists_sepConj_left, sepExists_sepConj_right]
  repeat' (apply SepWP.exists_elim; intro)
  unfold heapU64FinishSaved
  cases viaMalloc <;> simp only [Bool.false_eq_true, ↓reduceIte] at hpc <;> wp_steps
  all_goals
    unfold CalleeSavedPreserved MallocngProcPreserved
    wp_done

end CaseStudies.AlloyRlp.Proofs
