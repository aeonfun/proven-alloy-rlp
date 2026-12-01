module

public import CaseStudies.AlloyRlp.Proofs.HeapVecU8Capacity
public import CaseStudies.AlloyRlp.Proofs.HeapPlaced

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib ProofLib.ProgramReflection ProofLib.GenPlacedFetches
open VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

gen_block_fetches heap 65 alloyRlpHeapMultiLib RlpHeapPlaced 24 rebase rho sub [0 → 92]
gen_block_fetches heap 66 alloyRlpHeapMultiLib RlpHeapPlaced 42 rebase rho sub [0 → 164]

@[simp, arm64_norm, wp_norm] theorem heapU8FinishGrow_address [RlpHeapPlaced] (i : Nat) :
    (alloyRlpHeapMultiLib.blockPlacement heapMpl i).ρ
      "<alloc::raw_vec::RawVecInner>::finish_grow [liballoc]" = heapPl66.base := by
  have hl : lookupBlockSym "<alloc::raw_vec::RawVecInner>::finish_grow [liballoc]"
      alloyRlpHeapMultiLib.blocks = some (66, 0) := by decide
  simp [MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, hl, heapPl66]

@[simp, arm64_norm, wp_norm] theorem heapU8FinishGrow_call [RlpHeapPlaced] :
    heapPl65.base + 48#64 +
      (heapPl65.ρ "<alloc::raw_vec::RawVecInner>::finish_grow [liballoc]" -
        heapPl65.base - 48#64) = heapPl66.base := by
  have ha := heapU8FinishGrow_address 65
  change heapPl65.ρ _ = _ at ha
  rw [ha]
  bv_arith

def heapU8GrowStable (s0 sf : State) : Prop :=
  sf.readReg64 .x21 = s0.readReg64 .x21 ∧
    sf.readReg64 .x22 = s0.readReg64 .x22 ∧
    sf.readReg64 .x23 = s0.readReg64 .x23 ∧
    sf.readReg64 .x24 = s0.readReg64 .x24 ∧
    sf.readReg64 .x25 = s0.readReg64 .x25 ∧
    sf.readReg64 .x26 = s0.readReg64 .x26 ∧
    sf.readReg64 .x27 = s0.readReg64 .x27 ∧
    sf.readReg64 .x28 = s0.readReg64 .x28 ∧
    calleeSavedVRegs sf = calleeSavedVRegs s0 ∧ MallocngProcPreserved s0 sf

def heapU8GrowSaved (sp : BitVec 64) (entry : State) : SepProp :=
  ((sp + 32#64) ↦₆₄ entry.readReg64 .fp) ∗
    ((sp + 40#64) ↦₆₄ entry.readReg64 .lr) ∗
    ((sp + 48#64) ↦₆₄ entry.readReg64 .x20) ∗
    ((sp + 56#64) ↦₆₄ entry.readReg64 .x19)

/-- The reviewed resource domain and the established Vec capacity invariant
imply the machine growth theorem's nonwrapping-doubling bound. -/
theorem heapU8Grow_capacity_domain (h : HeapContext) (n : Nat) (s : State)
    (hf : HeapResourcesFit h n s) (length capacity : Nat)
    (hlen : length ≤ n) (hcap : capacity ≤ 2 * length + 8) : capacity < 2^62 := by
  have hn := heap_resource_input_bound h n s hf
  omega

/-- The real grow_one prologue, capacity selection and BL into finish_grow.
The cutpoint is the actual callee entry, not an allocator hook. -/
theorem heapVecU8_grow_enter [RlpHeapPlaced] (s0 : State)
    (vec data : BitVec 64) (capacity : Nat) (hcap : capacity < 2^62)
    (hpc : s0.pc = heapPl65.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx0 : s0.readReg64 .x0 = vec) :
    SepWP (heapPC65.rebase heapPl65.base (fun _ => none)) heapPl66.base s0
      ((vec ↦₆₄ BitVec.ofNat 64 capacity) ∗ ((vec + 8#64) ↦₆₄ data) ∗
        memRegion (s0.sp - 64#64) 64)
      (sepPost (fun sf =>
        sf.sp = s0.sp - 64#64 ∧ sf.readReg64 .fp = s0.sp - 32#64 ∧
        sf.readReg64 .lr = heapPl65.base + 52#64 ∧
        sf.readReg64 .x0 = s0.sp - 56#64 ∧
        sf.readReg64 .x1 = BitVec.ofNat 64 capacity ∧ sf.readReg64 .x2 = data ∧
        sf.readReg64 .x3 = BitVec.ofNat 64 (max (2 * capacity) 8) ∧
        sf.readReg64 .x19 = vec ∧
        sf.readReg64 .x20 = BitVec.ofNat 64 (max (2 * capacity) 8) ∧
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
  by_cases hs : 2 * capacity ≤ 8
  · have hmax : max (2 * capacity) 8 = 8 := Nat.max_eq_right hs
    have hguard : (8#64).ult (BitVec.ofNat 64 capacity <<< 1) = false := by bv_arith
    unfold heapU8GrowSaved heapU8GrowStable MallocngProcPreserved
    rw [hmax]
    wp_steps
    wp_done
  · have hmax : max (2 * capacity) 8 = 2 * capacity := Nat.max_eq_left (by omega)
    have hguard : (8#64).ult (BitVec.ofNat 64 capacity <<< 1) = true := by bv_arith
    have hdouble : BitVec.ofNat 64 capacity <<< 1 =
        BitVec.ofNat 64 (2 * capacity) := by bv_arith
    unfold heapU8GrowSaved heapU8GrowStable MallocngProcPreserved
    rw [hmax]
    wp_steps
    wp_done

/-- The real grow_one success continuation, after finish_grow returned a
successful raw allocation result. This does not assert that allocation
succeeds: that separate callee proof remains an obligation. -/
theorem heapVecU8_grow_return [RlpHeapPlaced] (entry s0 : State)
    (vec oldData data : BitVec 64) (capacity newCapacity : Nat)
    (hpc : s0.pc = heapPl65.base + 52#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hx19 : s0.readReg64 .x19 = vec)
    (hx20 : s0.readReg64 .x20 = BitVec.ofNat 64 newCapacity)
    (hstable : heapU8GrowStable entry s0) :
    SepWP (heapPC65.rebase heapPl65.base (fun _ => none)) (entry.readReg64 .lr) s0
      ((vec ↦₆₄ BitVec.ofNat 64 capacity) ∗ ((vec + 8#64) ↦₆₄ oldData) ∗
        memRegion s0.sp 8 ∗ ((s0.sp + 8#64) ↦₆₄ 0#64) ∗
        ((s0.sp + 16#64) ↦₆₄ data) ∗
        ((s0.sp + 24#64) ↦₆₄ BitVec.ofNat 64 newCapacity) ∗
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
