module

public import CaseStudies.AlloyRlp.Proofs.NestedByteGrow

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib ProofLib.ProgramReflection ProofLib.GenPlacedFetches
open VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

gen_block_fetches nestedByte 4 alloyRlpTierCHeapMultiLib RlpTierCHeapPlaced 22 rebase rho sub [0 → 84]
gen_block_fetches nestedByte 5 alloyRlpTierCHeapMultiLib RlpTierCHeapPlaced 12 rebase rho sub [0 → 44]
gen_block_fetches nestedByte 40 alloyRlpTierCHeapMultiLib RlpTierCHeapPlaced 1 rebase rho sub [0 → 0]

@[simp, arm64_norm, wp_norm] theorem nestedByteRustRealloc_call [RlpTierCHeapPlaced] :
    nestedBytePl42.base + 40#64 +
      (nestedBytePl42.ρ "__rustc::__rust_realloc" - nestedBytePl42.base - 40#64) = nestedBytePl5.base := by
  have hl : lookupBlockSym "__rustc::__rust_realloc" alloyRlpTierCHeapMultiLib.blocks =
      some (5, 0) := by decide
  have ha : nestedBytePl42.ρ "__rustc::__rust_realloc" = nestedBytePl5.base := by
    simp [nestedBytePl42, MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, hl, nestedBytePl5]
  rw [ha]
  bv_arith

@[simp, arm64_norm, wp_norm] theorem nestedByteRustAlloc_call [RlpTierCHeapPlaced] :
    nestedBytePl42.base + 96#64 +
      (nestedBytePl42.ρ "__rustc::__rust_alloc" - nestedBytePl42.base - 96#64) = nestedBytePl4.base := by
  have hl : lookupBlockSym "__rustc::__rust_alloc" alloyRlpTierCHeapMultiLib.blocks =
      some (4, 0) := by decide
  have ha : nestedBytePl42.ρ "__rustc::__rust_alloc" = nestedBytePl4.base := by
    simp [nestedBytePl42, MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, hl, nestedBytePl4]
  rw [ha]
  bv_arith

def nestedByteFinishSaved (sp : BitVec 64) (entry : State) : SepProp :=
  (sp ↦₆₄ entry.readReg64 .fp) ∗
    ((sp + 8#64) ↦₆₄ entry.readReg64 .lr) ∗
    ((sp + 16#64) ↦₆₄ entry.readReg64 .x20) ∗
    ((sp + 24#64) ↦₆₄ entry.readReg64 .x19)

/-- The actual nonempty-buffer finish_grow path reaches the real Rust
reallocation shim with alignment one and the exact old/new capacities. -/
theorem nestedByte_finish_realloc_enter [RlpTierCHeapPlaced] (s0 : State)
    (out data : BitVec 64) (oldCapacity capacity : Nat)
    (hold : 0 < oldCapacity) (holdb : oldCapacity < 2^64) (hcap : capacity < 2^63)
    (hpc : s0.pc = nestedBytePl42.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hx0 : s0.readReg64 .x0 = out)
    (hx1 : s0.readReg64 .x1 = BitVec.ofNat 64 oldCapacity)
    (hx2 : s0.readReg64 .x2 = data)
    (hx3 : s0.readReg64 .x3 = BitVec.ofNat 64 capacity) :
    SepWP (nestedBytePC42.rebase nestedBytePl42.base (fun _ => none)) nestedBytePl5.base s0
      (memRegion out 24 ∗ memRegion (s0.sp - 32#64) 32)
      (sepPost (fun sf =>
        sf.sp = s0.sp - 32#64 ∧ sf.readReg64 .fp = s0.sp - 32#64 ∧
        sf.readReg64 .lr = nestedBytePl42.base + 44#64 ∧
        sf.readReg64 .x0 = data ∧
        sf.readReg64 .x1 = BitVec.ofNat 64 oldCapacity ∧ sf.readReg64 .x2 = 1#64 ∧
        sf.readReg64 .x3 = BitVec.ofNat 64 capacity ∧
        sf.readReg64 .x19 = BitVec.ofNat 64 capacity ∧ sf.readReg64 .x20 = out ∧
        nestedByteGrowStable s0 sf)
        (memRegion out 24 ∗ nestedByteFinishSaved (s0.sp - 32#64) s0)) := by
  have hsign : (BitVec.ofNat 64 capacity).getLsbD 63 = false := by bv_bits
  have hne : BitVec.ofNat 64 oldCapacity ≠ 0#64 := by bv_arith
  simp only [Reg.x0, Reg.x1, Reg.x2, Reg.x3] at hx0 hx1 hx2 hx3
  wp_conv_pre =>
    rw [memRegion_split_sub s0.sp 32 8 24,
      memRegion_split_sub s0.sp 24 8 16, memRegion_split_sub s0.sp 16 8 8]
  simp only [memRegion_eight, sepExists_sepConj_left, sepExists_sepConj_right]
  repeat' (apply SepWP.exists_elim; intro)
  unfold nestedByteFinishSaved nestedByteGrowStable MallocngProcPreserved
  wp_steps
  wp_done

/-- For the first allocation, finish_grow reaches the real compiler marker
call. No allocation has happened and no heap invariant has been consumed. -/
theorem nestedByte_finish_alloc_enter [RlpTierCHeapPlaced] (s0 : State)
    (out : BitVec 64) (capacity : Nat) (hpos : 0 < capacity) (hcap : capacity < 2^63)
    (hpc : s0.pc = nestedBytePl42.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hx0 : s0.readReg64 .x0 = out) (hx1 : s0.readReg64 .x1 = 0#64)
    (hx3 : s0.readReg64 .x3 = BitVec.ofNat 64 capacity) :
    SepWP (nestedBytePC42.rebase nestedBytePl42.base (fun _ => none)) (nestedBytePl42.base + 84#64) s0
      (memRegion out 24 ∗ memRegion (s0.sp - 32#64) 32)
      (sepPost (fun sf =>
        sf.sp = s0.sp - 32#64 ∧ sf.readReg64 .fp = s0.sp - 32#64 ∧
        sf.readReg64 .x19 = BitVec.ofNat 64 capacity ∧ sf.readReg64 .x20 = out ∧
        nestedByteGrowStable s0 sf)
        (memRegion out 24 ∗ nestedByteFinishSaved (s0.sp - 32#64) s0)) := by
  have hsign : (BitVec.ofNat 64 capacity).getLsbD 63 = false := by bv_bits
  have hne : BitVec.ofNat 64 capacity ≠ 0#64 := by bv_arith
  simp only [Reg.x0, Reg.x1, Reg.x3] at hx0 hx1 hx3
  wp_conv_pre =>
    rw [memRegion_split_sub s0.sp 32 8 24,
      memRegion_split_sub s0.sp 24 8 16, memRegion_split_sub s0.sp 16 8 8]
  simp only [memRegion_eight, sepExists_sepConj_left, sepExists_sepConj_right]
  repeat' (apply SepWP.exists_elim; intro)
  unfold nestedByteFinishSaved nestedByteGrowStable MallocngProcPreserved
  wp_steps
  wp_done

/-- The pinned, compiler-generated marker is executed, not assumed or hooked. -/
theorem nestedByte_alloc_marker [RlpTierCHeapPlaced] (s0 : State)
    (hpc : s0.pc = nestedBytePl40.base) (hrun : s0.status = .Running) :
    SepWP (nestedBytePC40.rebase nestedBytePl40.base (fun _ => none)) (s0.readReg64 .lr) s0 emp
      (sepPost (fun sf => sf = s0.setPC (s0.readReg64 .lr)) emp) := by
  wp_steps
  wp_done

/-- After the actual marker returns, the allocation request uses size=capacity
and alignment=one at the real Rust allocation-shim entry. -/
theorem nestedByte_finish_alloc_request [RlpTierCHeapPlaced] (s0 : State) (capacity : Nat)
    (hpc : s0.pc = nestedBytePl42.base + 88#64) (hrun : s0.status = .Running)
    (hx19 : s0.readReg64 .x19 = BitVec.ofNat 64 capacity) :
    SepWP (nestedBytePC42.rebase nestedBytePl42.base (fun _ => none)) nestedBytePl4.base s0 emp
      (sepPost (fun sf =>
        sf.readReg64 .x0 = BitVec.ofNat 64 capacity ∧ sf.readReg64 .x1 = 1#64 ∧
        sf.readReg64 .lr = nestedBytePl42.base + 100#64 ∧
        sf.sp = s0.sp ∧ sf.readReg64 .fp = s0.readReg64 .fp ∧
        sf.readReg64 .x19 = s0.readReg64 .x19 ∧
        sf.readReg64 .x20 = s0.readReg64 .x20 ∧ nestedByteGrowStable s0 sf) emp) := by
  simp only [Reg.x19] at hx19
  unfold nestedByteGrowStable MallocngProcPreserved
  wp_steps
  wp_done

/-- The common successful finish_grow epilogue initializes all three result
words and restores its own frame/ABI, for either malloc or realloc. -/
theorem nestedByte_finish_return [RlpTierCHeapPlaced] (entry s0 : State)
    (out data : BitVec 64) (capacity : Nat)
    (hpc : s0.pc = nestedBytePl42.base + 140#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx0 : s0.readReg64 .x0 = data)
    (hx19 : s0.readReg64 .x19 = BitVec.ofNat 64 capacity)
    (hx20 : s0.readReg64 .x20 = out) (hstable : nestedByteGrowStable entry s0) :
    SepWP (nestedBytePC42.rebase nestedBytePl42.base (fun _ => none)) (entry.readReg64 .lr) s0
      (memRegion out 24 ∗ nestedByteFinishSaved s0.sp entry)
      (sepPost (fun sf =>
        sf.sp = s0.sp + 32#64 ∧ CalleeSavedPreserved entry sf ∧
          sf.readReg64 .lr = entry.readReg64 .lr ∧ MallocngProcPreserved entry sf)
        ((out ↦₆₄ 0#64) ∗ ((out + 8#64) ↦₆₄ data) ∗
          ((out + 16#64) ↦₆₄ BitVec.ofNat 64 capacity) ∗ memRegion s0.sp 32)) := by
  simp only [Reg.x0, Reg.x19, Reg.x20] at hx0 hx19 hx20
  rcases hstable with ⟨h21, h22, h23, h24, h25, h26, h27, h28, hv, hproc⟩
  unfold MallocngProcPreserved at hproc
  rcases hproc with ⟨hfs, htrace, htp, hstart, horacle, hsym, hsignal⟩
  wp_conv_pre =>
    rw [memRegion_split out 8 16 (by decide),
      memRegion_split (out + 8#64) 8 8 (by decide)]
  simp only [memRegion_eight, sepExists_sepConj_left, sepExists_sepConj_right]
  repeat' (apply SepWP.exists_elim; intro)
  unfold nestedByteFinishSaved
  wp_steps
  unfold CalleeSavedPreserved MallocngProcPreserved
  wp_done

end CaseStudies.AlloyRlp.Proofs
