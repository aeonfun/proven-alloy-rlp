module

public import CaseStudies.AlloyRlp.Proofs.NestedVecLength

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

def nestedLengthHighStable (s0 sf : State) : Prop :=
  sf.readReg64 .x23 = s0.readReg64 .x23 ∧ sf.readReg64 .x24 = s0.readReg64 .x24 ∧
    sf.readReg64 .x25 = s0.readReg64 .x25 ∧ sf.readReg64 .x26 = s0.readReg64 .x26 ∧
    sf.readReg64 .x27 = s0.readReg64 .x27 ∧ sf.readReg64 .x28 = s0.readReg64 .x28 ∧
    calleeSavedVRegs sf = calleeSavedVRegs s0 ∧ MallocngProcPreserved s0 sf

def nestedLengthSaved (sp : BitVec 64) (entry : State) : SepProp :=
  memRegion sp 32 ∗
    ((sp + 32#64) ↦₆₄ entry.readReg64 .fp) ∗ ((sp + 40#64) ↦₆₄ entry.readReg64 .lr) ∗
    ((sp + 48#64) ↦₆₄ entry.readReg64 .x22) ∗ ((sp + 56#64) ↦₆₄ entry.readReg64 .x21) ∗
    ((sp + 64#64) ↦₆₄ entry.readReg64 .x20) ∗ ((sp + 72#64) ↦₆₄ entry.readReg64 .x19)

def nestedLengthOuterStable (s0 sf : State) : Prop :=
  sf.sp = s0.sp ∧ sf.readReg64 .fp = s0.readReg64 .fp ∧
    sf.readReg64 .lr = s0.readReg64 .lr ∧
    sf.readReg64 .x0 = s0.readReg64 .x0 ∧ sf.readReg64 .x1 = s0.readReg64 .x1 ∧
    sf.readReg64 .x2 = s0.readReg64 .x2 ∧ sf.readReg64 .x8 = s0.readReg64 .x8 ∧
    sf.readReg64 .x9 = s0.readReg64 .x9 ∧ sf.readReg64 .x10 = s0.readReg64 .x10 ∧
    sf.readReg64 .x19 = s0.readReg64 .x19 ∧ sf.readReg64 .x21 = s0.readReg64 .x21 ∧
    heapU64FinishStable s0 sf

@[simp, arm64_norm, wp_norm] theorem nestedLength_input_call [RlpTierCHeapPlaced] :
    nestedPl18.base + 32#64 +
      (nestedPl18.ρ "alloy_rlp_verified::tier_c_heap::nested_input" - nestedPl18.base - 32#64) =
        nestedMpl.base 9 := by
  have hl : lookupBlockSym "alloy_rlp_verified::tier_c_heap::nested_input"
      alloyRlpTierCHeapMultiLib.blocks = some (9, 0) := by decide
  have ha : nestedPl18.ρ "alloy_rlp_verified::tier_c_heap::nested_input" = nestedMpl.base 9 := by
    simp [nestedPl18, MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, hl]
  rw [ha]
  bv_arith

/-- Actual nested-length entry, saving its full 80-byte frame and passing the
borrowed descriptor slice to the real owned-copy helper. -/
theorem nestedVec_length_enter [RlpTierCHeapPlaced] (s0 : State)
    (input : BitVec 64) (length : Nat)
    (hpc : s0.pc = nestedPl18.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hx0 : s0.readReg64 .x0 = input) (hx1 : s0.readReg64 .x1 = BitVec.ofNat 64 length) :
    SepWP (nestedPC18.rebase nestedPl18.base (fun _ => none)) (nestedMpl.base 9) s0
      (memRegion (s0.sp - 80#64) 80)
      (sepPost (fun sf =>
        sf.sp = s0.sp - 80#64 ∧ sf.readReg64 .fp = s0.sp - 48#64 ∧
        sf.readReg64 .lr = nestedPl18.base + 36#64 ∧
        sf.readReg64 .x0 = s0.sp - 72#64 ∧ sf.readReg64 .x1 = input ∧
        sf.readReg64 .x2 = BitVec.ofNat 64 length ∧
        heapU64FinishStable s0 sf)
        (nestedLengthSaved (s0.sp - 80#64) s0)) := by
  simp only [Reg.x0, Reg.x1] at hx0 hx1
  wp_conv_pre =>
    rw [memRegion_split_sub s0.sp 80 32 48, memRegion_split_sub s0.sp 48 8 40,
      memRegion_split_sub s0.sp 40 8 32, memRegion_split_sub s0.sp 32 8 24,
      memRegion_split_sub s0.sp 24 8 16, memRegion_split_sub s0.sp 16 8 8]
  simp only [memRegion_eight, sepExists_sepConj_left, sepExists_sepConj_right]
  repeat' (apply SepWP.exists_elim; intro)
  unfold nestedLengthSaved heapU64FinishStable MallocngProcPreserved
  wp_steps
  wp_done

/-- A nonempty child enters the actual signed-byte loop. Only the child's
pointer and length are read; its capacity and allocation ownership can frame. -/
theorem nestedVec_length_child_enter [RlpTierCHeapPlaced] (s0 : State)
    (record data : BitVec 64) (length : Nat)
    (hpos : 0 < length) (hb : length < 2^64)
    (hpc : s0.pc = nestedPl18.base + 92#64) (hrun : s0.status = .Running)
    (hx11 : s0.readReg64 .x11 = record) :
    SepWP (nestedPC18.rebase nestedPl18.base (fun _ => none)) (nestedPl18.base + 108#64) s0
      (((record + 8#64) ↦₆₄ data) ∗ ((record + 16#64) ↦₆₄ BitVec.ofNat 64 length))
      (sepPost (fun sf =>
        sf.readReg64 .x12 = BitVec.ofNat 64 length ∧ sf.readReg64 .x13 = data ∧
        sf.readReg64 .x14 = 0#64 ∧ nestedLengthInnerStable s0 sf)
        (((record + 8#64) ↦₆₄ data) ∗ ((record + 16#64) ↦₆₄ BitVec.ofNat 64 length))) := by
  have hnz : BitVec.ofNat 64 length ≠ 0#64 := by bv_arith
  simp only [Reg.x11] at hx11
  unfold nestedLengthInnerStable heapU64FinishStable MallocngProcPreserved
  wp_steps
  wp_done

/-- The actual child-header computation and descriptor advance. Overflow of
RLP lengths remains a caller obligation derived from the reviewed bounds. -/
theorem nestedVec_length_child_finish [RlpTierCHeapPlaced] (s0 : State)
    (record endPtr : BitVec 64) (payload acc : Nat) (last : Bool)
    (hb : payload < 2^64) (hlast : (record + 24#64 == endPtr) = last)
    (hpc : s0.pc = nestedPl18.base + 132#64) (hrun : s0.status = .Running)
    (hx8 : s0.readReg64 .x8 = endPtr) (hx10 : s0.readReg64 .x10 = 9#64)
    (hx11 : s0.readReg64 .x11 = record)
    (hx14 : s0.readReg64 .x14 = BitVec.ofNat 64 payload)
    (hx20 : s0.readReg64 .x20 = BitVec.ofNat 64 acc) :
    SepWP (nestedPC18.rebase nestedPl18.base (fun _ => none))
      (nestedPl18.base + (if last then 168#64 else 92#64)) s0 emp
      (sepPost (fun sf =>
        sf.readReg64 .x11 = record + 24#64 ∧
        sf.readReg64 .x20 = BitVec.ofNat 64
          (acc + (headerLength ⟨true, payload⟩ + payload)) ∧ nestedLengthOuterStable s0 sf) emp) := by
  have hn : (BitVec.ofNat 64 payload).toNat = payload := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb]
  have hadd : (BitVec.ofNat 64 (headerLength ⟨true, payload⟩) + BitVec.ofNat 64 payload) +
      BitVec.ofNat 64 acc = BitVec.ofNat 64 (acc + (headerLength ⟨true, payload⟩ + payload)) := by bv_arith
  simp only [Reg.x8, Reg.x10, Reg.x11, Reg.x14, Reg.x20] at hx8 hx10 hx11 hx14 hx20
  unfold nestedLengthOuterStable heapU64FinishStable MallocngProcPreserved
  cases last <;> simp only [Bool.false_eq_true, ↓reduceIte] at *
  all_goals wp_steps; wp_done

/-- Empty children contribute exactly their list-header byte and do not read
any payload pointer or payload bytes. -/
theorem nestedVec_length_child_empty [RlpTierCHeapPlaced] (s0 : State)
    (record endPtr : BitVec 64) (acc : Nat) (last : Bool)
    (hlast : (record + 24#64 == endPtr) = last)
    (hpc : s0.pc = nestedPl18.base + 92#64) (hrun : s0.status = .Running)
    (hx8 : s0.readReg64 .x8 = endPtr) (hx11 : s0.readReg64 .x11 = record)
    (hx20 : s0.readReg64 .x20 = BitVec.ofNat 64 acc) :
    SepWP (nestedPC18.rebase nestedPl18.base (fun _ => none))
      (nestedPl18.base + (if last then 168#64 else 92#64)) s0
      ((record + 16#64) ↦₆₄ 0#64)
      (sepPost (fun sf =>
        sf.readReg64 .x11 = record + 24#64 ∧
        sf.readReg64 .x20 = BitVec.ofNat 64 (acc + 1) ∧ nestedLengthOuterStable s0 sf)
        ((record + 16#64) ↦₆₄ 0#64)) := by
  have hadd : 1#64 + BitVec.ofNat 64 acc = BitVec.ofNat 64 (acc + 1) := by bv_arith
  simp only [Reg.x8, Reg.x11, Reg.x20] at hx8 hx11 hx20
  unfold nestedLengthOuterStable heapU64FinishStable MallocngProcPreserved
  cases last <;> simp only [Bool.false_eq_true, ↓reduceIte] at *
  all_goals wp_steps; wp_done

/-- After real cleanup, the actual 80-byte epilogue computes the outer list
length, restores the complete ABI frame, and returns. -/
theorem nestedVec_length_return [RlpTierCHeapPlaced] (entry s0 : State)
    (payload : Nat) (hb : payload < 2^64)
    (hpc : s0.pc = nestedPl18.base + 224#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hx20 : s0.readReg64 .x20 = BitVec.ofNat 64 payload)
    (hstable : nestedLengthHighStable entry s0) :
    SepWP (nestedPC18.rebase nestedPl18.base (fun _ => none)) (entry.readReg64 .lr) s0
      (nestedLengthSaved s0.sp entry)
      (sepPost (fun sf =>
        sf.readReg64 .x0 = BitVec.ofNat 64 (headerLength ⟨true, payload⟩ + payload) ∧
        sf.sp = s0.sp + 80#64 ∧ CalleeSavedPreserved entry sf ∧ MallocngProcPreserved s0 sf)
        (memRegion s0.sp 80)) := by
  have hn : (BitVec.ofNat 64 payload).toNat = payload := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb]
  have hadd : BitVec.ofNat 64 (headerLength ⟨true, payload⟩) + BitVec.ofNat 64 payload =
      BitVec.ofNat 64 (headerLength ⟨true, payload⟩ + payload) := by bv_arith
  simp only [Reg.x20] at hx20
  unfold nestedLengthSaved
  wp_steps
  rw [memRegion_split s0.sp 32 48 (by decide),
    memRegion_split (s0.sp + 32#64) 8 40 (by decide),
    memRegion_split (s0.sp + 32#64 + 8#64) 8 32 (by decide),
    memRegion_split (s0.sp + 32#64 + 8#64 + 8#64) 8 24 (by decide),
    memRegion_split (s0.sp + 32#64 + 8#64 + 8#64 + 8#64) 8 16 (by decide),
    memRegion_split (s0.sp + 32#64 + 8#64 + 8#64 + 8#64 + 8#64) 8 8 (by decide)]
  rcases hstable with ⟨h23, h24, h25, h26, h27, h28, hv, _⟩
  simp only [Reg.x23, Reg.x24, Reg.x25, Reg.x26, Reg.x27, Reg.x28] at h23 h24 h25 h26 h27 h28
  unfold CalleeSavedPreserved MallocngProcPreserved
  wp_done

end CaseStudies.AlloyRlp.Proofs
