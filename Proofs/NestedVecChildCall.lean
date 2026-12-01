module

public import CaseStudies.AlloyRlp.Proofs.NestedChildReturn
public import CaseStudies.AlloyRlp.Proofs.NestedVecPush

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

@[simp, arm64_norm, wp_norm] theorem nestedVec_child_call_address [RlpTierCHeapPlaced] :
    nestedPl13.base + 404#64 +
      (nestedPl13.ρ "<alloc::vec::Vec<u8> as alloy_rlp::decode::Decodable>::decode" -
        nestedPl13.base - 404#64) = nestedChildPl10.base := by
  have hl : lookupBlockSym "<alloc::vec::Vec<u8> as alloy_rlp::decode::Decodable>::decode"
      alloyRlpTierCHeapMultiLib.blocks = some (10, 0) := by decide
  have ha : nestedPl13.ρ "<alloc::vec::Vec<u8> as alloy_rlp::decode::Decodable>::decode" =
      nestedChildPl10.base := by
    simp [nestedPl13, nestedChildPl10, MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, hl]
  rw [ha]
  bv_arith

/-- Actual child call: sret is the 32 bytes at sp+48 and the bounded input
slice is the mutable pair at sp+32. No public-wrapper ABI is substituted. -/
theorem nestedVec_child_call [RlpTierCHeapPlaced] (s0 : State)
    (hpc : s0.pc = nestedPl13.base + 396#64) (hrun : s0.status = .Running)
    (hfp : s0.readReg64 .fp = s0.sp + 80#64) :
    SepWP (nestedPC13.rebase nestedPl13.base (fun _ => none)) nestedChildPl10.base s0 emp
      (sepPost (fun sf => sf = (((s0.writeReg64 .x0 (s0.sp + 48#64)).writeReg64 .x1
        (s0.sp + 32#64)).writeReg64 .lr (nestedPl13.base + 408#64)).setPC nestedChildPl10.base) emp) := by
  have hp : s0.sp + 80#64 - 32#64 = s0.sp + 48#64 := by bv_arith
  simp only [Reg.fp] at hfp
  wp_steps
  wp_done

/-- The actual caller reads the Rust success discriminant and all raw parts,
then selects insertion or real descriptor growth from the existing count. -/
theorem nestedVec_child_ok_resume [RlpTierCHeapPlaced] (s0 : State)
    (childData : BitVec 64) (childCapacity childLength count capacity : Nat)
    (hb : count < 2^64) (hc : capacity < 2^64)
    (hpc : s0.pc = nestedPl13.base + 408#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hfp : s0.readReg64 .fp = s0.sp + 80#64) :
    SepWP (nestedPC13.rebase nestedPl13.base (fun _ => none))
      (nestedPl13.base + (if count = capacity then 440#64 else 364#64)) s0
      (nestedChildOk (s0.sp + 48#64) childData childCapacity childLength ∗
        ((s0.sp + 8#64) ↦₆₄ BitVec.ofNat 64 capacity) ∗
        ((s0.sp + 24#64) ↦₆₄ BitVec.ofNat 64 count))
      (sepPost (fun sf => sf.readReg64 .x23 = BitVec.ofNat 64 childCapacity ∧
        sf.readReg64 .x24 = BitVec.ofNat 64 count ∧
        sf.readReg64 .x25 = BitVec.ofNat 64 childLength ∧ sf.readReg64 .x26 = childData ∧
        sf.sp = s0.sp ∧ sf.readReg64 .fp = s0.readReg64 .fp ∧
        sf.readReg64 .lr = s0.readReg64 .lr ∧
        sf.readReg64 .x19 = s0.readReg64 .x19 ∧ sf.readReg64 .x20 = s0.readReg64 .x20 ∧
        sf.readReg64 .x21 = s0.readReg64 .x21 ∧ sf.readReg64 .x22 = s0.readReg64 .x22 ∧
        sf.readReg64 .x27 = s0.readReg64 .x27 ∧ sf.readReg64 .x28 = s0.readReg64 .x28 ∧
        calleeSavedVRegs sf = calleeSavedVRegs s0 ∧ MallocngProcPreserved s0 sf)
        (nestedChildOk (s0.sp + 48#64) childData childCapacity childLength ∗
          ((s0.sp + 8#64) ↦₆₄ BitVec.ofNat 64 capacity) ∗
          ((s0.sp + 24#64) ↦₆₄ BitVec.ofNat 64 count))) := by
  simp only [Reg.fp] at hfp
  unfold nestedChildOk MallocngProcPreserved
  by_cases he : count = capacity
  · subst count
    simp only [↓reduceIte]
    wp_steps
    wp_done
  · have hn : BitVec.ofNat 64 count ≠ BitVec.ofNat 64 capacity := by bv_arith
    simp only [he, ↓reduceIte]
    wp_steps
    wp_done

end CaseStudies.AlloyRlp.Proofs
