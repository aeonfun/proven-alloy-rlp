module

public import CaseStudies.AlloyRlp.Proofs.NestedVecEncodeSecond

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng
open ProofLib.ProgramReflection ProofLib.GenPlacedFetches

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- A nonempty child enters the actual signed-byte loop. Only the child's
pointer and length are read; its capacity and allocation ownership can frame. -/
theorem pure_nestedVec_encode_second_child_enter [RlpTierCHeapPlaced] (s0 : State)
    (record data : BitVec 64) (length : Nat)
    (hpos : 0 < length) (hb : length < 2^64)
    (hpc : s0.pc = nestedPl15.base + 336#64) (hrun : s0.status = .Running)
    (hx11 : s0.readReg64 .x11 = record) :
    SepWP (nestedPurePC15.rebase nestedPl15.base (fun _ => none)) (nestedPl15.base + 352#64) s0
      (((record + 8#64) ↦₆₄ data) ∗ ((record + 16#64) ↦₆₄ BitVec.ofNat 64 length))
      (sepPost (fun sf =>
        sf.readReg64 .x12 = BitVec.ofNat 64 length ∧ sf.readReg64 .x13 = data ∧
        sf.readReg64 .x14 = 0#64 ∧ nestedEncodeLengthInnerStable s0 sf)
        (((record + 8#64) ↦₆₄ data) ∗ ((record + 16#64) ↦₆₄ BitVec.ofNat 64 length))) := by
  have hnz : BitVec.ofNat 64 length ≠ 0#64 := by bv_arith
  simp only [Reg.x11] at hx11
  unfold nestedEncodeLengthInnerStable heapU64FinishStable MallocngProcPreserved
  wp_steps
  wp_done

/-- The actual child-header computation and descriptor advance. Overflow of
RLP lengths remains a caller obligation derived from the reviewed bounds. -/
theorem pure_nestedVec_encode_second_child_finish [RlpTierCHeapPlaced] (s0 : State)
    (record endPtr : BitVec 64) (payload acc : Nat) (last : Bool)
    (hb : payload < 2^64) (hlast : (record + 24#64 == endPtr) = last)
    (hpc : s0.pc = nestedPl15.base + 376#64) (hrun : s0.status = .Running)
    (hx24 : s0.readReg64 .x24 = endPtr) (hx10 : s0.readReg64 .x10 = 9#64)
    (hx11 : s0.readReg64 .x11 = record)
    (hx14 : s0.readReg64 .x14 = BitVec.ofNat 64 payload)
    (hx8 : s0.readReg64 .x8 = BitVec.ofNat 64 acc) :
    SepWP (nestedPurePC15.rebase nestedPl15.base (fun _ => none))
      (nestedPl15.base + (if last then 412#64 else 336#64)) s0 emp
      (sepPost (fun sf =>
        sf.readReg64 .x11 = record + 24#64 ∧
        sf.readReg64 .x8 = BitVec.ofNat 64
          (acc + (headerLength ⟨true, payload⟩ + payload)) ∧ nestedEncodeLengthOuterStable s0 sf) emp) := by
  have hn : (BitVec.ofNat 64 payload).toNat = payload := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb]
  have hadd : (BitVec.ofNat 64 (headerLength ⟨true, payload⟩) + BitVec.ofNat 64 payload) +
      BitVec.ofNat 64 acc = BitVec.ofNat 64 (acc + (headerLength ⟨true, payload⟩ + payload)) := by bv_arith
  simp only [Reg.x24, Reg.x10, Reg.x11, Reg.x14, Reg.x8] at hx24 hx10 hx11 hx14 hx8
  unfold nestedEncodeLengthOuterStable heapU64FinishStable MallocngProcPreserved
  cases last <;> simp only [Bool.false_eq_true, ↓reduceIte] at *
  all_goals wp_steps; wp_done

/-- Empty children contribute exactly their list-header byte and do not read
any payload pointer or payload bytes. -/
theorem pure_nestedVec_encode_second_child_empty [RlpTierCHeapPlaced] (s0 : State)
    (record endPtr : BitVec 64) (acc : Nat) (last : Bool)
    (hlast : (record + 24#64 == endPtr) = last)
    (hpc : s0.pc = nestedPl15.base + 336#64) (hrun : s0.status = .Running)
    (hx24 : s0.readReg64 .x24 = endPtr) (hx11 : s0.readReg64 .x11 = record)
    (hx8 : s0.readReg64 .x8 = BitVec.ofNat 64 acc) :
    SepWP (nestedPurePC15.rebase nestedPl15.base (fun _ => none))
      (nestedPl15.base + (if last then 412#64 else 336#64)) s0
      ((record + 16#64) ↦₆₄ 0#64)
      (sepPost (fun sf =>
        sf.readReg64 .x11 = record + 24#64 ∧
        sf.readReg64 .x8 = BitVec.ofNat 64 (acc + 1) ∧ nestedEncodeLengthOuterStable s0 sf)
        ((record + 16#64) ↦₆₄ 0#64)) := by
  have hadd : 1#64 + BitVec.ofNat 64 acc = BitVec.ofNat 64 (acc + 1) := by bv_arith
  simp only [Reg.x24, Reg.x11, Reg.x8] at hx24 hx11 hx8
  unfold nestedEncodeLengthOuterStable heapU64FinishStable MallocngProcPreserved
  cases last <;> simp only [Bool.false_eq_true, ↓reduceIte] at *
  all_goals wp_steps; wp_done

end CaseStudies.AlloyRlp.Proofs
