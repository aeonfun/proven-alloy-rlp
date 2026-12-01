module

public import CaseStudies.AlloyRlp.Proofs.TierCVecU64EncodeHeaderComplete

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Actual successful output-allocation return through RawVec initialization
and the complete second length pass. No restriction on word values is used. -/
theorem pure_tierCVecU64_encode_second [RlpTierCHeapPlaced] (s0 : State)
    (values : List (BitVec 64)) (data copy : BitVec 64) (capacity : Nat)
    (hne : values ≠ []) (hb : 8 * values.length < 2^64) (hdata : data ≠ 0#64)
    (hpc : s0.pc = nestedPl14.base + 240#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx0 : s0.readReg64 .x0 = data)
    (hx20 : s0.readReg64 .x20 = copy) (hx21 : s0.readReg64 .x21 = BitVec.ofNat 64 values.length)
    (hx22 : s0.readReg64 .x22 = BitVec.ofNat 64 capacity)
    (hx23 : s0.readReg64 .x23 = copy + BitVec.ofNat 64 (8 * values.length))
    (hx24 : s0.readReg64 .x24 = BitVec.ofNat 64 values.length) :
    SepWP (nestedPurePC14.rebase nestedPl14.base (fun _ => none)) (nestedPl14.base + 304#64) s0
      (memRegion (s0.sp + 8#64) 32 ∗ pointsToBytes copy ((u64Slice values).map UInt8.toBitVec))
      (sepPost (fun sf => sf.readReg64 .x0 = data ∧ sf.readReg64 .x8 = 0#64 ∧
        sf.readReg64 .x9 = BitVec.ofNat 64 (u64PayloadLength values) ∧
        sf.readReg64 .x20 = copy ∧
        sf.readReg64 .x23 = copy + BitVec.ofNat 64 (8 * values.length) ∧
        wordEncodeHeaderStable s0 sf)
        (((s0.sp + 8#64) ↦₆₄ BitVec.ofNat 64 values.length) ∗
          ((s0.sp + 16#64) ↦₆₄ BitVec.ofNat 64 capacity) ∗ ((s0.sp + 24#64) ↦₆₄ data) ∗
          ((s0.sp + 32#64) ↦₆₄ 0#64) ∗ pointsToBytes copy ((u64Slice values).map UInt8.toBitVec))) := by
  have hpref := pure_tierCVecU64_encode_second_enter s0 data copy values.length capacity
    (List.length_pos_iff.mpr hne) (by omega) hdata hpc hrun hsp hx0 hx20 hx21 hx22 hx24
  refine SepWP.bind_sepPost hpref
    (F := pointsToBytes copy ((u64Slice values).map UInt8.toBitVec)) (Entails.refl _) ?_
  intro sm hpcm hrunm hm
  rcases hm with ⟨h8m, h9m, h10m, h11m, hspm, hfpm, h0m, h19m, h20m, h21m,
    h22m, h23m, h24m, hhighm⟩
  have hloop := pure_tierCVecU64_encode_second_loop sm values copy 0 hne hb hpcm hrunm
    h9m h10m h11m (h23m.trans hx23)
  simp only [Nat.zero_add] at hloop
  refine SepWP.done_sepPost hloop
    (F := ((s0.sp + 8#64) ↦₆₄ BitVec.ofNat 64 values.length) ∗
      ((s0.sp + 16#64) ↦₆₄ BitVec.ofNat 64 capacity) ∗ ((s0.sp + 24#64) ↦₆₄ data) ∗
      ((s0.sp + 32#64) ↦₆₄ 0#64)) (by sep_entail) ?_ (by sep_entail)
  intro sf _ _ hf
  rcases hf with ⟨h9f, _, _, hstablef⟩
  unfold wordEncodeSecondStable wordEncodeHeaderStable wordEncodeHighStable MallocngProcPreserved at *
  simp_all

end CaseStudies.AlloyRlp.Proofs
