module

public import CaseStudies.AlloyRlp.Proofs.NestedVecEncodeChildHeader

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Actual per-child loads and complete third length pass over arbitrary
nonempty child bytes. No payload-size restriction or allocator call is used. -/
theorem pure_nestedVec_encode_child_size [RlpTierCHeapPlaced] (s0 : State)
    (values : List UInt8) (record p : BitVec 64)
    (hne : values ≠ []) (hb : values.length < 2^64)
    (hpc : s0.pc = nestedPl15.base + 624#64) (hrun : s0.status = .Running)
    (hx19 : s0.readReg64 .x19 = record) (hx26 : s0.readReg64 .x26 = 1#64) :
    SepWP (nestedPurePC15.rebase nestedPl15.base (fun _ => none)) (nestedPl15.base + 672#64) s0
      (nestedLengthChild record p values)
      (sepPost (fun sf => sf.readReg64 .x20 = p ∧ sf.readReg64 .x28 = BitVec.ofNat 64 values.length ∧
        sf.readReg64 .x22 = BitVec.ofNat 64 (byteListPayloadLength values) ∧
        sf.readReg64 .x21 = s0.readReg64 .x21 ∧ nestedEncodeChildStable s0 sf)
        (nestedLengthChild record p values)) := by
  have hpref := pure_nestedVec_encode_child_enter s0 record p values.length
    (List.length_pos_iff.mpr hne) hb hpc hrun hx19
  apply SepWP.seq (SepWP.weaken_pre (by unfold nestedLengthChild; sep_entail)
    (SepWP.frame_sepPost hpref (F := pointsToBytes p (values.map UInt8.toBitVec))))
  intro sm Q hpcm hrunm hm
  rcases hm with ⟨⟨h20m, h28m, h8m, h9m, h22m, h21m, hstablem⟩, hQ⟩
  have h26m : sm.readReg64 .x26 = 1#64 := by unfold nestedEncodeChildStable at hstablem; simp_all
  have hloop := pure_nestedVec_encode_child_length_bytes sm values p 0 hne hb hpcm hrunm
    h26m h8m h9m h22m
  refine SepWP.done_sepPost hloop
    (F := ((record + 8#64) ↦₆₄ p) ∗
      ((record + 16#64) ↦₆₄ BitVec.ofNat 64 values.length))
    (Entails.trans hQ (by sep_entail)) ?_ (by unfold nestedLengthChild; sep_entail)
  intro sf _ _ hf
  rcases hf with ⟨_, _, h22f, hstablef⟩
  unfold nestedEncodeChildLengthStable nestedEncodeChildStable MallocngProcPreserved at *
  simp_all

end CaseStudies.AlloyRlp.Proofs
