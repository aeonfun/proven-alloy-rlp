module

public import CaseStudies.AlloyRlp.Proofs.NestedVecEncodeLengthCalls

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng
open ProofLib.ProgramReflection ProofLib.GenPlacedFetches

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

theorem nestedEncodeLengthOuterStable_of_inner {s0 sf : State}
    (h : nestedEncodeLengthInnerStable s0 sf) : nestedEncodeLengthOuterStable s0 sf := by
  unfold nestedEncodeLengthInnerStable nestedEncodeLengthOuterStable at *
  simp_all

theorem nestedEncodeLengthOuterStable_trans {s0 sm sf : State}
    (hm : nestedEncodeLengthOuterStable s0 sm) (hf : nestedEncodeLengthOuterStable sm sf) :
    nestedEncodeLengthOuterStable s0 sf := by
  unfold nestedEncodeLengthOuterStable heapU64FinishStable MallocngProcPreserved at *
  simp_all

/-- One complete first encoder length iteration, including an empty or arbitrary
nonempty child. The actual pointer/length descriptor and all child bytes are
returned intact. Block tokens and capacity words can remain in the frame. -/
theorem nestedVec_encode_length_child [RlpTierCHeapPlaced] (s0 : State)
    (values : List UInt8) (record data endPtr : BitVec 64) (acc : Nat) (last : Bool)
    (hb : values.length < 2^64) (hpay : byteListPayloadLength values < 2^64)
    (hlast : (record + 24#64 == endPtr) = last)
    (hpc : s0.pc = nestedPl15.base + 108#64) (hrun : s0.status = .Running)
    (hx24 : s0.readReg64 .x24 = endPtr) (hx9 : s0.readReg64 .x9 = 1#64)
    (hx10 : s0.readReg64 .x10 = 9#64) (hx11 : s0.readReg64 .x11 = record)
    (hx8 : s0.readReg64 .x8 = BitVec.ofNat 64 acc) :
    SepWP (nestedPC15.rebase nestedPl15.base (fun _ => none))
      (nestedPl15.base + (if last then 184#64 else 108#64)) s0
      (nestedLengthChild record data values)
      (sepPost (fun sf =>
        sf.readReg64 .x11 = record + 24#64 ∧
        sf.readReg64 .x8 = BitVec.ofNat 64 (acc + (encodeVecU8 values).length) ∧
        nestedEncodeLengthOuterStable s0 sf) (nestedLengthChild record data values)) := by
  by_cases hne : values = []
  · subst values
    have ht := nestedVec_encode_length_child_empty s0 record endPtr acc last hlast hpc hrun hx24 hx11 hx8
    refine SepWP.mono (SepWP.weaken_pre ?_ (SepWP.frame_sepPost ht
      (F := (record + 8#64) ↦₆₄ data))) ?_
    · simp only [nestedLengthChild, List.length_nil, List.map_nil, pointsToBytes_nil, sepConj_emp]
      sep_entail
    · intro sf Q hpcf hrunf hf
      rcases hf with ⟨⟨h11, h8, hstable⟩, hQ⟩
      refine ⟨⟨h11, ?_, hstable⟩, Entails.trans hQ ?_⟩
      · simpa only [encodeVecU8_length, byteListPayloadLength_nil,
          headerLength_short true 0 (by decide), Nat.add_zero] using h8
      · simp only [nestedLengthChild, List.length_nil, List.map_nil, pointsToBytes_nil, sepConj_emp]
        sep_entail
  · have hpos := List.length_pos_iff.mpr hne
    have henter := nestedVec_encode_length_child_enter s0 record data values.length hpos hb hpc hrun hx11
    apply SepWP.seq (SepWP.weaken_pre (by unfold nestedLengthChild; sep_entail)
      (SepWP.frame_sepPost henter (F := pointsToBytes data (values.map UInt8.toBitVec))))
    intro sm Q hpcm hrunm hm
    rcases hm with ⟨⟨h12m, h13m, h14m, hstablem⟩, hQ⟩
    have h9m : sm.readReg64 .x9 = 1#64 := by
      have hs := hstablem
      unfold nestedEncodeLengthInnerStable at hs
      simp_all
    have hloop := nestedVec_encode_length_bytes sm values data 0 hne hb hpcm hrunm h9m h12m h13m h14m
    refine SepWP.seq (SepWP.weaken_pre (Entails.trans hQ (by sep_entail))
      (SepWP.frame_sepPost hloop
        (F := ((record + 8#64) ↦₆₄ data) ∗
          ((record + 16#64) ↦₆₄ BitVec.ofNat 64 values.length)))) ?_
    intro sn R hpcn hrunn hn
    rcases hn with ⟨⟨_, _, h14n, hstablen⟩, hR⟩
    have hstable : nestedEncodeLengthInnerStable s0 sn :=
      nestedEncodeLengthInnerStable_trans hstablem hstablen
    have h24n : sn.readReg64 .x24 = endPtr := by
      have hs := hstable; unfold nestedEncodeLengthInnerStable at hs; simp_all
    have h10n : sn.readReg64 .x10 = 9#64 := by
      have hs := hstable; unfold nestedEncodeLengthInnerStable at hs; simp_all
    have h11n : sn.readReg64 .x11 = record := by
      have hs := hstable; unfold nestedEncodeLengthInnerStable at hs; simp_all
    have h8n : sn.readReg64 .x8 = BitVec.ofNat 64 acc := by
      have hs := hstable; unfold nestedEncodeLengthInnerStable at hs; simp_all
    have hfinish := nestedVec_encode_length_child_finish sn record endPtr (byteListPayloadLength values)
      acc last hpay hlast hpcn hrunn h24n h10n h11n
      (by simpa only [Nat.zero_add] using h14n) h8n
    refine SepWP.done_sepPost hfinish (F := nestedLengthChild record data values) ?_ ?_ ?_
    · exact Entails.trans hR (by unfold nestedLengthChild; sep_entail)
    · intro sf _ _ hf
      rcases hf with ⟨h11f, h8f, hstablef⟩
      exact ⟨h11f, by simpa only [encodeVecU8_length] using h8f,
        nestedEncodeLengthOuterStable_trans (nestedEncodeLengthOuterStable_of_inner hstable) hstablef⟩
    · simp only [emp_sepConj]
      exact Entails.refl _

end CaseStudies.AlloyRlp.Proofs
