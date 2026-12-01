module

public import CaseStudies.AlloyRlp.Proofs.NestedVecEncodeChildWrite

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

set_option maxHeartbeats 8000000
set_option Elab.async false

/-- One complete actual nested-encoder child, including empty children and
every long child-list-header width. All child bytes and descriptor fields are
preserved; exact output fit proves every growth/reserve branch unreachable. -/
theorem nestedVec_encode_child [RlpTierCHeapPlaced] (s0 : State)
    (values : List UInt8) (record p data : BitVec 64) (capacity used : Nat)
    (hb : values.length < 2^64) (hpay : byteListPayloadLength values < 2^64)
    (hcap : capacity < 2^64) (hfit : used + (encodeVecU8 values).length ≤ capacity)
    (hpc : s0.pc = nestedPl15.base + 624#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hfp : s0.readReg64 .fp = s0.sp + 80#64)
    (hx19 : s0.readReg64 .x19 = record) (hx21 : s0.readReg64 .x21 = BitVec.ofNat 64 used)
    (hx26 : s0.readReg64 .x26 = 1#64) (hx27 : s0.readReg64 .x27 = 129#64)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem) :
    SepWP (nestedPC15.rebase nestedPl15.base (fun _ => none)) (nestedPl15.base + 612#64) s0
      (nestedLengthChild record p values ∗
        ((s0.sp + 48#64) ↦₆₄ BitVec.ofNat 64 capacity) ∗ ((s0.sp + 56#64) ↦₆₄ data) ∗
        ((s0.sp + 64#64) ↦₆₄ BitVec.ofNat 64 used) ∗ memRegion (s0.sp + 72#64) 8 ∗
        memRegion (data + BitVec.ofNat 64 used) (encodeVecU8 values).length)
      (sepPost (fun sf => ProofLib.NonSyscallPreserved s0 sf ∧
        sf.readReg64 .x21 = BitVec.ofNat 64 (used + (encodeVecU8 values).length) ∧
        nestedEncodeChildStable s0 sf)
        (nestedLengthChild record p values ∗
          ((s0.sp + 48#64) ↦₆₄ BitVec.ofNat 64 capacity) ∗ ((s0.sp + 56#64) ↦₆₄ data) ∗
          ((s0.sp + 64#64) ↦₆₄ BitVec.ofNat 64 (used + (encodeVecU8 values).length)) ∗
          memRegion (s0.sp + 72#64) 8 ∗
          pointsToBytes (data + BitVec.ofNat 64 used) ((encodeVecU8 values).map UInt8.toBitVec))) := by
  by_cases he : values = []
  · subst values
    have h := nestedEncode_lift_pure (pure_nestedVec_encode_child_empty s0 record data capacity used
      hcap (by simpa only [encodeVecU8_length, byteListPayloadLength_nil,
        headerLength_short true 0 (by decide), Nat.add_zero] using hfit)
      hpc hrun hsp hfp hx19 hx21)
    refine SepWP.done_sepPost h
      (F := ((record + 8#64) ↦₆₄ p) ∗ memRegion (s0.sp + 72#64) 8) ?_ ?_ ?_
    · simp only [nestedLengthChild, List.length_nil, List.map_nil, pointsToBytes_nil,
        sepConj_emp, encodeVecU8_length, byteListPayloadLength_nil,
        headerLength_short true 0 (by decide), Nat.add_zero]
      sep_entail
    · intro sf _ _ hf
      simpa only [encodeVecU8_length, byteListPayloadLength_nil,
        headerLength_short true 0 (by decide), Nat.add_zero] using hf
    · simp only [nestedLengthChild, List.length_nil, List.map_nil, pointsToBytes_nil,
        sepConj_emp, show encodeVecU8 [] = [192] from rfl, List.map_cons,
        List.map_nil, pointsToBytes_cons, show (192 : UInt8).toBitVec = 192#8 from rfl,
        show (encodeVecU8 []).length = 1 from rfl]
      sep_entail
  · have hsize := nestedEncode_lift_pure
      (pure_nestedVec_encode_child_size s0 values record p he hb hpc hrun hx19 hx26)
    apply MultiPlacedLib.seq_codeLoaded (mid := nestedPl15.base + 672#64) hcl
    refine SepWP.bind_sepPost hsize
      (F := ((s0.sp + 48#64) ↦₆₄ BitVec.ofNat 64 capacity) ∗ ((s0.sp + 56#64) ↦₆₄ data) ∗
        ((s0.sp + 64#64) ↦₆₄ BitVec.ofNat 64 used) ∗ memRegion (s0.sp + 72#64) 8 ∗
        memRegion (data + BitVec.ofNat 64 used) (encodeVecU8 values).length)
      (Entails.refl _) ?_
    intro sm hpcm hrunm hm
    rcases hm with ⟨hvm, h20m, h28m, h22m, h21m, hstablem⟩
    apply SepWP.done hpcm hrunm
    intro hclm
    have hspm : sm.sp = s0.sp := hstablem.1
    have hwrite := nestedVec_encode_child_write sm values p data capacity used he hb hpay hcap hfit
      hpcm hrunm (by simpa only [State.spAligned, hspm] using hsp)
      (by unfold nestedEncodeChildStable at hstablem; simp_all) h20m (h21m.trans hx21) h22m
      (by unfold nestedEncodeChildStable at hstablem; simp_all) h28m hclm
    refine SepWP.done_sepPost hwrite
      (F := ((record + 8#64) ↦₆₄ p) ∗
        ((record + 16#64) ↦₆₄ BitVec.ofNat 64 values.length)) ?_ ?_ ?_
    · rw [hspm]
      unfold nestedLengthChild
      sep_entail
    · intro sf _ _ hf
      rcases hf with ⟨hvf, h21f, hstablef⟩
      exact ⟨hvm.trans hvf, h21f, nestedEncodeChildStable_trans hstablem hstablef⟩
    · rw [hspm]
      unfold nestedLengthChild
      sep_entail

end CaseStudies.AlloyRlp.Proofs
