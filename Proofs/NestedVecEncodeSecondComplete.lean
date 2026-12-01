module

public import CaseStudies.AlloyRlp.Proofs.NestedVecEncodeOutputReturn

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Actual output malloc return, exact RawVec initialization and complete
second nested length pass for arbitrary children, including an empty outer
list. Descriptor capacities and allocation tokens stay in the frame. -/
theorem pure_nestedVec_encode_second [RlpTierCHeapPlaced] (s0 : State)
    (children : List (List UInt8 × BitVec 64)) (data copy out : BitVec 64) (capacity : Nat)
    (hb : 24 * children.length < 2^64) (hdata : data ≠ 0#64)
    (hchildren : ∀ child ∈ children,
      child.1.length < 2^64 ∧ byteListPayloadLength child.1 < 2^64)
    (hpc : s0.pc = nestedPl15.base + 248#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hfp : s0.readReg64 .fp = s0.sp + 80#64)
    (hx0 : s0.readReg64 .x0 = data) (hx19 : s0.readReg64 .x19 = out)
    (hx21 : s0.readReg64 .x21 = BitVec.ofNat 64 capacity)
    (hx23 : s0.readReg64 .x23 = BitVec.ofNat 64 children.length)
    (hx24 : s0.readReg64 .x24 = copy + BitVec.ofNat 64 (24 * children.length))
    (hx25 : s0.readReg64 .x25 = copy) :
    SepWP (nestedPurePC15.rebase nestedPl15.base (fun _ => none))
      (nestedPl15.base + (if children = [] then 420#64 else 412#64)) s0
      ((memRegion (s0.sp + 8#64) 8 ∗ memRegion (s0.sp + 48#64) 24) ∗
        nestedLengthChildren copy children)
      (sepPost (fun sf =>
        sf.readReg64 .x8 = BitVec.ofNat 64 (nestedListPayloadLength (children.map Prod.fst)) ∧
        sf.readReg64 .x0 = data ∧ sf.readReg64 .x19 = out ∧
        sf.readReg64 .x21 = BitVec.ofNat 64 capacity ∧
        sf.readReg64 .x23 = BitVec.ofNat 64 children.length ∧
        sf.readReg64 .x24 = copy + BitVec.ofNat 64 (24 * children.length) ∧
        sf.readReg64 .x25 = copy ∧ nestedEncodePassStable s0 sf)
        (((s0.sp + 8#64) ↦₆₄ out) ∗
          ((s0.sp + 48#64) ↦₆₄ BitVec.ofNat 64 capacity) ∗
          ((s0.sp + 56#64) ↦₆₄ data) ∗ ((s0.sp + 64#64) ↦₆₄ 0#64) ∗
          nestedLengthChildren copy children)) := by
  have hpref := pure_nestedVec_encode_output_return s0 data copy out children.length capacity
    (by omega) hdata hpc hrun hsp hfp hx0 hx19 hx21 hx23 hx25
  by_cases hz : children = []
  · subst children
    have hx24' : s0.readReg64 .x24 = copy := by simpa using hx24
    simpa only [nestedLengthChildren, sepConj_emp, List.map_nil, nestedListPayloadLength_nil,
      List.length_nil, Nat.mul_zero, BitVec.add_zero, ↓reduceIte] using
      SepWP.mono hpref (fun sf Q hpcf hrunf hf => by
        rcases hf with ⟨⟨h8, _, h0, h19, h21, h23, h24, h25, hs⟩, hQ⟩
        exact ⟨⟨h8, h0, h19, h21, h23, h24.trans hx24', h25, hs⟩, hQ⟩)
  · have hpos := List.length_pos_iff.mpr hz
    simp only [Nat.ne_of_gt hpos, ↓reduceIte, hz] at hpref ⊢
    refine SepWP.bind_sepPost hpref (F := nestedLengthChildren copy children) (Entails.refl _) ?_
    intro sm hpcm hrunm hm
    rcases hm with ⟨h8m, hpass, h0m, h19m, h21m, h23m, h24m, h25m, hstablem⟩
    obtain ⟨h9m, h10m, h11m⟩ := hpass (by omega)
    have hloop := pure_nestedVec_encode_second_loop sm children copy 0 hz hb hchildren
      hpcm hrunm (h24m.trans hx24) h9m h10m h11m h8m
    refine SepWP.done_sepPost hloop
      (F := ((s0.sp + 8#64) ↦₆₄ out) ∗
        ((s0.sp + 48#64) ↦₆₄ BitVec.ofNat 64 capacity) ∗
        ((s0.sp + 56#64) ↦₆₄ data) ∗ ((s0.sp + 64#64) ↦₆₄ 0#64))
      (by sep_entail) ?_ (by sep_entail)
    intro sf _ _ hf
    rcases hf with ⟨_, h8f, hstablef⟩
    unfold nestedEncodePassStable nestedEncodeLengthOuterStable heapU64FinishStable
      nestedEncodeHighStable MallocngProcPreserved at *
    simp_all

end CaseStudies.AlloyRlp.Proofs
