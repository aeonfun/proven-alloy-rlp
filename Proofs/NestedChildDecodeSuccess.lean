module

public import CaseStudies.AlloyRlp.Proofs.NestedChildSuccessModel
public import CaseStudies.AlloyRlp.Proofs.NestedChildEmptyEnv
public import CaseStudies.AlloyRlp.Proofs.NestedChildBudget

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Every reviewed child success runs from the real entry through all headers,
first malloc/arbitrary reallocations and RET, including the empty list.
Only genuine reachable stock OOM remains as an internal alternative. -/
theorem nestedChild_decode_success [RlpTierCHeapPlaced] {J : MallocngIface}
    (hAlloc : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl → AllocatorContract J (tierCAllocatorPlacement mpl)) (γ : GhostName)
    (n : Nat) (hn : n < 2^59) (hmax : heapMaxRequest n ≤ MallocngMaxAllocSize)
    (s0 : State) (bytes values : List UInt8) (consumed : Nat)
    (ho : decodeVecU8 bytes = .ok (values, consumed))
    (p out slice tp brkStart : BitVec 64) (b : MallocngBudget) (ivs : List (BitVec 64 × Nat))
    (hcount : bytes.length ≤ n) (hb : bytes.length < 2^64)
    (hpc : s0.pc = nestedChildPl10.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx0 : s0.readReg64 .x0 = out)
    (hx1 : s0.readReg64 .x1 = slice)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem) :
    let A := mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
    let capacity := tierCVecCapacity 8 0 values.length
    let budget := nestedChildRunBudget 0 [] values b
    SepWP (nestedChildPC10.rebase nestedChildPl10.base (fun _ => none)) (s0.readReg64 .lr) s0
      (inputBytes p bytes ∗ memRegion (s0.sp - 224#64) 224 ∗ memRegion out 32 ∗
        (slice ↦₆₄ p) ∗ ((slice + 8#64) ↦₆₄ BitVec.ofNat 64 bytes.length) ∗
        MallocngEnv J γ A tp brkStart b ivs s0 ∗
        stackFrameAt (s0.sp - 224#64) mallocngStackBytes)
      (fun sf Q => sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧ MallocngProcPreserved s0 sf ∧
        ∃ data : BitVec 64, (capacity = 0 → data = 1#64) ∧
          (Q ⊢ inputBytes p bytes ∗ memRegion (s0.sp - 224#64) 224 ∗
            nestedChildOk out data capacity values.length ∗
            (slice ↦₆₄ (p + BitVec.ofNat 64 consumed)) ∗
            ((slice + 8#64) ↦₆₄ BitVec.ofNat 64 (bytes.length - consumed)) ∗
            nestedChildGrowOld J γ data capacity (values.map UInt8.toBitVec) ∗
            MallocngPostEnv J γ A tp brkStart budget ivs s0 sf ∗
            stackFrameAt (s0.sp - 224#64) mallocngStackBytes))
      (fun sf => ⌜NestedChildLoopOom n s0 sf⌝) := by
  dsimp only
  obtain ⟨header, off, hh, hl, hused, hi⟩ := nestedChild_decode_success_cases bytes values consumed ho
  have hbound := decodeHeader_bounds bytes header off hh
  have hpaylen : ((bytes.drop off).take header.payloadLength).length = header.payloadLength := by
    simp only [List.length_take, List.length_drop]
    omega
  have hwire := heap_u8_items_canonical ((bytes.drop off).take header.payloadLength) values hi
  by_cases he : values = []
  · subst values
    have hz : header.payloadLength = 0 := by
      have hw := congrArg List.length hwire
      simp only [hpaylen, heapU8WireList_nil, List.length_nil] at hw
      exact hw
    obtain ⟨suffix, rfl, rfl⟩ := nestedChild_empty_header_shape bytes header off hh hl hz
    have hconsumed : consumed = 1 := by simpa only [hz, Nat.add_zero] using hused
    subst consumed
    have hp := nestedChild_empty_env J γ s0 suffix p out slice tp brkStart b ivs
      (by simpa only [List.length_cons] using hb) hpc hrun hsp hx0 hx1
    refine SepWP.mono hp ?_
    intro sf Q hpcf hrunf hf
    rcases hf with ⟨hspf, hcsf, hprocf, hQ⟩
    refine ⟨hspf, hcsf, hprocf, 1#64, (by intro; rfl), ?_⟩
    simpa only [List.length_nil, tierCVecCapacity, nestedChildRunBudget, nestedChildGrowOld,
      ↓reduceIte, sepConj_emp, List.length_cons, hz, Nat.add_zero, Nat.add_sub_cancel, emp_sepConj] using hQ
  · have hlen : values.length ≤ n := by
      have hw := (heapU8WireList_length values).1
      have heq := congrArg List.length hwire
      omega
    have hc : tierCVecCapacity 8 0 values.length ≠ 0 := by
      have hb := (tierCVecCapacity_fresh_bounds 8 (by decide) values.length).1
      have hv := List.length_pos_iff.mpr he
      omega
    have hp := nestedChild_header_growing_success hAlloc γ n hn hmax s0 bytes values header off
      p out slice tp brkStart b ivs hh hl he hlen hi hb hpc hrun hsp hx0 hx1 hcl
    refine SepWP.mono hp ?_
    intro sf Q hpcf hrunf hf
    rcases hf with ⟨hspf, hcsf, hprocf, data, hwf, hQ⟩
    refine ⟨hspf, hcsf, hprocf, data, (by simpa only [hc, false_implies]), ?_⟩
    rw [hused, ← Nat.sub_sub]
    simp only [nestedChildGrowOld, hc, ↓reduceIte]
    apply Entails.trans hQ
    apply Entails.trans (Entails.pure_right hwf (Entails.refl _))
    dsimp only [MallocngInitBlock]
    sep_entail

end CaseStudies.AlloyRlp.Proofs
