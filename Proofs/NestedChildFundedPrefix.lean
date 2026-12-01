module

public import CaseStudies.AlloyRlp.Proofs.NestedChildFundedStep
public import CaseStudies.AlloyRlp.Proofs.NestedChildFundedBudget
public import CaseStudies.AlloyRlp.Proofs.HeapVecU8GrowingLoop

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Arbitrarily many actual child iterations from any current allocation,
including the empty RawVec. Every first/repeated growth, owned initialized
prefix, exact push capacity and allocation history is composed. Success wire
shape will be derived from the reviewed model by the caller. -/
theorem nestedChild_growing_prefix_funded [RlpTierCHeapPlaced]
    (h : HeapContext) (n limit : Nat) (sInit : State) (γ : GhostName)
    (baseBudget : MallocngBudget)
    (values suffix : List UInt8) (s0 : State) (p data tp brkStart : BitVec 64)
    (capacity : Nat) (bs : List (BitVec 8)) (b : MallocngBudget)
    (ivs : List (BitVec 64 × Nat))
    (hne : values ≠ []) (hroom : bs.length ≤ capacity)
    (hshape : capacity ≤ 2 * bs.length + 8) (htotal : bs.length + values.length ≤ limit)
    (hwf : capacity ≠ 0 → (MallocngTightInitBlock γ 16).pureWf data (capacity, bs))
    (hb : (heapU8WireList values ++ suffix).length < 2^64)
    (hpc : s0.pc = nestedChildPl10.base + 400#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hx8 : s0.readReg64 .x8 = BitVec.ofNat 64 (heapU8WireList values ++ suffix).length)
    (hx22 : s0.readReg64 .x22 = BitVec.ofNat 64 bs.length)
    (hx0 : s0.readReg64 .x0 = s0.readReg64 .x21)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem)
    (hfit : TierCNestedDecodeResourcesFit h n sInit) (hlimit : limit ≤ n)
    (hBudget : HeapBudgetPost { h with budget := baseBudget } limit capacity b)
    (hzBudget : capacity = 0 → b = baseBudget)
    (hbaseCount : heapPeakCount { h with budget := baseBudget } ≤ tierCPeakCount h n)
    (hbaseCost : heapPeakCost { h with budget := baseBudget } limit ≤ tierCPeakCost h n)
    (hconserve : physPlusRw s0 = physPlusRw sInit)
    (hcover : HeapRwCover sInit.mem s0.mem ivs)
    (hmapped : ∀ a, (s0.mem.perm a).mapped = true → MallocngInIntervals (h.staticIvs ++ ivs) a) :
    let A := mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
    let cap' := nestedChildRunCapacity capacity bs.length values.length
    let b' := nestedChildRunBudget capacity bs values b
    SepWP (nestedChildPC10.rebase nestedChildPl10.base (fun _ => none))
      (nestedChildPl10.base + (if suffix.length = 0 then 596#64 else 400#64)) s0
      (nestedChildLoopMemoryTight γ s0.sp p data capacity bs (heapU8WireList values ++ suffix) ∗
        MallocngEnv mallocngIface γ A tp brkStart b ivs s0)
      (fun sf Q => sf.readReg64 .x8 = BitVec.ofNat 64 suffix.length ∧
        sf.readReg64 .x22 = BitVec.ofNat 64 (bs.length + values.length) ∧
        sf.readReg64 .x0 = s0.readReg64 .x21 ∧ nestedChildLoopStable s0 sf ∧
        physPlusRw sf = physPlusRw sInit ∧
        ∃ roots : List (BitVec 64 × Nat), HeapRwCover sInit.mem sf.mem roots ∧
          (∀ a, (sf.mem.perm a).mapped = true → MallocngInIntervals (h.staticIvs ++ roots) a) ∧
          MallocngNoOrphanMappings ivs roots s0.mem sf.mem ∧
        ∃ data' : BitVec 64, (MallocngTightInitBlock γ 16).pureWf data' (cap', bs ++ values.map UInt8.toBitVec) ∧
          (Q ⊢ nestedChildLoopMemoryTight γ s0.sp
            (p + BitVec.ofNat 64 (heapU8WireList values).length) data' cap' (bs ++ values.map UInt8.toBitVec) suffix ∗
            pointsToBytesRO p ((heapU8WireList values).map UInt8.toBitVec) ∗
            MallocngEnv mallocngIface γ A tp brkStart b' roots sf))
      := by
  dsimp only
  induction values generalizing s0 p data capacity bs b ivs with
  | nil => exact False.elim (hne rfl)
  | cons value values ih =>
    have hused : bs.length < n := by simp only [List.length_cons] at htotal; omega
    have hcap : capacity < 2^62 := by
      have hn := hfit.1
      change 64 * n + 256 ≤ 0x7fffffffffffeffe at hn
      omega
    have hnewroom : bs.length + 1 ≤ nestedChildNextCapacity capacity bs.length := by
      unfold nestedChildNextCapacity; split <;> omega
    have hnewshape : nestedChildNextCapacity capacity bs.length ≤ 2 * (bs.length + 1) + 8 := by
      unfold nestedChildNextCapacity; split <;> omega
    have hstep := nestedChild_step_funded h n sInit γ s0 value (heapU8WireList values ++ suffix) p data tp brkStart
      capacity bs b ivs hroom hcap (by omega) hwf
      (by simpa only [heapU8WireList_cons, List.append_assoc] using hb) hpc hrun hsp
      (by simpa only [heapU8WireList_cons, List.append_assoc] using hx8) hx22 hx0 hcl hfit
      (Nat.le_trans hBudget.2.2.2.2.2 hbaseCost) (Nat.le_trans hBudget.2.2.2.1 hbaseCount)
      hconserve hcover hmapped
    apply MultiPlacedLib.seq_codeLoaded
      (mid := nestedChildPl10.base + (if (heapU8WireList values ++ suffix).length = 0 then 596#64 else 400#64)) hcl
    refine SepWP.weaken_pre (by rw [sepConj_emp]; simp only [heapU8WireList_cons, List.append_assoc]; exact Entails.refl _)
      (heapVecU8_seq_frame (F := emp) hstep ?_)
    intro sm Q hpcm hrunm hm
    rcases hm with ⟨h8m, h22m, h0m, hstablem, hconm, rootsm, hcovm, hmapm, hnom, data', hwf', hQ⟩
    have hspm := hstablem.1
    apply SepWP.done hpcm hrunm
    intro hclm
    by_cases ht : values = []
    · subst values
      simp only [heapU8WireList_nil, List.nil_append] at hpcm
      refine SepWP.done hpcm hrunm ⟨h8m, by simpa using h22m, h0m, hstablem, hconm, rootsm, hcovm, hmapm, hnom, data', ?_, ?_⟩
      · simpa only [List.map_cons, List.map_nil, List.length_cons, List.length_nil,
          nestedChildRunCapacity, nestedChildRunBudget] using hwf'
      · apply Entails.trans (by rw [sepConj_emp]; exact hQ)
        simp only [heapU8WireList_cons, heapU8WireList_nil, List.append_nil,
          List.map_cons, List.map_nil, List.length_cons, List.length_nil,
          nestedChildRunCapacity, nestedChildRunBudget]
        sep_entail
    · have hnonzero : (heapU8WireList values ++ suffix).length ≠ 0 := by
        have hv := (heapU8WireList_length values).1
        simp only [List.length_append]
        have hp := List.length_pos_iff.mpr ht
        omega
      simp only [hnonzero, ↓reduceIte] at hpcm
      have hbt : (heapU8WireList values ++ suffix).length < 2^64 := by
        simp only [heapU8WireList_cons, List.length_append] at hb ⊢; omega
      have h0next : sm.readReg64 .x0 = sm.readReg64 .x21 := h0m.trans hstablem.2.2.2.1.symm
      have hloop := ih sm (p + BitVec.ofNat 64 (heapU8Wire value).length) data'
        (nestedChildNextCapacity capacity bs.length) (bs ++ [value.toBitVec])
        (nestedChildNextBudget capacity bs b) rootsm ht
        (by simpa only [List.length_append, List.length_singleton] using hnewroom)
        (by simpa only [List.length_append, List.length_singleton] using hnewshape)
        (by simp only [List.length_append, List.length_singleton]
            simp only [List.length_cons] at htotal
            omega)
        (fun _ => hwf') hbt hpcm hrunm (by simpa only [State.spAligned, hspm] using hsp)
        h8m (by simpa only [List.length_append, List.length_singleton] using h22m) h0next hclm
        (nestedChild_budget_step { h with budget := baseBudget } limit capacity bs b hroom hshape
          (by simp only [List.length_cons] at htotal; omega) hBudget hzBudget)
        (by intro hz; have hh := hnewroom; rw [hz] at hh; omega)
        hconm hcovm hmapm
      refine SepWP.mono (SepWP.weaken_pre ?_ (heapVecU8_frame
        (F := pointsToBytesRO p ((heapU8Wire value).map UInt8.toBitVec)) hloop)) ?_
      · rw [sepConj_emp]
        apply Entails.trans hQ
        rw [hspm]
        sep_entail
      · intro sf R hpcf hrunf hf
        rcases hf with ⟨R', hloopf, hR⟩
        rcases hloopf with ⟨h8f, h22f, h0f, hstablef, hconf, rootsf, hcovf, hmapf, hnof, data'', hwf'', hR'⟩
        have hbs : (bs ++ [value.toBitVec]) ++ values.map UInt8.toBitVec =
            bs ++ (value :: values).map UInt8.toBitVec := by simp
        have hlength : (bs ++ [value.toBitVec]).length + values.length =
            bs.length + (value :: values).length := by simp; omega
        have hcursor : (p + BitVec.ofNat 64 (heapU8Wire value).length) +
            BitVec.ofNat 64 (heapU8WireList values).length =
            p + BitVec.ofNat 64 (heapU8WireList (value :: values)).length := by
          simp only [heapU8WireList_cons, List.length_append]; bv_arith
        have hcapEq : nestedChildRunCapacity (nestedChildNextCapacity capacity bs.length)
            (bs ++ [value.toBitVec]).length values.length =
            nestedChildRunCapacity capacity bs.length (value :: values).length := by
          simp only [List.length_append, List.length_singleton, List.length_cons, List.length_nil, nestedChildRunCapacity]
        refine ⟨h8f, by simpa only [hlength] using h22f, h0f.trans hstablem.2.2.2.1,
          nestedChildLoopStable_trans hstablem hstablef, hconf, rootsf, hcovf, hmapf,
          tierCAllocator_noOrphan_trans hnom hnof, data'', ?_, ?_⟩
        · simpa only [hbs, hcapEq] using hwf''
        · apply Entails.trans hR
          apply Entails.trans (sepConj_mono_left hR')
          rw [hbs, hcursor, hcapEq, hspm]
          simp only [nestedChildRunBudget, heapU8WireList_cons, List.map_append,
              pointsToBytesRO_append, List.length_map]
          sep_entail

end CaseStudies.AlloyRlp.Proofs
