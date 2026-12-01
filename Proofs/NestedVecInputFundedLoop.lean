module

public import CaseStudies.AlloyRlp.Proofs.NestedVecInputFundedStep
public import CaseStudies.AlloyRlp.Proofs.NestedVecInputLoop

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Arbitrarily many actual funded child iterations, with exact successor environments and resources. -/
theorem nestedInput_funded_loop [RlpTierCHeapPlaced]
    (h : HeapContext) (n : TierCFundingProfile) (sInit : State) (γ : GhostName)
    (s0 : State) (children : List (List UInt8 × BitVec 64))
    (borrowed record tp brkStart : BitVec 64) (b : MallocngBudget)
    (ivs : List (BitVec 64 × Nat)) (hne : children ≠ []) (hb : 24 * children.length < 2^64)
    (hchildren : ∀ child ∈ children,
      child.1.length < 2^63 ∧ child.1.length ≤ tierCFundingMaxRequest n)
    (hpc : s0.pc = nestedPl9.base + 136#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hx26 : s0.readReg64 .x26 = BitVec.ofNat 64 children.length)
    (hx27 : s0.readReg64 .x27 = record + 16#64)
    (hx28 : s0.readReg64 .x28 = borrowed + 8#64)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem)
    (hf : TierCFundingResourcesFit h n sInit)
    (hcost : (nestedInputBudget (children.map Prod.fst) b).peakCost ≤ tierCFundingPeakCost h n)
    (hcount : (nestedInputBudget (children.map Prod.fst) b).peakCount ≤ tierCFundingPeakCount h n)
    (hconserve : physPlusRw s0 = physPlusRw sInit)
    (hcover : HeapRwCover sInit.mem s0.mem ivs)
    (hmapped : ∀ a, (s0.mem.perm a).mapped = true → MallocngInIntervals (h.staticIvs ++ ivs) a) :
    let A := mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
    SepWP (nestedPC9.rebase nestedPl9.base (fun _ => none)) (nestedPl9.base + 232#64) s0
      (nestedInputBorrowed borrowed children ∗ memRegion record (24 * children.length) ∗
        MallocngEnv mallocngIface γ A tp brkStart b ivs s0 ∗ stackFrameAt s0.sp mallocngStackBytes)
      (fun sf Q => sf.readReg64 .x26 = 0#64 ∧
        sf.readReg64 .x27 = record + 16#64 + BitVec.ofNat 64 (24 * children.length) ∧
        sf.readReg64 .x28 = borrowed + 8#64 + BitVec.ofNat 64 (16 * children.length) ∧
        nestedInputLoopStable s0 sf ∧
        physPlusRw sf = physPlusRw sInit ∧
        ∃ roots : List (BitVec 64 × Nat), HeapRwCover sInit.mem sf.mem roots ∧
          (∀ a, (sf.mem.perm a).mapped = true → MallocngInIntervals (h.staticIvs ++ roots) a) ∧
          MallocngNoOrphanMappings ivs roots s0.mem sf.mem ∧
        ∃ copies : List (List UInt8 × BitVec 64), copies.map Prod.fst = children.map Prod.fst ∧
          (Q ⊢ nestedInputBorrowed borrowed children ∗ nestedInputCopied mallocngIface γ record copies ∗
            MallocngEnv mallocngIface γ A tp brkStart (nestedInputBudget (children.map Prod.fst) b) roots sf ∗
            stackFrameAt s0.sp mallocngStackBytes))
      (fun _ => ⌜False⌝) := by
  dsimp only
  induction children generalizing s0 borrowed record b ivs with
  | nil => exact False.elim (hne rfl)
  | cons child rest ih =>
    obtain ⟨values, input⟩ := child
    have hchild := hchildren (values, input) (by simp)
    have hpos : 0 < ((values, input) :: rest).length := by simp
    have hfields := nestedInputBudget_fields (((values, input) :: rest).map Prod.fst) b
    have hs := nestedInput_funded_step h n sInit γ s0 values input borrowed record tp brkStart
      ((values, input) :: rest).length b ivs hchild.1 hchild.2 hpos (by omega)
      hpc hrun hsp hx26 hx27 hx28 hcl hf
      (Nat.le_trans hfields.2.2.2.2.1 hcost) (Nat.le_trans hfields.2.2.1 hcount)
      hconserve hcover hmapped
    dsimp only at hs
    have hsize : 24 * ((values, input) :: rest).length = 24 + 24 * rest.length := by simp; omega
    apply MultiPlacedLib.seq_codeLoaded
      (mid := nestedPl9.base + (if ((values, input) :: rest).length = 1 then 232#64 else 136#64)) hcl
    refine SepWP.weaken_pre ?_ (heapVecU8_seq_frame
      (F := nestedInputBorrowed (borrowed + 16#64) rest ∗
        memRegion (record + 24#64) (24 * rest.length)) hs ?_)
    · rw [hsize, memRegion_split record 24 (24 * rest.length) (by omega)]
      simp only [nestedInputBorrowed]
      sep_entail
    · intro sm Q hpcm hrunm hm
      rcases hm with ⟨h26m, h27m, h28m, hstablem, hconm, ivsm, hcovm, hmapm, hno, data, hQ⟩
      apply SepWP.done hpcm hrunm
      intro hclm
      by_cases ht : rest = []
      · subst rest
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, ↓reduceIte] at hpcm
        apply SepWP.done hpcm hrunm
        refine ⟨by simpa using h26m, ?_, ?_, hstablem, hconm, ivsm, hcovm, hmapm, hno, [(values, data)], rfl, ?_⟩
        · rw [h27m]; simp only [List.length_cons, List.length_nil]; bv_arith
        · rw [h28m]; simp only [List.length_cons, List.length_nil]; bv_arith
        · apply Entails.trans (sepConj_mono_left hQ)
          simp only [nestedInputBorrowed, nestedInputCopied, nestedInputBudget,
            List.map_cons, List.map_nil, nestedInputBorrowedChild, Prod.fst,
            List.length_nil, Nat.mul_zero, memRegion_zero, sepConj_emp, emp_sepConj]
          sep_entail
      · have hrest := List.length_pos_iff.mpr ht
        have hnot : ((values, input) :: rest).length ≠ 1 := by simp only [List.length_cons]; omega
        simp only [hnot, ↓reduceIte] at hpcm
        have hpre : Q ∗ (nestedInputBorrowed (borrowed + 16#64) rest ∗
            memRegion (record + 24#64) (24 * rest.length)) ⊢
            ((nestedInputBorrowed (borrowed + 16#64) rest ∗
              memRegion (record + 24#64) (24 * rest.length) ∗
              MallocngEnv mallocngIface γ tierCEnframeStoreAddrs tp brkStart
                (nestedInputNextBudget values b) ivsm sm ∗ stackFrameAt sm.sp mallocngStackBytes) ∗
              (nestedInputBorrowedChild borrowed input values ∗
                nestedInputCopiedChild mallocngIface γ record data values)) := by
          apply Entails.trans (sepConj_mono_left hQ)
          rw [hstablem.1]
          sep_entail
        apply SepWP.weaken_pre hpre
        have hloop := ih sm (borrowed + 16#64) (record + 24#64)
          (nestedInputNextBudget values b) ivsm ht
          (by simp only [List.length_cons] at hb; omega)
          (fun child hc => hchildren child (List.mem_cons_of_mem _ hc)) hpcm hrunm
          (by simpa only [State.spAligned, hstablem.1] using hsp)
          (by simpa only [List.length_cons, Nat.add_sub_cancel] using h26m)
          (by rw [h27m]; bv_arith) (by rw [h28m]; bv_arith) hclm
          (by simpa only [List.map_cons, Prod.fst, nestedInputBudget] using hcost)
          (by simpa only [List.map_cons, Prod.fst, nestedInputBudget] using hcount)
          hconm hcovm hmapm
        refine SepWP.mono (heapVecU8_frame hloop
          (F := nestedInputBorrowedChild borrowed input values ∗
            nestedInputCopiedChild mallocngIface γ record data values)) ?_ ?_
        · intro sf R hpcf hrunf hf
          rcases hf with ⟨R', ⟨h26f, h27f, h28f, hstablef, hconf, roots, hcovf, hmapf, hnof, copies, hvalues, hR'⟩, hR⟩
          refine ⟨h26f, ?_, ?_, nestedInputLoopStable_trans hstablem hstablef,
            hconf, roots, hcovf, hmapf, heapVecU8_noOrphan_trans hno hnof,
            (values, data) :: copies, by simp only [List.map_cons, Prod.fst, hvalues], ?_⟩
          · rw [h27f]; simp only [List.length_cons]; bv_arith
          · rw [h28f]; simp only [List.length_cons]; bv_arith
          · apply Entails.trans hR
            apply Entails.trans (sepConj_mono_left hR')
            simp only [nestedInputBorrowed, nestedInputCopied, nestedInputBudget, List.map_cons, Prod.fst]
            rw [hstablem.1]
            sep_entail
        · intro sf R hsf ho
          exact ho

end CaseStudies.AlloyRlp.Proofs
