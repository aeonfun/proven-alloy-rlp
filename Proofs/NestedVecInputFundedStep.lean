module

public import CaseStudies.AlloyRlp.Proofs.NestedVecInputFundedChild
public import CaseStudies.AlloyRlp.Proofs.NestedVecInputStep

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Uniform funded child iteration: empty children skip allocation; nonempty children execute stock malloc. -/
theorem nestedInput_funded_step [RlpTierCHeapPlaced]
    (h : HeapContext) (n : TierCFundingProfile) (sInit : State) (γ : GhostName)
    (s0 : State) (values : List UInt8) (input borrowed record tp brkStart : BitVec 64)
    (remaining : Nat) (b : MallocngBudget) (ivs : List (BitVec 64 × Nat))
    (hb : values.length < 2^63) (hreq : values.length ≤ tierCFundingMaxRequest n)
    (hpos : 0 < remaining) (hrem : remaining < 2^64)
    (hpc : s0.pc = nestedPl9.base + 136#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hx26 : s0.readReg64 .x26 = BitVec.ofNat 64 remaining)
    (hx27 : s0.readReg64 .x27 = record + 16#64)
    (hx28 : s0.readReg64 .x28 = borrowed + 8#64)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem)
    (hf : TierCFundingResourcesFit h n sInit)
    (hcost : b.peakCost ≤ tierCFundingPeakCost h n) (hcount : b.peakCount ≤ tierCFundingPeakCount h n)
    (hconserve : physPlusRw s0 = physPlusRw sInit)
    (hcover : HeapRwCover sInit.mem s0.mem ivs)
    (hmapped : ∀ a, (s0.mem.perm a).mapped = true → MallocngInIntervals (h.staticIvs ++ ivs) a) :
    let A := mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
    SepWP (nestedPC9.rebase nestedPl9.base (fun _ => none))
      (nestedPl9.base + (if remaining = 1 then 232#64 else 136#64)) s0
      (nestedInputBorrowedChild borrowed input values ∗ memRegion record 24 ∗
        MallocngEnv mallocngIface γ A tp brkStart b ivs s0 ∗ stackFrameAt s0.sp mallocngStackBytes)
      (fun sf Q => sf.readReg64 .x26 = BitVec.ofNat 64 (remaining - 1) ∧
        sf.readReg64 .x27 = record + 40#64 ∧ sf.readReg64 .x28 = borrowed + 24#64 ∧
        nestedInputLoopStable s0 sf ∧
        physPlusRw sf = physPlusRw sInit ∧
        ∃ roots : List (BitVec 64 × Nat), HeapRwCover sInit.mem sf.mem roots ∧
          (∀ a, (sf.mem.perm a).mapped = true → MallocngInIntervals (h.staticIvs ++ roots) a) ∧
          MallocngNoOrphanMappings ivs roots s0.mem sf.mem ∧
        ∃ data : BitVec 64,
          (Q ⊢ nestedInputBorrowedChild borrowed input values ∗
            nestedInputCopiedChild mallocngIface γ record data values ∗
            MallocngEnv mallocngIface γ A tp brkStart (nestedInputNextBudget values b) roots sf ∗
            stackFrameAt s0.sp mallocngStackBytes))
      (fun _ => ⌜False⌝) := by
  dsimp only
  by_cases he : values = []
  · subst values
    have hpure := SepWP.lift_noSyscalls
      (prog := nestedPC9.rebase nestedPl9.base (fun _ => none))
      (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _)
      (pure_nestedInput_child_empty s0 record borrowed remaining hpos hrem hpc hrun hx26 hx27 hx28)
    refine SepWP.mono (SepWP.weaken_pre ?_ (heapVecU8_frame hpure
      (F := pointsTo64RO borrowed input ∗
        MallocngEnv mallocngIface γ (mallocngAddrsOfPlacement
          (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))) tp brkStart b ivs s0 ∗
        stackFrameAt s0.sp mallocngStackBytes))) ?_ (by wp_close_oom_default)
    · simp only [nestedInputBorrowedChild, List.length_nil, inputBytes, List.map_nil,
        pointsToBytesRO_nil, sepConj_emp]
      sep_entail
    · intro sf Q hpcf hrunf hf
      rcases hf with ⟨Q', ⟨hvm, ⟨h26f, h27f, h28f, hstablef⟩, hQ'⟩, hQ⟩
      refine ⟨h26f, h27f, h28f, hstablef,
        (by unfold physPlusRw; rw [hvm.2.2.2.2.1, rwBytes_congr (congrFun hvm.2.1)]; exact hconserve),
        ivs, heapRwCover_of_perm _ _ _ ivs hcover (congrFun hvm.2.1),
        (by simpa only [hvm.2.1] using hmapped), heap_noOrphan_of_perm ivs hvm.2.1,
        1#64, Entails.trans hQ ?_⟩
      apply Entails.trans (sepConj_mono_left hQ')
      simp only [nestedInputBorrowedChild, nestedInputCopiedChild, nestedInputNextBudget,
        List.length_nil, List.map_nil, inputBytes, pointsToBytesRO_nil, sepConj_emp, ↓reduceIte]
      have henv : MallocngEnv mallocngIface γ tierCEnframeStoreAddrs tp brkStart b ivs s0 ⊢
          MallocngEnv mallocngIface γ tierCEnframeStoreAddrs tp brkStart b ivs sf := by
        rw [heapVecU8_env_prefix mallocngIface γ _ tp brkStart b ivs s0 sf
          hstablef.2.2.2.2.2.2.2 hvm.2.2.1]
        exact Entails.refl _
      apply Entails.trans (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left henv)))
      apply Entails.trans (Entails.pure_right (show 1#64 = 1#64 from rfl) (Entails.refl _))
      sep_entail
  · have ht := nestedInput_funded_child h n sInit γ s0 values input borrowed record tp brkStart
      remaining b ivs he hb hreq hpos hrem hpc hrun hsp hx26 hx27 hx28 hcl hf hcost hcount hconserve hcover hmapped
    dsimp only at ht
    refine SepWP.mono (SepWP.weaken_pre (by unfold nestedInputBorrowedChild; sep_entail) ht) ?_
    intro sf Q hpcf hrunf hf
    rcases hf with ⟨h26f, h27f, h28f, hstablef, hcon, roots, hcov, hmap, hno, data, hdata, halign, hwrap, hQ⟩
    refine ⟨h26f, h27f, h28f, hstablef, hcon, roots, hcov, hmap, hno, data, Entails.trans hQ ?_⟩
    simp only [nestedInputBorrowedChild, nestedInputCopiedChild, nestedInputNextBudget, he, ↓reduceIte]
    apply Entails.trans (Entails.pure_right (show data ≠ 0#64 ∧ 16 ∣ data.toNat ∧ data.toNat + values.length < 2^64 from ⟨hdata, halign, hwrap⟩) (Entails.refl _))
    sep_entail

end CaseStudies.AlloyRlp.Proofs
