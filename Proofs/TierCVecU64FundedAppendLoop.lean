module
public import CaseStudies.AlloyRlp.Proofs.TierCVecU64FundedAppendStep
public import CaseStudies.AlloyRlp.Proofs.TierCVecU64AppendGrowingLoop
public import CaseStudies.AlloyRlp.Proofs.TierCVecU64AppendBudget

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs
arm64_proof_prelude
set_option maxHeartbeats 4000000
set_option Elab.async false

/-- Successful real word-decoder loop with directly funded first/repeated
growth and exact initialized tight16 ownership. Reviewed budget bounds and
current physical/permission resources are threaded through every iteration. -/
theorem tierCVecU64_append_growing_loop_funded [RlpTierCHeapPlaced] (γ : GhostName)
    (h : HeapContext) (n : Nat) (sInit : State)
    (fuel : Nat) (bytes : List UInt8) (values : List Nat)
    (ho : decodeUIntItems 8 fuel bytes = .ok values)
    (s0 : State) (used : Nat) (bs : List (BitVec 8))
    (vec p oldData tp brkStart : BitVec 64) (b : MallocngBudget) (ivs : List (BitVec 64 × Nat))
    (hfit : TierCFundingResourcesFit h (tierCU64DecodeFundingProfile n) sInit) (hne : bytes ≠ [])
    (hlen : bs.length = 8 * used) (htotal : used + bytes.length ≤ n) (hb : bytes.length < 2^64)
    (hwf : tierCVecCapacity 4 0 used ≠ 0 →
      (MallocngTightInitBlock γ 16).pureWf oldData (8 * tierCVecCapacity 4 0 used, bs))
    (hpc : s0.pc = nestedPl0.base + 340#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx2 : s0.readReg64 .x2 = vec)
    (hx21 : s0.readReg64 .x21 = vec)
    (hx8 : s0.readReg64 .x8 = BitVec.ofNat 64 bytes.length)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem)
    (hBudget : TierCU64AppendFundingState h n used b)
    (hcon : physPlusRw s0 = physPlusRw sInit) (hcov : HeapRwCover sInit.mem s0.mem ivs)
    (hmap : ∀ a, (s0.mem.perm a).mapped = true → MallocngInIntervals (h.staticIvs ++ ivs) a) :
    let A := mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
    let capacity := tierCVecCapacity 4 0 used
    let newCapacity := tierCVecCapacity 4 0 (used + values.length)
    let stored := bs ++ tierCU64AppendValueBytes values
    SepWP (nestedPC0.rebase nestedPl0.base (fun _ => none)) (nestedPl0.base + 708#64) s0
      (tierCU64AppendLocals s0.sp vec p oldData capacity used bytes.length ∗ inputBytes p bytes ∗
        memRegion (s0.sp - 64#64) 64 ∗ memRegion (s0.sp - 112#64) 48 ∗
        (if capacity = 0 then emp else (MallocngTightInitBlock γ 16).interp oldData (8 * capacity, bs)) ∗ MallocngEnv mallocngIface γ A tp brkStart b ivs s0 ∗
        stackFrameAt (s0.sp - 112#64) mallocngStackBytes)
      (fun sf Q => tierCU64AppendStable s0 sf ∧ physPlusRw sf = physPlusRw sInit ∧
        tierCFundingStepReserve h (tierCU64DecodeFundingProfile n) ≤ sf.physMemAvail ∧
        ∃ roots : List (BitVec 64 × Nat), HeapRwCover sInit.mem sf.mem roots ∧
          (∀ a, (sf.mem.perm a).mapped = true → MallocngInIntervals (h.staticIvs ++ roots) a) ∧
          MallocngNoOrphanMappings ivs roots s0.mem sf.mem ∧ ∃ data : BitVec 64,
        (MallocngTightInitBlock γ 16).pureWf data (8 * newCapacity, stored) ∧
        (Q ⊢ tierCU64AppendLocals s0.sp vec (p + BitVec.ofNat 64 bytes.length) data
            newCapacity (used + values.length) 0 ∗ inputBytes p bytes ∗
          memRegion (s0.sp - 64#64) 64 ∗ memRegion (s0.sp - 112#64) 48 ∗
          (MallocngTightInitBlock γ 16).interp data (8 * newCapacity, stored) ∗
          MallocngEnv mallocngIface γ A tp brkStart (tierCU64AppendRunBudget used bs values b) roots sf ∗
          stackFrameAt (s0.sp - 112#64) mallocngStackBytes)) := by
  dsimp only
  induction fuel generalizing bytes values s0 used bs p oldData b ivs with
  | zero =>
    cases bytes with
    | nil => exact False.elim (hne rfl)
    | cons first tail => simp [decodeUIntItems] at ho
  | succ fuel ih =>
    obtain ⟨value, consumed, rest, hc, ht, rfl⟩ := tierCU64Append_items_cons fuel bytes values hne ho
    have hp := heap_uint_progress 8 bytes value consumed hc
    have hcapbounds := tierCVecCapacity_fresh_bounds 4 (by decide) used
    have hcap : 8 * tierCVecCapacity 4 0 used < 2^64 := by
      have hm := hfit.1
      change 16 * n + 32 ≤ 0x7fffffffffffeffe at hm
      omega
    have hs : SepWP (nestedPC0.rebase nestedPl0.base (fun _ => none))
        (nestedPl0.base + (if (bytes.drop consumed).length = 0 then 708#64 else 340#64)) s0
        (tierCU64AppendLocals s0.sp vec p oldData (tierCVecCapacity 4 0 used) used bytes.length ∗
          inputBytes p bytes ∗ memRegion (s0.sp - 64#64) 64 ∗ memRegion (s0.sp - 112#64) 48 ∗
          (if tierCVecCapacity 4 0 used = 0 then emp else (MallocngTightInitBlock γ 16).interp oldData (8 * tierCVecCapacity 4 0 used, bs)) ∗
          MallocngEnv mallocngIface γ (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl)))
            tp brkStart b ivs s0 ∗ stackFrameAt (s0.sp - 112#64) mallocngStackBytes)
        (fun sf Q => sf.readReg64 .x8 = BitVec.ofNat 64 (bytes.drop consumed).length ∧
          sf.readReg64 .x22 = BitVec.ofNat 64 used ∧ tierCU64AppendStable s0 sf ∧
          physPlusRw sf = physPlusRw sInit ∧ tierCFundingStepReserve h (tierCU64DecodeFundingProfile n) ≤ sf.physMemAvail ∧
          ∃ roots : List (BitVec 64 × Nat), HeapRwCover sInit.mem sf.mem roots ∧
            (∀ a, (sf.mem.perm a).mapped = true → MallocngInIntervals (h.staticIvs ++ roots) a) ∧
            MallocngNoOrphanMappings ivs roots s0.mem sf.mem ∧ ∃ data : BitVec 64, (MallocngTightInitBlock γ 16).pureWf data
              (8 * tierCU64AppendNextCapacity (tierCVecCapacity 4 0 used) used,
                bs ++ unpack64 (BitVec.ofNat 64 value)) ∧
            (Q ⊢ tierCU64AppendLocals s0.sp vec (p + BitVec.ofNat 64 consumed) data
                (tierCU64AppendNextCapacity (tierCVecCapacity 4 0 used) used) (used + 1)
                (bytes.drop consumed).length ∗ inputBytes p bytes ∗
              memRegion (s0.sp - 64#64) 64 ∗ memRegion (s0.sp - 112#64) 48 ∗
              (MallocngTightInitBlock γ 16).interp data
                (8 * tierCU64AppendNextCapacity (tierCVecCapacity 4 0 used) used,
                  bs ++ unpack64 (BitVec.ofNat 64 value)) ∗
              MallocngEnv mallocngIface γ (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement
                (tierCAllocatorPlacement nestedMpl))) tp brkStart
                (tierCU64AppendNextBudget (tierCVecCapacity 4 0 used) used bs b) roots sf ∗
              stackFrameAt (s0.sp - 112#64) mallocngStackBytes))
 := by
      cases bytes with
      | nil => exact False.elim (hne rfl)
      | cons first tail =>
        exact tierCVecU64_append_step_funded γ h n sInit s0 first tail value consumed
          vec p oldData tp brkStart (tierCVecCapacity 4 0 used) used bs b ivs hc hfit
          (by omega) hlen hcapbounds.1 hcap hwf hb hpc hrun hsp hx2 hx21 hx8 hcl hBudget.2.2.2.2.2 hBudget.2.2.2.1 hcon hcov hmap
    rw [tierCU64AppendNextCapacity_reviewed] at hs
    apply MultiPlacedLib.seq_codeLoaded
      (mid := nestedPl0.base + (if (bytes.drop consumed).length = 0 then 708#64 else 340#64)) hcl
    refine SepWP.seq hs ?_
    rintro sm Q hpcm hrunm ⟨h8m, _, hstablem, hconm, hresm, rootsm, hcovm, hmapm, hnom, data, hwfm, hQ⟩
    have hspm := hstablem.1
    apply SepWP.done hpcm hrunm
    intro hclm
    by_cases hz : (bytes.drop consumed).length = 0
    · have hdrop : bytes.drop consumed = [] := List.length_eq_zero_iff.mp hz
      have hrest : rest = [] := by simpa only [hdrop, decodeUIntItems, Except.ok.injEq] using ht.symm
      subst rest
      have hused : consumed = bytes.length := by simp only [List.length_drop] at hz; omega
      simp only [hz, ↓reduceIte] at hpcm
      refine SepWP.done hpcm hrunm
        ⟨hstablem, hconm, hresm, rootsm, hcovm, hmapm, hnom, data, ?_, ?_⟩
      · simpa only [List.length_cons, List.length_nil, Nat.add_zero,
          tierCU64AppendValueBytes_cons, tierCU64AppendValueBytes_nil, List.append_nil] using hwfm
      · apply Entails.trans hQ
        simp only [List.length_cons, List.length_nil, Nat.add_zero, tierCU64AppendRunBudget,
          tierCU64AppendValueBytes_cons, tierCU64AppendValueBytes_nil, List.append_nil,
          hused, hz, List.drop_length, Nat.reduceAdd, List.length_nil]
        exact Entails.refl _
    · have htail : bytes.drop consumed ≠ [] := by
        intro he
        have hh := congrArg List.length he
        simp only [List.length_nil] at hh
        exact hz hh
      simp only [hz, ↓reduceIte] at hpcm
      have hnextpos : tierCVecCapacity 4 0 (used + 1) ≠ 0 := by
        have hn := (tierCVecCapacity_fresh_bounds 4 (by decide) (used + 1)).1
        omega
      have h2m : sm.readReg64 .x2 = vec := hstablem.2.2.1.trans hx2
      have h21m : sm.readReg64 .x21 = vec := hstablem.2.2.2.2.1.trans hx21
      have hBudgetM := tierCU64Append_funding_step h n used bs b hBudget (by omega)
      have hl := ih (bytes.drop consumed) rest ht sm (used + 1)
        (bs ++ unpack64 (BitVec.ofNat 64 value)) (p + BitVec.ofNat 64 consumed) data
        (tierCU64AppendNextBudget (tierCVecCapacity 4 0 used) used bs b) rootsm htail
        (by simp only [List.length_append, unpack64_length]; omega)
        (by simp only [List.length_drop]; omega)
        (by simp only [List.length_drop]; omega)
        (fun _ => hwfm) hpcm hrunm (by simpa only [State.spAligned, hspm] using hsp)
        h2m h21m h8m hclm hBudgetM hconm hcovm hmapm
      refine SepWP.weaken_pre ?_ (SepWP.mono (heapVecU8_frame hl
        (F := inputBytes p (bytes.take consumed))) ?_)
      · apply Entails.trans hQ
        rw [nestedVec_input_split p bytes consumed hp.2.1, hspm]
        simp only [hnextpos, ↓reduceIte]
        try dsimp only [MallocngTightInitBlock]
        sep_entail
      · rintro sf Qf _ _ ⟨Qr, ⟨hstablef, hconf, hresf, rootsf, hcovf, hmapf, hnof, newData, hwff, hQr⟩, hQf⟩
        have hUsed : used + (value :: rest).length = used + 1 + rest.length := by simp; omega
        have hEnd : p + BitVec.ofNat 64 consumed + BitVec.ofNat 64 (bytes.drop consumed).length =
            p + BitVec.ofNat 64 bytes.length := by
          have hConsumed := hp.2.1
          rw [List.length_drop]
          bv_omega
        refine ⟨tierCU64AppendStable_trans hstablem hstablef, hconf, hresf,
          rootsf, hcovf, hmapf, tierCAllocator_noOrphan_trans hnom hnof, newData, ?_, ?_⟩
        · simpa only [hUsed, tierCU64AppendValueBytes_cons, List.append_assoc] using hwff
        · apply Entails.trans hQf (Entails.trans (sepConj_mono_left hQr) ?_)
          rw [hEnd, hspm]
          simp only [hUsed, tierCU64AppendRunBudget, tierCU64AppendValueBytes_cons, List.append_assoc]
          rw [nestedVec_input_split p bytes consumed hp.2.1]
          try dsimp only [MallocngTightInitBlock]
          sep_entail

end CaseStudies.AlloyRlp.Proofs
