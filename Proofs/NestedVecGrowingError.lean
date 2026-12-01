module

public import CaseStudies.AlloyRlp.Proofs.NestedVecChildStep
public import CaseStudies.AlloyRlp.Proofs.NestedVecChildErrorComplete
public import CaseStudies.AlloyRlp.Proofs.NestedVecErrorBudget

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Every malformed nested payload after an arbitrary accepted prefix runs
through the real child BL, all successful child/outer growth iterations,
malformed-child cleanup, all accepted-child and outer frees, error stores and
full160-byte ABI RET. Exact global error budget and no-orphan state return. -/
theorem nestedVec_growing_error [RlpTierCHeapPlaced] (h : HeapContext)
    (hAlloc : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl → AllocatorContract h.iface (tierCAllocatorPlacement mpl))
    (n : Nat) (sInit entry : State) (fuel : Nat) (bytes : List UInt8) (e : DecodeError)
    (he : decodeVecU8Items fuel bytes = .error e) (hfuel : bytes.length ≤ fuel)
    (s0 : State) (children : List (List UInt8 × TierCAllocation))
    (p data out : BitVec 64) (b : MallocngBudget) (ivs : List (BitVec 64 × Nat))
    (hfit : TierCHeapResourcesFit h n sInit)
    (hmeta : ∀ child ∈ children, child.2.capacity = tierCVecCapacity 8 0 child.1.length)
    (hchildren : ∀ child ∈ children, child.2.capacity < 2^64)
    (hbudget : NestedVecBudgetState h n (children.map Prod.fst) b)
    (htotal : children.length + ((children.map Prod.fst).map List.length).sum + bytes.length ≤ n)
    (hb : bytes.length < 2^64) (hin : p.toNat + bytes.length ≤ 2^64)
    (hpc : s0.pc = nestedPl13.base + 396#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hfp : s0.readReg64 .fp = s0.sp + 80#64)
    (hx19 : s0.readReg64 .x19 = out) (hx20 : s0.readReg64 .x20 = 24#64)
    (hx27 : s0.readReg64 .x27 = entry.readReg64 .x27)
    (hx28 : s0.readReg64 .x28 = entry.readReg64 .x28)
    (hv : calleeSavedVRegs s0 = calleeSavedVRegs entry)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem) :
    let A := mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
    let capacity := tierCVecCapacity 4 0 children.length
    SepWP (nestedPC13.rebase nestedPl13.base (fun _ => none)) (entry.readReg64 .lr) s0
      ((nestedVecLoopLocals s0.sp p data capacity children.length bytes.length ∗
        memRegion (s0.sp + 48#64) 32 ∗ inputBytes p bytes ∗
        nestedDecodedChildren h.iface h.γ data children ∗ nestedDecodedOuter h.iface h.γ data capacity children.length ∗
        memRegion (s0.sp - 224#64) 224 ∗ stackFrameAt (s0.sp - 224#64) mallocngStackBytes ∗
        MallocngEnv h.iface h.γ A h.tp h.brkStart b ivs s0) ∗
        memRegion s0.sp 8 ∗ memRegion out 40 ∗ nestedVecSaved s0.sp entry ∗
        pointsToBytesRO (nestedMpl.ρ nestedErrorTableSym) alloyRlpTierCHeapPlacedData5)
      (fun sf Q => sf.readReg64 .x0 = BitVec.ofNat 64 e.code ∧ sf.sp = s0.sp + 160#64 ∧
        CalleeSavedPreserved entry sf ∧ MallocngProcPreserved s0 sf ∧
        ∃ budget : MallocngBudget, TierCHeapBudgetPost h n [] [] budget ∧
          (Q ⊢ inputBytes p bytes ∗ memRegion s0.sp 160 ∗
            memRegion (s0.sp - 224#64) 224 ∗ stackFrameAt (s0.sp - 224#64) mallocngStackBytes ∗
            pointsToBytes out ((heapRecord 0 0 { error := e.code }).map UInt8.toBitVec) ∗
            pointsToBytesRO (nestedMpl.ρ nestedErrorTableSym) alloyRlpTierCHeapPlacedData5 ∗
            MallocngPostEnv h.iface h.γ A h.tp h.brkStart budget ivs s0 sf))
      (fun sf => ⌜NestedVecLoopOom s0 sf⌝) := by
  dsimp only
  induction fuel generalizing bytes s0 children p data b ivs with
  | zero =>
    have hz : bytes = [] := List.length_eq_zero_iff.mp (by omega)
    simp [hz, decodeVecU8Items] at he
  | succ fuel ih =>
    have hne : bytes ≠ [] := by intro hz; simp [hz, decodeVecU8Items] at he
    have hnum := nestedChild_tierC_numeric h n sInit hfit
    have hcapbounds := tierCVecCapacity_fresh_bounds 4 (by decide) children.length
    have hcap : 24 * tierCVecCapacity 4 0 children.length < 2^64 := by
      have hm := hfit.1
      change 64 * n + 256 ≤ 0x7fffffffffffeffe at hm
      omega
    cases hc : decodeVecU8 bytes with
    | error childError =>
      have hcode : childError = e := by
        cases bytes with
        | nil => exact False.elim (hne rfl)
        | cons first tail => simpa only [decodeVecU8Items, hc, Except.bind, Bind.bind, Except.error.injEq] using he
      subst childError
      let current : HeapContext := { h with budget := b, dynamicIvs := ivs }
      have ht := nestedVec_child_error_complete current hAlloc n hnum.1 hnum.2 entry s0 bytes e hc children
        p data out (tierCVecCapacity 4 0 children.length) hchildren hcapbounds.1 hcap (by omega) hb hin
        hpc hrun hsp hfp hx19 hx27 hx28 hv hcl
      dsimp only at ht
      refine SepWP.mono (SepWP.weaken_pre ?_ ht) ?_ ?_
      · unfold nestedVecLoopLocals current
        sep_entail
      · intro sf Q hpcf hrunf hret
        rcases hret with ⟨h0f, hspf, hcsf, hprocf, childBudget, hchildBudget, hQ⟩
        have hs := nestedVec_failed_child_budget h n (children.map Prod.fst) bytes.length b childBudget
          hbudget (by simpa only [List.length_map] using htotal) hchildBudget
        have hf := nestedVec_error_cleanup_budget h n children childBudget hs hmeta
        refine ⟨h0f, hspf, hcsf, hprocf,
          nestedDecodedErrorBudget (tierCVecCapacity 4 0 children.length) children childBudget, hf, ?_⟩
        apply Entails.trans hQ
        unfold current
        sep_entail
      · intro sf Q _ hoom
        simp only [satisfies_pure_sepConj] at hoom ⊢
        rcases hoom.1 with ⟨request, peak, _, hoom'⟩
        exact ⟨⟨request, peak, hoom'⟩, hoom.2⟩
    | ok pair =>
      obtain ⟨value, consumed⟩ := pair
      have ht : decodeVecU8Items fuel (bytes.drop consumed) = .error e := by
        cases bytes with
        | nil => exact False.elim (hne rfl)
        | cons first tail =>
          cases hr : decodeVecU8Items fuel ((first :: tail).drop consumed) with
          | error err => simpa [decodeVecU8Items, hc, hr, Except.bind, Bind.bind] using he
          | ok vals => simp [decodeVecU8Items, hc, hr, Except.bind, Bind.bind] at he
      have hp := nestedVec_child_progress bytes value consumed hc
      have hvsize := nestedVec_child_size bytes value consumed hc
      have htail : bytes.drop consumed ≠ [] := by intro hz; simp [hz, decodeVecU8Items] at ht
      have hremaining : bytes.length - consumed ≠ 0 := by
        intro hz
        exact htail (List.length_eq_zero_iff.mp (by simpa only [List.length_drop] using hz))
      have hs := nestedVec_child_step hAlloc h.γ h n sInit s0 bytes value consumed hc children
        p data h.tp h.brkStart (tierCVecCapacity 4 0 children.length) b ivs hfit (by omega)
        hcapbounds.1 hcap (by omega) hb hpc hrun hsp hfp hx20 hcl
      dsimp only at hs
      rw [nestedVecNextCapacity_reviewed, nestedVecNextBudget_push] at hs
      simp only [hremaining, ↓reduceIte] at hs
      have hs' := SepWP.mono (heapVecU8_with_steps hs) (fun _ _ _ _ hp => hp)
        (oom' := fun sf => ⌜NestedVecLoopOom s0 sf⌝)
        (fun sf Q _ he => by
          simp only [satisfies_pure_sepConj] at he ⊢
          refine ⟨?_, he.2⟩
          rcases he.1 with he | he
          · rcases he with ⟨request, peak, _, he⟩; exact ⟨request, peak, he⟩
          · exact ⟨_, _, he⟩)
      apply MultiPlacedLib.seq_codeLoaded (mid := nestedPl13.base + 396#64) hcl
      refine heapVecU8_seq_frame hs' ?_
      intro sm Q hpcm hrunm hm
      rcases hm with ⟨hsteps, _, hstablem, data', childData, _hzero, hQ⟩
      let a : TierCAllocation := ⟨childData, tierCVecCapacity 8 0 value.length⟩
      let next := nestedVecPushBudget (tierCVecCapacity 4 0 children.length) children.length
        (nestedChildRunBudget 0 [] value b)
      have hspm := hstablem.1
      apply SepWP.weaken_pre (sepConj_mono_left hQ)
      wp_conv_pre =>
        unfold MallocngPostEnv
        simp only [sepExists_sepConj_left, sepExists_sepConj_right]
      apply SepWP.exists_elim
      intro ivsm
      refine SepWP.weaken_pre (P' := ⌜MallocngNoOrphanMappings ivs ivsm s0.mem sm.mem⌝ ∗
        (((nestedVecLoopLocals sm.sp (p + BitVec.ofNat 64 consumed) data'
          (tierCVecCapacity 4 0 (children ++ [(value, a)]).length) (children ++ [(value, a)]).length
          (bytes.drop consumed).length ∗ memRegion (sm.sp + 48#64) 32 ∗
          inputBytes (p + BitVec.ofNat 64 consumed) (bytes.drop consumed) ∗
          nestedDecodedChildren h.iface h.γ data' (children ++ [(value, a)]) ∗
          nestedDecodedOuter h.iface h.γ data' (tierCVecCapacity 4 0 (children ++ [(value, a)]).length)
            (children ++ [(value, a)]).length ∗ memRegion (sm.sp - 224#64) 224 ∗
          stackFrameAt (sm.sp - 224#64) mallocngStackBytes ∗
          MallocngEnv h.iface h.γ (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement
            (tierCAllocatorPlacement nestedMpl))) h.tp h.brkStart next ivsm sm) ∗
          memRegion sm.sp 8 ∗ memRegion out 40 ∗ nestedVecSaved sm.sp entry ∗
          pointsToBytesRO (nestedMpl.ρ nestedErrorTableSym) alloyRlpTierCHeapPlacedData5) ∗
          inputBytes p (bytes.take consumed))) ?_ ?_
      · rw [nestedVec_input_split p bytes consumed hp.2, hspm]
        simp only [List.length_append, List.length_singleton, List.length_drop]
        unfold next a
        sep_entail
      · apply SepWP.pure_elim
        intro hno
        apply SepWP.done hpcm hrunm
        intro hclm
        have hnewmeta : ∀ child ∈ children ++ [(value, a)],
            child.2.capacity = tierCVecCapacity 8 0 child.1.length := by
          intro child hm
          rcases List.mem_append.mp hm with hm | hm
          · exact hmeta child hm
          · have he := List.mem_singleton.mp hm; subst child; rfl
        have hnewchildren : ∀ child ∈ children ++ [(value, a)], child.2.capacity < 2^64 := by
          intro child hm
          rcases List.mem_append.mp hm with hm | hm
          · exact hchildren child hm
          · have he := List.mem_singleton.mp hm; subst child
            have hh := tierCVecCapacity_fresh_bounds 8 (by decide) value.length
            dsimp only [a]
            omega
        have hnewbudget := nestedVec_budget_step h n (children.map Prod.fst) value b hbudget (by
          simp only [List.length_map]; omega)
        have hnewin : (p + BitVec.ofNat 64 consumed).toNat + (bytes.drop consumed).length ≤ 2^64 := by
          have hrempos := List.length_pos_iff.mpr htail
          simp only [List.length_drop] at hrempos ⊢
          have hsum : p.toNat + consumed < 2^64 := by omega
          have hadd : (p + BitVec.ofNat 64 consumed).toNat = p.toNat + consumed := by bv_arith
          rw [hadd]
          omega
        have hnew := ih (bytes.drop consumed) ht (by simp only [List.length_drop]; omega)
          sm (children ++ [(value, a)]) (p + BitVec.ofNat 64 consumed) data' next ivsm hnewmeta hnewchildren
          (by simpa only [List.map_append, List.map_cons, List.map_nil, List.length_map] using hnewbudget)
          (by simp only [List.length_append, List.length_singleton, List.map_append,
              List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, Nat.add_zero,
              List.length_drop]; omega)
          (by simp only [List.length_drop]; omega) hnewin hpcm hrunm
          (by simpa only [State.spAligned, hspm] using hsp)
          (by unfold nestedVecLoopStable at hstablem; simp_all)
          (by unfold nestedVecLoopStable at hstablem; simp_all)
          (by unfold nestedVecLoopStable at hstablem; simp_all)
          (by unfold nestedVecLoopStable at hstablem; simp_all)
          (by unfold nestedVecLoopStable at hstablem; simp_all)
          (by unfold nestedVecLoopStable at hstablem; simp_all) hclm
        refine SepWP.mono (SepWP.weaken_pre (by sep_entail)
          (heapVecU8_frame hnew (F := inputBytes p (bytes.take consumed)))) ?_ ?_
        · intro sf R hpcf hrunf hf
          rcases hf with ⟨R', ⟨h0f, hspf, hcsf, hprocf, budget, hbudgetf, hR'⟩, hR⟩
          have hproc : MallocngProcPreserved s0 sf := by unfold nestedVecLoopStable MallocngProcPreserved at *; simp_all
          refine ⟨h0f, by simpa only [hspm] using hspf, hcsf, hproc, budget, hbudgetf, Entails.trans hR ?_⟩
          apply Entails.trans (sepConj_mono_left hR')
          have henv := heapVecU8_postEnv_trans h.iface h.γ
            (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl)))
            h.tp h.brkStart budget ivs ivsm s0 sm sf hno
          rw [hspm]
          apply Entails.trans (Q :=
            (inputBytes p bytes ∗ memRegion s0.sp 160 ∗ memRegion (s0.sp - 224#64) 224 ∗
              stackFrameAt (s0.sp - 224#64) mallocngStackBytes ∗
              pointsToBytes out ((heapRecord 0 0 { error := e.code }).map UInt8.toBitVec) ∗
              pointsToBytesRO (nestedMpl.ρ nestedErrorTableSym) alloyRlpTierCHeapPlacedData5) ∗
              MallocngPostEnv h.iface h.γ (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement
                (tierCAllocatorPlacement nestedMpl))) h.tp h.brkStart budget ivsm sm sf) ?_ ?_
          · rw [nestedVec_input_split p bytes consumed hp.2]
            sep_entail
          · exact Entails.trans (sepConj_mono_right henv) (by sep_entail)
        · intro sf R _ he
          simp only [satisfies_pure_sepConj] at he ⊢
          exact ⟨nestedVecLoopOom_prefix
            (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _) rfl hsteps he.1, he.2⟩

end CaseStudies.AlloyRlp.Proofs
