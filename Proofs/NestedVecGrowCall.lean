module

public import CaseStudies.AlloyRlp.Proofs.NestedVecAllocatorGrowAll
public import CaseStudies.AlloyRlp.Proofs.NestedVecHeader

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

@[simp, arm64_norm, wp_norm] theorem nestedVec_grow_call_address [RlpTierCHeapPlaced] :
    nestedPl13.base + 444#64 +
      (nestedPl13.ρ "<alloc::raw_vec::RawVec<alloc::vec::Vec<u8>>>::grow_one" -
        nestedPl13.base - 444#64) = nestedPl45.base := by
  have hl : lookupBlockSym "<alloc::raw_vec::RawVec<alloc::vec::Vec<u8>>>::grow_one"
      alloyRlpTierCHeapMultiLib.blocks = some (45, 0) := by decide
  have ha : nestedPl13.ρ "<alloc::raw_vec::RawVec<alloc::vec::Vec<u8>>>::grow_one" = nestedPl45.base := by
    simp [nestedPl13, nestedPl45, MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, hl]
  rw [ha]
  bv_arith

/-- The decoder's actual ADD/BL pair passes its RawVec at sp+8 to grow_one. -/
theorem nestedVec_grow_call [RlpTierCHeapPlaced] (s0 : State)
    (hpc : s0.pc = nestedPl13.base + 440#64) (hrun : s0.status = .Running) :
    SepWP (nestedPC13.rebase nestedPl13.base (fun _ => none)) nestedPl45.base s0 emp
      (sepPost (fun sf => sf = (((s0.writeReg64 .x0 (s0.sp + 8#64)).writeReg64 .lr
        (nestedPl13.base + 448#64)).setPC nestedPl45.base)) emp) := by
  wp_steps
  wp_done

/-- Every actual outer growth call inside the nested decoder: ADD/BL,
first malloc or repeated realloc, both growth frames, RawVec rewrite, and
return to +448. Exact initialized descriptor bytes survive, and the child
allocation tokens may remain in the separating frame throughout. -/
theorem nestedVec_grow_call_all_resources [RlpTierCHeapPlaced] {J : MallocngIface}
    (hAlloc : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl → AllocatorContract J (tierCAllocatorPlacement mpl)) (γ : GhostName)
    (h : HeapContext) (n : Nat) (sInit s0 : State)
    (oldData tp brkStart : BitVec 64) (capacity : Nat) (bytes : List (BitVec 8))
    (b : MallocngBudget) (ivs : List (BitVec 64 × Nat))
    (hfit : TierCHeapResourcesFit h n sInit) (hcount : capacity ≤ n)
    (hlen : bytes.length ≤ 24 * capacity)
    (hpc : s0.pc = nestedPl13.base + 440#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem) :
    let A := mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
    let newCapacity := max (2 * capacity) 4
    SepWP (nestedPC13.rebase nestedPl13.base (fun _ => none)) (nestedPl13.base + 448#64) s0
      (((s0.sp + 8#64) ↦₆₄ BitVec.ofNat 64 capacity) ∗ ((s0.sp + 16#64) ↦₆₄ oldData) ∗
        memRegion (s0.sp - 64#64) 64 ∗ memRegion (s0.sp - 112#64) 48 ∗
        nestedOuterGrowOld J γ oldData capacity bytes ∗
        MallocngEnv J γ A tp brkStart b ivs s0 ∗
        stackFrameAt (s0.sp - 112#64) mallocngStackBytes)
      (fun sf Q => sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧
        sf.readReg64 .lr = nestedPl13.base + 448#64 ∧ MallocngProcPreserved s0 sf ∧
        ∃ data : BitVec 64, data ≠ 0#64 ∧ 16 ∣ data.toNat ∧ data.toNat + 24 * newCapacity < 2^64 ∧
          MallocngCallAccounting 16
            (MallocngStepBound (nestedOuterGrowRequest capacity) b.peakCount) s0 sf ∧
          (Q ⊢ ((s0.sp + 8#64) ↦₆₄ BitVec.ofNat 64 newCapacity) ∗ ((s0.sp + 16#64) ↦₆₄ data) ∗
            memRegion (s0.sp - 64#64) 64 ∗ memRegion (s0.sp - 112#64) 48 ∗
            (MallocngInitBlock J γ).interp data (24 * newCapacity, bytes) ∗
            MallocngPostEnv J γ A tp brkStart (nestedOuterGrowBudget capacity bytes b) ivs s0 sf ∗
            stackFrameAt (s0.sp - 112#64) mallocngStackBytes))
      (fun sf => ⌜TierCAllocatorResourceOom J γ tp brkStart b ivs
        (if capacity = 0 then none else some (oldData, 24 * capacity, bytes))
        (nestedOuterGrowRequest capacity) s0 sf⌝) := by
  dsimp only
  have hp := nestedVec_grow_call s0 hpc hrun
  apply MultiPlacedLib.seq_codeLoaded (mid := nestedPl45.base) hcl
  refine SepWP.bind_sepPost (SepWP.mono (heapVecU8_sepPost_with_steps hp)
    (fun _ _ _ _ hx => hx))
    (F := ((s0.sp + 8#64) ↦₆₄ BitVec.ofNat 64 capacity) ∗ ((s0.sp + 16#64) ↦₆₄ oldData) ∗
      memRegion (s0.sp - 64#64) 64 ∗ memRegion (s0.sp - 112#64) 48 ∗
      nestedOuterGrowOld J γ oldData capacity bytes ∗
      MallocngEnv J γ (mallocngAddrsOfPlacement
        (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))) tp brkStart b ivs s0 ∗
      stackFrameAt (s0.sp - 112#64) mallocngStackBytes) (by sep_entail) ?_
  intro sc hpcc hrunc hc
  rcases hc with ⟨hsteps, hc⟩
  subst sc
  let callState := (((s0.writeReg64 .x0 (s0.sp + 8#64)).writeReg64 .lr
    (nestedPl13.base + 448#64)).setPC nestedPl45.base)
  have hspc : callState.sp = s0.sp := rfl
  have hprocc : MallocngProcPreserved s0 callState := by simp [callState, MallocngProcPreserved]
  apply SepWP.done hpcc hrunc
  intro hclc
  apply MultiPlacedLib.sepWP_of_other_block (j := 45) (by decide) hclc
  have hg := nestedOuter_grow_all_resources hAlloc γ h n sInit callState (s0.sp + 8#64) oldData tp brkStart
    capacity bytes b ivs hfit hcount hlen hpcc hrunc hsp rfl hclc
  dsimp only at hg
  have ha : s0.sp + 8#64 + 8#64 = s0.sp + 16#64 := by bv_arith
  change SepWP _ _ callState _ _ _
  refine SepWP.mono (SepWP.weaken_pre ?_ hg) ?_ ?_
  · change _ ⊢ _
    rw [← heapVecU8_env_prefix J γ _ tp brkStart b ivs s0 callState hprocc rfl]
    rw [hspc, ha]
    sep_entail
  · intro sf Q hpcf hrunf hf
    rcases hf with ⟨hspf, hcsf, hlrf, hprocf, data, hdata, halign, hwrap, hacc, hQ⟩
    have hproc : MallocngProcPreserved s0 sf := by unfold MallocngProcPreserved at *; simp_all
    refine ⟨hspf, ?_, hlrf, hproc, data, hdata, halign, hwrap,
      heapVecU8_callAccounting_prefix hprocc rfl hacc, ?_⟩
    · simpa [callState, CalleeSavedPreserved] using hcsf
    · rw [heapVecU8_postEnv_prefix J γ _ tp brkStart (nestedOuterGrowBudget capacity bytes b)
        ivs s0 callState sf rfl] at hQ
      simpa only [hspc, ha] using hQ
  · intro sf R hs ho
    simp only [satisfies_pure_sepConj] at ho ⊢
    exact ⟨tierCAllocatorResourceOom_prefix
      (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _) rfl hsteps ho.1, ho.2⟩

/-- Existing outcome follows by forgetting the exact entry-resource witness. -/
theorem nestedVec_grow_call_all [RlpTierCHeapPlaced] {J : MallocngIface}
    (hAlloc : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl → AllocatorContract J (tierCAllocatorPlacement mpl)) (γ : GhostName)
    (h : HeapContext) (n : Nat) (sInit s0 : State)
    (oldData tp brkStart : BitVec 64) (capacity : Nat) (bytes : List (BitVec 8))
    (b : MallocngBudget) (ivs : List (BitVec 64 × Nat))
    (hfit : TierCHeapResourcesFit h n sInit) (hcount : capacity ≤ n)
    (hlen : bytes.length ≤ 24 * capacity)
    (hpc : s0.pc = nestedPl13.base + 440#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem) :
    let A := mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
    let newCapacity := max (2 * capacity) 4
    SepWP (nestedPC13.rebase nestedPl13.base (fun _ => none)) (nestedPl13.base + 448#64) s0
      (((s0.sp + 8#64) ↦₆₄ BitVec.ofNat 64 capacity) ∗ ((s0.sp + 16#64) ↦₆₄ oldData) ∗
        memRegion (s0.sp - 64#64) 64 ∗ memRegion (s0.sp - 112#64) 48 ∗
        nestedOuterGrowOld J γ oldData capacity bytes ∗
        MallocngEnv J γ A tp brkStart b ivs s0 ∗
        stackFrameAt (s0.sp - 112#64) mallocngStackBytes)
      (fun sf Q => sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧
        sf.readReg64 .lr = nestedPl13.base + 448#64 ∧ MallocngProcPreserved s0 sf ∧
        ∃ data : BitVec 64, data ≠ 0#64 ∧ 16 ∣ data.toNat ∧ data.toNat + 24 * newCapacity < 2^64 ∧
          MallocngCallAccounting 16
            (MallocngStepBound (nestedOuterGrowRequest capacity) b.peakCount) s0 sf ∧
          (Q ⊢ ((s0.sp + 8#64) ↦₆₄ BitVec.ofNat 64 newCapacity) ∗ ((s0.sp + 16#64) ↦₆₄ data) ∗
            memRegion (s0.sp - 64#64) 64 ∗ memRegion (s0.sp - 112#64) 48 ∗
            (MallocngInitBlock J γ).interp data (24 * newCapacity, bytes) ∗
            MallocngPostEnv J γ A tp brkStart (nestedOuterGrowBudget capacity bytes b) ivs s0 sf ∗
            stackFrameAt (s0.sp - 112#64) mallocngStackBytes))
      (fun sf => ⌜NestedOuterGrowthOom (nestedOuterGrowRequest capacity) b.peakCount s0 sf⌝) := by
  dsimp only
  refine SepWP.mono (nestedVec_grow_call_all_resources hAlloc γ h n sInit s0 oldData tp brkStart capacity bytes b ivs hfit hcount hlen hpc hrun hsp hcl)
    (fun _ _ _ _ hp => hp) ?_
  intro sf R hs hm
  simp only [satisfies_pure_sepConj] at hm ⊢
  exact ⟨tierCAllocatorResourceOom_growth hm.1, hm.2⟩

end CaseStudies.AlloyRlp.Proofs
