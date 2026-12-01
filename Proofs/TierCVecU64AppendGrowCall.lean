module

public import CaseStudies.AlloyRlp.Proofs.TierCVecU64AllocatorGrowAll
public import CaseStudies.AlloyRlp.Proofs.TierCVecU64AppendPlaced

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

@[simp, arm64_norm, wp_norm] theorem tierCVecU64_append_grow_call_address [RlpTierCHeapPlaced] :
    nestedPl0.base + 512#64 +
      (nestedPl0.ρ "<alloc::raw_vec::RawVec<u64>>::grow_one" -
        nestedPl0.base - 512#64) = nestedPl7.base := by
  have hl : lookupBlockSym "<alloc::raw_vec::RawVec<u64>>::grow_one"
      alloyRlpTierCHeapMultiLib.blocks = some (7, 0) := by decide
  have ha : nestedPl0.ρ "<alloc::raw_vec::RawVec<u64>>::grow_one" = nestedPl7.base := by
    simp [nestedPl0, nestedPl7, MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, hl]
  rw [ha]
  bv_arith

/-- The actual MOV/MOV/BL sequence saves the Result pointer in x23 and
passes the external RawVec from x2 to grow_one. -/
theorem tierCVecU64_append_grow_call [RlpTierCHeapPlaced] (s0 : State) (vec : BitVec 64)
    (hx2 : s0.readReg64 .x2 = vec)
    (hpc : s0.pc = nestedPl0.base + 504#64) (hrun : s0.status = .Running) :
    SepWP (nestedPC0.rebase nestedPl0.base (fun _ => none)) nestedPl7.base s0 emp
      (sepPost (fun sf => sf = ((((s0.writeReg64 .x23 (s0.readReg64 .x0)).writeReg64 .x0 vec).writeReg64 .lr
        (nestedPl0.base + 516#64)).setPC nestedPl7.base)) emp) := by
  simp only [Reg.x2] at hx2
  wp_steps
  wp_done

/-- Actual decode_append growth: save Result, pass RawVec, call the real
width-eight grow_one, and return to +516 with exact initialized bytes,
allocation token, budget and no-orphan post. -/
theorem tierCVecU64_append_grow_call_all_resources [RlpTierCHeapPlaced] {J : MallocngIface}
    (hAlloc : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl → AllocatorContract J (tierCAllocatorPlacement mpl)) (γ : GhostName)
    (h : HeapContext) (n : Nat) (sInit s0 : State)
    (vec oldData tp brkStart : BitVec 64) (capacity : Nat) (bytes : List (BitVec 8))
    (b : MallocngBudget) (ivs : List (BitVec 64 × Nat))
    (hfit : TierCFundingResourcesFit h (tierCU64DecodeFundingProfile n) sInit) (hcount : capacity ≤ n)
    (hlen : bytes.length ≤ 8 * capacity)
    (hpc : s0.pc = nestedPl0.base + 504#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx2 : s0.readReg64 .x2 = vec)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem) :
    let A := mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
    let newCapacity := max (2 * capacity) 4
    SepWP (nestedPC0.rebase nestedPl0.base (fun _ => none)) (nestedPl0.base + 516#64) s0
      ((vec ↦₆₄ BitVec.ofNat 64 capacity) ∗ ((vec + 8#64) ↦₆₄ oldData) ∗
        memRegion (s0.sp - 64#64) 64 ∗ memRegion (s0.sp - 112#64) 48 ∗
        tierCU64GrowOld J γ oldData capacity bytes ∗
        MallocngEnv J γ A tp brkStart b ivs s0 ∗
        stackFrameAt (s0.sp - 112#64) mallocngStackBytes)
      (fun sf Q => sf.sp = s0.sp ∧ CalleeSavedPreserved
        ((((s0.writeReg64 .x23 (s0.readReg64 .x0)).writeReg64 .x0 vec).writeReg64 .lr
          (nestedPl0.base + 516#64)).setPC nestedPl7.base) sf ∧
        sf.readReg64 .lr = nestedPl0.base + 516#64 ∧ MallocngProcPreserved s0 sf ∧
        ∃ data : BitVec 64, data ≠ 0#64 ∧ 16 ∣ data.toNat ∧ data.toNat + 8 * newCapacity < 2^64 ∧
          MallocngCallAccounting 16
            (MallocngStepBound (tierCU64GrowRequest capacity) b.peakCount) s0 sf ∧
          (Q ⊢ (vec ↦₆₄ BitVec.ofNat 64 newCapacity) ∗ ((vec + 8#64) ↦₆₄ data) ∗
            memRegion (s0.sp - 64#64) 64 ∗ memRegion (s0.sp - 112#64) 48 ∗
            (MallocngInitBlock J γ).interp data (8 * newCapacity, bytes) ∗
            MallocngPostEnv J γ A tp brkStart (tierCU64GrowBudget capacity bytes b) ivs s0 sf ∗
            stackFrameAt (s0.sp - 112#64) mallocngStackBytes))
      (fun sf => ⌜TierCAllocatorResourceOom J γ tp brkStart b ivs
        (if capacity = 0 then none else some (oldData, 8 * capacity, bytes))
        (tierCU64GrowRequest capacity) s0 sf⌝) := by
  dsimp only
  have hp := tierCVecU64_append_grow_call s0 vec hx2 hpc hrun
  apply MultiPlacedLib.seq_codeLoaded (mid := nestedPl7.base) hcl
  refine SepWP.bind_sepPost (SepWP.mono (heapVecU8_sepPost_with_steps hp)
    (fun _ _ _ _ hx => hx))
    (F := (vec ↦₆₄ BitVec.ofNat 64 capacity) ∗ ((vec + 8#64) ↦₆₄ oldData) ∗
      memRegion (s0.sp - 64#64) 64 ∗ memRegion (s0.sp - 112#64) 48 ∗
      tierCU64GrowOld J γ oldData capacity bytes ∗
      MallocngEnv J γ (mallocngAddrsOfPlacement
        (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))) tp brkStart b ivs s0 ∗
      stackFrameAt (s0.sp - 112#64) mallocngStackBytes) (by sep_entail) ?_
  intro sc hpcc hrunc hc
  rcases hc with ⟨hsteps, hc⟩
  subst sc
  let callState := ((((s0.writeReg64 .x23 (s0.readReg64 .x0)).writeReg64 .x0 vec).writeReg64 .lr
    (nestedPl0.base + 516#64)).setPC nestedPl7.base)
  have hspc : callState.sp = s0.sp := rfl
  have hprocc : MallocngProcPreserved s0 callState := by simp [callState, MallocngProcPreserved]
  apply SepWP.done hpcc hrunc
  intro hclc
  apply MultiPlacedLib.sepWP_of_other_block (j := 7) (by decide) hclc
  have hg := tierCVecU64_grow_all_resources hAlloc γ h n sInit callState vec oldData tp brkStart
    capacity bytes b ivs hfit hcount hlen hpcc hrunc hsp rfl hclc
  dsimp only at hg
  change SepWP _ _ callState _ _ _
  refine SepWP.mono (SepWP.weaken_pre ?_ hg) ?_ ?_
  · change _ ⊢ _
    rw [← heapVecU8_env_prefix J γ _ tp brkStart b ivs s0 callState hprocc rfl]
    rw [hspc]
    sep_entail
  · intro sf Q hpcf hrunf hf
    rcases hf with ⟨hspf, hcsf, hlrf, hprocf, data, hdata, halign, hwrap, hacc, hQ⟩
    have hproc : MallocngProcPreserved s0 sf := by unfold MallocngProcPreserved at *; simp_all
    refine ⟨hspf, ?_, hlrf, hproc, data, hdata, halign, hwrap,
      heapVecU8_callAccounting_prefix hprocc rfl hacc, ?_⟩
    · exact hcsf
    · rw [heapVecU8_postEnv_prefix J γ _ tp brkStart (tierCU64GrowBudget capacity bytes b)
        ivs s0 callState sf rfl] at hQ
      simpa only [hspc] using hQ
  · intro sf R hs ho
    simp only [satisfies_pure_sepConj] at ho ⊢
    exact ⟨tierCAllocatorResourceOom_prefix
      (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _) rfl hsteps ho.1, ho.2⟩

/-- Existing outcome follows by forgetting the exact entry-resource witness. -/
theorem tierCVecU64_append_grow_call_all [RlpTierCHeapPlaced] {J : MallocngIface}
    (hAlloc : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl → AllocatorContract J (tierCAllocatorPlacement mpl)) (γ : GhostName)
    (h : HeapContext) (n : Nat) (sInit s0 : State)
    (vec oldData tp brkStart : BitVec 64) (capacity : Nat) (bytes : List (BitVec 8))
    (b : MallocngBudget) (ivs : List (BitVec 64 × Nat))
    (hfit : TierCFundingResourcesFit h (tierCU64DecodeFundingProfile n) sInit) (hcount : capacity ≤ n)
    (hlen : bytes.length ≤ 8 * capacity)
    (hpc : s0.pc = nestedPl0.base + 504#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx2 : s0.readReg64 .x2 = vec)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem) :
    let A := mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
    let newCapacity := max (2 * capacity) 4
    SepWP (nestedPC0.rebase nestedPl0.base (fun _ => none)) (nestedPl0.base + 516#64) s0
      ((vec ↦₆₄ BitVec.ofNat 64 capacity) ∗ ((vec + 8#64) ↦₆₄ oldData) ∗
        memRegion (s0.sp - 64#64) 64 ∗ memRegion (s0.sp - 112#64) 48 ∗
        tierCU64GrowOld J γ oldData capacity bytes ∗
        MallocngEnv J γ A tp brkStart b ivs s0 ∗
        stackFrameAt (s0.sp - 112#64) mallocngStackBytes)
      (fun sf Q => sf.sp = s0.sp ∧ CalleeSavedPreserved
        ((((s0.writeReg64 .x23 (s0.readReg64 .x0)).writeReg64 .x0 vec).writeReg64 .lr
          (nestedPl0.base + 516#64)).setPC nestedPl7.base) sf ∧
        sf.readReg64 .lr = nestedPl0.base + 516#64 ∧ MallocngProcPreserved s0 sf ∧
        ∃ data : BitVec 64, data ≠ 0#64 ∧ 16 ∣ data.toNat ∧ data.toNat + 8 * newCapacity < 2^64 ∧
          MallocngCallAccounting 16
            (MallocngStepBound (tierCU64GrowRequest capacity) b.peakCount) s0 sf ∧
          (Q ⊢ (vec ↦₆₄ BitVec.ofNat 64 newCapacity) ∗ ((vec + 8#64) ↦₆₄ data) ∗
            memRegion (s0.sp - 64#64) 64 ∗ memRegion (s0.sp - 112#64) 48 ∗
            (MallocngInitBlock J γ).interp data (8 * newCapacity, bytes) ∗
            MallocngPostEnv J γ A tp brkStart (tierCU64GrowBudget capacity bytes b) ivs s0 sf ∗
            stackFrameAt (s0.sp - 112#64) mallocngStackBytes))
      (fun sf => ⌜NestedOuterGrowthOom (tierCU64GrowRequest capacity) b.peakCount s0 sf⌝) := by
  dsimp only
  refine SepWP.mono (tierCVecU64_append_grow_call_all_resources hAlloc γ h n sInit s0 vec oldData tp brkStart capacity bytes b ivs hfit hcount hlen hpc hrun hsp hx2 hcl)
    (fun _ _ _ _ hp => hp) ?_
  intro sf R hs hm
  simp only [satisfies_pure_sepConj] at hm ⊢
  exact ⟨tierCAllocatorResourceOom_growth hm.1, hm.2⟩

end CaseStudies.AlloyRlp.Proofs
