module

public import CaseStudies.AlloyRlp.Proofs.DecodeAppendOwnedGrow

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Every successful child in a full vector executes the actual decoder,
growth call and pending-value push. Existing values and all spare ownership
survive first allocation and repeated reallocation alike. -/
theorem appendCore_full_child [RlpTierCHeapPlaced] (ctx : HeapContext)
    (hAlloc : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl → AllocatorContract VerifiedLibraries.Mallocng.Proofs.mallocngIface (appendAllocatorHeapPlacement mpl))
    (s0 : State) (bytes payload : List UInt8) (value consumed : Nat)
    (p vec oldData : BitVec 64) (capacity : Nat) (b : MallocngBudget)
    (ivs : List (BitVec 64 × Nat)) (hd : decodeU64 bytes = .ok (value, consumed))
    (hcap : capacity < 2^59) (hreq : 8 * max (2 * capacity) 4 ≤ MallocngMaxAllocSize)
    (hb : bytes.length < 2^64) (hpc : s0.pc = tchPl0.base + 340#64)
    (hrun : s0.status = .Running) (hsp : s0.spAligned = true)
    (hx2 : s0.readReg64 .x2 = vec) (hx21 : s0.readReg64 .x21 = vec)
    (hx8 : s0.readReg64 .x8 = BitVec.ofNat 64 bytes.length)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded tchMpl s0.mem) :
    let h := {ctx with iface := VerifiedLibraries.Mallocng.Proofs.mallocngIface}
    let A := mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (appendAllocatorHeapPlacement tchMpl))
    let newCapacity := max (2 * capacity) 4
    SepWP (tchPC0.rebase tchPl0.base (fun _ => none))
      (tchPl0.base + (if (bytes.drop consumed).length = 0 then 708#64 else 340#64)) s0
      (tierCOwnedVec h oldData 8 8 capacity capacity payload ∗
        appendRawVec vec oldData capacity capacity ∗
        ((s0.sp + 8#64) ↦₆₄ p) ∗ ((s0.sp + 16#64) ↦₆₄ BitVec.ofNat 64 bytes.length) ∗ inputBytes p bytes ∗
        memRegion (s0.sp - 64#64) 64 ∗ memRegion (s0.sp - 112#64) 48 ∗
        MallocngEnv h.iface h.γ A h.tp h.brkStart b ivs s0 ∗
        stackFrameAt (s0.sp - 112#64) mallocngStackBytes)
      (fun sf Q => sf.readReg64 .x8 = BitVec.ofNat 64 (bytes.drop consumed).length ∧
        appendChildReturnStable s0 sf ∧ sf.readReg64 .x2 = vec ∧
        sf.readReg64 .x19 = s0.readReg64 .x19 ∧ sf.readReg64 .x21 = vec ∧
        ∃ data : BitVec 64,
          MallocngCallAccounting 16 (MallocngStepBound (appendGrowthRequest capacity) b.peakCount) s0 sf ∧
          (Q ⊢ appendRawVec vec data newCapacity (capacity + 1) ∗
            tierCOwnedVec h data 8 8 (capacity + 1) newCapacity (payload ++ wordLE value) ∗
            ((s0.sp + 8#64) ↦₆₄ (p + BitVec.ofNat 64 consumed)) ∗
            ((s0.sp + 16#64) ↦₆₄ BitVec.ofNat 64 (bytes.drop consumed).length) ∗ inputBytes p bytes ∗
            memRegion (s0.sp - 64#64) 64 ∗ memRegion (s0.sp - 112#64) 48 ∗
            MallocngPostEnv h.iface h.γ A h.tp h.brkStart (appendGrowthBudget capacity payload b) ivs s0 sf ∗
            stackFrameAt (s0.sp - 112#64) mallocngStackBytes))
      (fun sf => ⌜AppendGrowthOom tchMpl (appendGrowthRequest capacity) b.peakCount s0 sf⌝) := by
  dsimp only
  let h := {ctx with iface := VerifiedLibraries.Mallocng.Proofs.mallocngIface}
  apply MultiPlacedLib.seq_codeLoaded (mid := tchPl0.base + 504#64) hcl
  have hp := heapVecU8_sepPost_with_steps
    (appendCore_child_to_grow_preserved s0 bytes value consumed p vec oldData capacity hd (by omega)
      hb hpc hrun hsp hx2 hx8)
  refine SepWP.bind_sepPost (SepWP.mono hp (fun _ _ _ _ hp => hp) (by wp_close_oom_default))
    (F := tierCOwnedVec h oldData 8 8 capacity capacity payload ∗
      memRegion (s0.sp - 64#64) 64 ∗ memRegion (s0.sp - 112#64) 48 ∗
      MallocngEnv h.iface h.γ
        (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (appendAllocatorHeapPlacement tchMpl)))
        h.tp h.brkStart b ivs s0 ∗ stackFrameAt (s0.sp - 112#64) mallocngStackBytes)
    (by sep_entail) ?_
  intro sm hpcm hrunm hm
  rcases hm with ⟨hsteps, hnsp, h22m, h20m, hstable⟩
  have hspm : sm.sp = s0.sp := hstable.1
  have h2m := hstable.2.2.2.1.trans hx2
  have h21m := hstable.2.2.2.2.2.1.trans hx21
  have hprocm : MallocngProcPreserved s0 sm := (appendItemStable_to_return hstable).2.2.2.2.2.2.2.2
  apply SepWP.done hpcm hrunm
  intro hclm
  have hspmAligned : sm.spAligned = true := by simpa only [State.spAligned, hspm] using hsp
  have hg := appendCore_owned_grow ctx hAlloc sm vec oldData capacity payload b ivs hcap hreq
    hpcm hrunm hspmAligned h2m h21m hclm
  dsimp only at hg
  have hpush := appendCore_grow_push h sm vec (p + BitVec.ofNat 64 consumed)
    (max (2 * capacity) 4) capacity (bytes.drop consumed).length value
    (MallocngStepBound (appendGrowthRequest capacity) b.peakCount) payload
    (appendGrowthBudget capacity payload b) ivs _ _ (by omega)
    (by simp only [List.length_drop]; omega) hspmAligned h22m h20m hclm hg
  refine SepWP.weaken_pre ?_ (heapVecU8_seq_frame (F := inputBytes p bytes)
    (SepWP.mono hpush (fun _ _ _ _ hp => hp) ?_) ?_)
  · rw [← heapVecU8_env_prefix h.iface h.γ _ h.tp h.brkStart b ivs s0 sm hprocm hnsp.2.2.1]
    simp only [hspm]
    sep_entail
  · intro sf Q hs ho
    simp only [satisfies_pure_sepConj] at ho ⊢
    exact ⟨appendGrowthOom_prefix appendCore0_noHooks rfl hsteps ho.1, ho.2⟩
  · intro sf Q hpcf hrunf hf
    apply SepWP.done hpcf hrunf
    rcases hf with ⟨h8f, hret, h2f, h19f, h21f, data, hac, hQ⟩
    refine ⟨h8f, appendChildReturnStable_trans (appendItemStable_to_return hstable) hret,
      h2f, h19f.trans hstable.2.2.2.2.1, h21f, data,
      heapVecU8_callAccounting_prefix hprocm hnsp.2.1 hac, ?_⟩
    rw [heapVecU8_postEnv_prefix h.iface h.γ _ h.tp h.brkStart
      (appendGrowthBudget capacity payload b) ivs s0 sm sf hnsp.2.1] at hQ
    apply Entails.trans (sepConj_mono_left hQ)
    simp only [hspm]
    sep_entail

end CaseStudies.AlloyRlp.Proofs
