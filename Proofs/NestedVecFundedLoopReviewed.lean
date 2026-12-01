module

public import CaseStudies.AlloyRlp.Proofs.NestedVecFundedLoopPost
public import CaseStudies.AlloyRlp.Proofs.NestedVecOutputReviewed

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- From the actual fresh outer-loop entry to the exact reviewed nested
success output and RET. All numeric, ownership and global budget obligations
are consequences of original reviewed resources and the independent parser. -/
theorem nestedVec_loop_reviewed_success_funded [RlpTierCHeapPlaced] (h : HeapContext)
    (n : Nat) (sInit entry s0 : State)
    (fuel : Nat) (bytes : List UInt8) (values : List (List UInt8))
    (ho : decodeVecU8Items fuel bytes = .ok values)
    (p out : BitVec 64) (total suffix : Nat)
    (hfit : TierCNestedDecodeResourcesFit h n sInit) (hne : bytes ≠ []) (hsize : bytes.length ≤ n)
    (hb : bytes.length < 2^64) (hcount : suffix ≤ total)
    (hpc : s0.pc = nestedPl13.base + 396#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hfp : s0.readReg64 .fp = s0.sp + 80#64)
    (hx19 : s0.readReg64 .x19 = out) (hx20 : s0.readReg64 .x20 = 24#64)
    (hx21 : s0.readReg64 .x21 = BitVec.ofNat 64 total)
    (hx22 : s0.readReg64 .x22 = BitVec.ofNat 64 suffix)
    (hx27 : s0.readReg64 .x27 = entry.readReg64 .x27)
    (hx28 : s0.readReg64 .x28 = entry.readReg64 .x28)
    (hv : calleeSavedVRegs s0 = calleeSavedVRegs entry)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem)
    (hconserve : physPlusRw s0 = physPlusRw sInit)
    (hcover : HeapRwCover sInit.mem s0.mem h.dynamicIvs)
    (hmapped : ∀ a, (s0.mem.perm a).mapped = true → MallocngInIntervals (h.staticIvs ++ h.dynamicIvs) a) :
    let A := mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
    let budget := nestedVecRunBudget 0 values h.budget
    SepWP (nestedPC13.rebase nestedPl13.base (fun _ => none)) (entry.readReg64 .lr) s0
      ((nestedVecLoopLocals s0.sp p 8#64 0 0 bytes.length ∗
        memRegion (s0.sp + 48#64) 32 ∗ inputBytes p bytes ∗
        memRegion (s0.sp - 224#64) 224 ∗ stackFrameAt (s0.sp - 224#64) mallocngStackBytes ∗
        MallocngEnv mallocngIface h.γ A h.tp h.brkStart h.budget h.dynamicIvs s0) ∗
        memRegion s0.sp 8 ∗ memRegion out 40 ∗ nestedVecSaved s0.sp entry)
      (fun sf Q => sf.readReg64 .x0 = 0#64 ∧ sf.sp = s0.sp + 160#64 ∧
        CalleeSavedPreserved entry sf ∧ MallocngProcPreserved s0 sf ∧
        (Q ⊢ inputBytes p bytes ∗ memRegion s0.sp 160 ∗
          memRegion (s0.sp - 224#64) 224 ∗ stackFrameAt (s0.sp - 224#64) mallocngStackBytes ∗
          tierCNestedOutput { h with iface := mallocngIface } n out ⟨values, total - suffix, 0⟩ budget ∗
          MallocngPostEnv mallocngIface h.γ A h.tp h.brkStart budget h.dynamicIvs s0 sf))
      := by
  dsimp only
  have hBudget : NestedVecBudgetState h n [] h.budget := by
    simp only [NestedVecBudgetState, nestedVecOuterCount, nestedVecOuterCost,
      List.length_nil, ↓reduceIte, nestedVecChildRequests, List.map_nil,
      tierCBlockCount, tierCBlockCost, List.filter_nil, List.length_nil,
      List.map_nil, List.sum_nil, Nat.add_zero, Nat.le_refl, true_and]
    exact ⟨Nat.le_max_left _ _, Nat.le_max_left _ _⟩
  have hl := nestedVec_loop_success_funded_post h.γ h n sInit entry s0 fuel bytes values ho []
    p 8#64 out h.tp h.brkStart total suffix h.budget h.dynamicIvs hfit hne
    (by simpa using hsize) hb hcount hpc hrun hsp hfp hx19 hx20 hx21 hx22 hx27 hx28 hv hcl hBudget hconserve hcover hmapped
  dsimp only at hl
  simp only [List.length_nil, tierCVecCapacity, nestedDecodedChildren,
    show nestedDecodedOuterTight h.γ 8#64 0 0 = emp from rfl,
    ↓reduceIte, emp_sepConj] at hl
  refine SepWP.mono (SepWP.weaken_pre (by sep_entail) hl) ?_ (fun _ _ _ ho => ho)
  intro sf Q hpcf hrunf hf
  rcases hf with ⟨h0f, hspf, hcsf, hprocf, data, after, hvalues, hshape, hQ⟩
  have hlen : after.length = values.length := by simpa only [List.length_map] using congrArg List.length hvalues
  have hneAfter : after ≠ [] := by
    intro he
    have hv0 : values = [] := by simpa only [he, List.map_nil] using hvalues.symm
    exact hne (nestedVec_items_empty fuel bytes (by simpa only [hv0] using ho))
  have hcountsize := nestedVec_items_size fuel bytes values ho
  have hbudget := nestedVecRunBudget_reviewed_post { h with iface := mallocngIface } n values (by omega)
  have hrequests := nestedVecDecodedRequests_bounds n values (by omega)
  have hmeta := nestedVecChildRequests_metadata after (fun child hm => (hshape child hm).1)
  rw [hvalues] at hmeta
  have hcap : 24 * tierCVecCapacity 4 0 values.length < 2^63 := by
    have hr := hrequests.2.2 (24 * tierCVecCapacity 4 0 values.length) (by simp)
    have hh := hfit.1
    change tierCMaxRequest n ≤ 0x7fffffffffffeffe at hh
    omega
  have hchildren : ∀ child ∈ after, child.2.capacity = tierCVecCapacity 8 0 child.1.length ∧
      child.2.capacity < 2^63 ∧ (child.2.capacity = 0 → child.2.data = 1#64) := by
    intro child hm
    refine ⟨(hshape child hm).1, ?_, (hshape child hm).2⟩
    have hr : child.2.capacity ∈ 24 * tierCVecCapacity 4 0 values.length :: nestedVecChildRequests values := by
      apply List.mem_cons_of_mem
      rw [← hmeta]
      exact List.mem_map.mpr ⟨child, hm, rfl⟩
    have hh := hfit.1
    change tierCMaxRequest n ≤ 0x7fffffffffffeffe at hh
    have hb := hrequests.2.2 _ hr
    omega
  have hout := nestedVec_output_reviewed { h with iface := mallocngIface } n after out data
    (tierCVecCapacity 4 0 values.length) (total - suffix) (nestedVecRunBudget 0 values h.budget)
    hneAfter (by rw [hlen]) hcap hchildren (by simpa only [hmeta] using hbudget)
  simp only [hvalues, hlen] at hout
  refine ⟨h0f, hspf, hcsf, hprocf, Entails.trans hQ ?_⟩
  simp only [List.nil_append, Nat.zero_add]
  apply Entails.trans (Q :=
    (pointsToBytes out ((heapRecord data.toNat (tierCVecCapacity 4 0 values.length)
      ⟨tierCNestedRecords values (after.map Prod.snd), values.length, total - suffix, 0⟩).map UInt8.toBitVec) ∗
      pointsToBytes data ((tierCNestedRecords values (after.map Prod.snd)).map UInt8.toBitVec) ∗
      nestedDecodedOuter mallocngIface h.γ data (tierCVecCapacity 4 0 values.length) values.length ∗
      nestedDecodedTokens mallocngIface h.γ after) ∗
      (inputBytes p bytes ∗ memRegion s0.sp 160 ∗ memRegion (s0.sp - 224#64) 224 ∗
        stackFrameAt (s0.sp - 224#64) mallocngStackBytes ∗
        MallocngPostEnv mallocngIface h.γ (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement
          (tierCAllocatorPlacement nestedMpl))) h.tp h.brkStart
          (nestedVecRunBudget 0 values h.budget) h.dynamicIvs s0 sf)) ?_ ?_
  · rw [hvalues]
    sep_entail
  · exact Entails.trans (sepConj_mono_left hout) (by sep_entail)

end CaseStudies.AlloyRlp.Proofs
