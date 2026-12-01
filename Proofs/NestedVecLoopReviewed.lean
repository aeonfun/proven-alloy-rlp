module

public import CaseStudies.AlloyRlp.Proofs.NestedVecLoopReturn
public import CaseStudies.AlloyRlp.Proofs.NestedVecOutputReviewed

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- From the actual fresh outer-loop entry to the exact reviewed nested
success output and RET. All numeric, ownership and global budget obligations
are consequences of original reviewed resources and the independent parser. -/
theorem nestedVec_loop_reviewed_success [RlpTierCHeapPlaced] (h : HeapContext)
    (hAlloc : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl → AllocatorContract h.iface (tierCAllocatorPlacement mpl))
    (n : Nat) (sInit entry s0 : State)
    (fuel : Nat) (bytes : List UInt8) (values : List (List UInt8))
    (ho : decodeVecU8Items fuel bytes = .ok values)
    (p out : BitVec 64) (total suffix : Nat)
    (hfit : TierCHeapResourcesFit h n sInit) (hne : bytes ≠ []) (hsize : bytes.length ≤ n)
    (hb : bytes.length < 2^64) (hcount : suffix ≤ total)
    (hpc : s0.pc = nestedPl13.base + 396#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hfp : s0.readReg64 .fp = s0.sp + 80#64)
    (hx19 : s0.readReg64 .x19 = out) (hx20 : s0.readReg64 .x20 = 24#64)
    (hx21 : s0.readReg64 .x21 = BitVec.ofNat 64 total)
    (hx22 : s0.readReg64 .x22 = BitVec.ofNat 64 suffix)
    (hx27 : s0.readReg64 .x27 = entry.readReg64 .x27)
    (hx28 : s0.readReg64 .x28 = entry.readReg64 .x28)
    (hv : calleeSavedVRegs s0 = calleeSavedVRegs entry)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem) :
    let A := mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
    let budget := nestedVecRunBudget 0 values h.budget
    SepWP (nestedPC13.rebase nestedPl13.base (fun _ => none)) (entry.readReg64 .lr) s0
      ((nestedVecLoopLocals s0.sp p 8#64 0 0 bytes.length ∗
        memRegion (s0.sp + 48#64) 32 ∗ inputBytes p bytes ∗
        memRegion (s0.sp - 224#64) 224 ∗ stackFrameAt (s0.sp - 224#64) mallocngStackBytes ∗
        MallocngEnv h.iface h.γ A h.tp h.brkStart h.budget h.dynamicIvs s0) ∗
        memRegion s0.sp 8 ∗ memRegion out 40 ∗ nestedVecSaved s0.sp entry)
      (fun sf Q => sf.readReg64 .x0 = 0#64 ∧ sf.sp = s0.sp + 160#64 ∧
        CalleeSavedPreserved entry sf ∧ MallocngProcPreserved s0 sf ∧
        (Q ⊢ inputBytes p bytes ∗ memRegion s0.sp 160 ∗
          memRegion (s0.sp - 224#64) 224 ∗ stackFrameAt (s0.sp - 224#64) mallocngStackBytes ∗
          tierCNestedOutput h n out ⟨values, total - suffix, 0⟩ budget ∗
          MallocngPostEnv h.iface h.γ A h.tp h.brkStart budget h.dynamicIvs s0 sf))
      (fun sf => ⌜NestedVecLoopOom s0 sf⌝) := by
  dsimp only
  have hl := nestedVec_loop_success_return hAlloc h.γ h n sInit entry s0 fuel bytes values ho []
    p 8#64 out h.tp h.brkStart total suffix h.budget h.dynamicIvs hfit hne
    (by simpa using hsize) hb hcount hpc hrun hsp hfp hx19 hx20 hx21 hx22 hx27 hx28 hv hcl
  dsimp only at hl
  simp only [List.length_nil, tierCVecCapacity, nestedDecodedChildren,
    show nestedDecodedOuter h.iface h.γ 8#64 0 0 = emp from rfl,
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
  have hbudget := nestedVecRunBudget_reviewed_post h n values (by omega)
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
  have hout := nestedVec_output_reviewed h n after out data
    (tierCVecCapacity 4 0 values.length) (total - suffix) (nestedVecRunBudget 0 values h.budget)
    hneAfter (by rw [hlen]) hcap hchildren (by simpa only [hmeta] using hbudget)
  simp only [hvalues, hlen] at hout
  refine ⟨h0f, hspf, hcsf, hprocf, Entails.trans hQ ?_⟩
  simp only [List.nil_append, Nat.zero_add]
  apply Entails.trans (Q :=
    (pointsToBytes out ((heapRecord data.toNat (tierCVecCapacity 4 0 values.length)
      ⟨tierCNestedRecords values (after.map Prod.snd), values.length, total - suffix, 0⟩).map UInt8.toBitVec) ∗
      pointsToBytes data ((tierCNestedRecords values (after.map Prod.snd)).map UInt8.toBitVec) ∗
      nestedDecodedOuter h.iface h.γ data (tierCVecCapacity 4 0 values.length) values.length ∗
      nestedDecodedTokens h.iface h.γ after) ∗
      (inputBytes p bytes ∗ memRegion s0.sp 160 ∗ memRegion (s0.sp - 224#64) 224 ∗
        stackFrameAt (s0.sp - 224#64) mallocngStackBytes ∗
        MallocngPostEnv h.iface h.γ (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement
          (tierCAllocatorPlacement nestedMpl))) h.tp h.brkStart
          (nestedVecRunBudget 0 values h.budget) h.dynamicIvs s0 sf)) ?_ ?_
  · rw [hvalues]
    sep_entail
  · exact Entails.trans (sepConj_mono_left hout) (by sep_entail)

end CaseStudies.AlloyRlp.Proofs
