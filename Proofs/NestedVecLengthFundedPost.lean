module

public import CaseStudies.AlloyRlp.Proofs.NestedVecLengthFunded
public import CaseStudies.AlloyRlp.Proofs.TierCNestedEncodeResources
public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorConcrete

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng
open VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Complete funded nested length wrapper against the unchanged reviewed contract. -/
theorem nestedVec_length_funded_reviewed_post [RlpTierCHeapPlaced]
    (hAlloc : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl → AllocatorContract mallocngIface (tierCAllocatorPlacement mpl))
    (h : HeapContext) (values : List (List UInt8)) (ptrs : List (BitVec 64))
    (m : CallMemory) (s0 : State) (hne : values ≠ [])
    (hpc : s0.pc = nestedPl18.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem) :
    let ctx := { h with iface := mallocngIface }
    let spec := tierCEncodeNestedSpec nestedMpl ctx values ptrs [] true
    SepWP (nestedPC18.rebase nestedPl18.base (fun _ => none)) (s0.readReg64 .lr) s0
      (spec.pre m s0)
      (fun sf Q => sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧
        (Q ⊢ spec.post m s0 sf))
      (fun _ => ⌜False⌝) := by
  dsimp only
  unfold tierCEncodeNestedSpec tierCHeapCallSpec
  simp only [Bool.true_eq_false, ↓reduceIte, List.append_nil, sepConj_emp]
  apply SepWP.pure_elim
  rintro ⟨hargs, hdomain, hsp0, hscratch, _, hfit⟩
  have hx0 := hargs (.x0, m.input) (by simp)
  have hx1 := hargs (.x1, BitVec.ofNat 64 values.length) (by simp)
  have hmap : (values.zip ptrs).map Prod.fst = values :=
    List.map_fst_zip (by have he := hdomain.1.1; omega)
  have hlen : (values.zip ptrs).length = values.length := by
    have he := congrArg List.length hmap
    simpa only [List.length_map] using he
  have hz : values.zip ptrs ≠ [] := by
    intro he
    simp only [he, List.map_nil] at hmap
    exact hne hmap.symm
  have hr := nestedEncode_funding_resources { h with iface := mallocngIface } values s0 hfit
  have hchildren : ∀ child ∈ values.zip ptrs, child.1.length < 2^63 ∧
      child.1.length ≤ tierCFundingMaxRequest (tierCNestedEncodeFundingProfile values) ∧ byteListPayloadLength child.1 < 2^64 := by
    intro child hc
    have hm : child.1 ∈ values := by
      rw [← hmap]
      exact List.mem_map.mpr ⟨child, hc, rfl⟩
    have hlen := nested_input_child_length values child.1 hm
    exact ⟨(hr.2.2.2 child.1 hm).1, (hr.2.2.2 child.1 hm).2.1,
      (hr.2.2.2 child.1 hm).2.2⟩
  have hpeaks := nestedInput_funding_peaks h values
  have ht := nestedVec_length_funded hAlloc h (tierCNestedEncodeFundingProfile values) s0 h.γ s0 (values.zip ptrs) m.input h.tp h.brkStart
    h.budget h.dynamicIvs hz (by simpa only [hlen] using hr.1)
    (by simpa only [hlen] using hr.2.1) hchildren (by simpa only [hmap] using hr.2.2.1)
    hpc hrun hsp hx0 (by simpa only [hlen] using hx1) hcl hfit
    (by simpa only [hmap, hlen] using hpeaks.1)
    (by simpa only [hmap, hlen] using hpeaks.2)
    rfl (heapRwCover_refl _ _) hfit.2.2.1
  dsimp only at ht
  rw [hmap] at ht
  refine SepWP.mono (SepWP.weaken_pre ?_ (heapVecU8_frame ht
    (F := memRegion (m.sp - 8192#64) 6992 ∗ tierCHeapLibraryData nestedMpl))) ?_
    (fun _ _ _ ho => ho)
  · rw [← tierCAllocator_env_match, ← nestedInputBorrowed_reviewed]
    simp only [heapScratchBytes, ← hsp0]
    rw [stackFrameAt_eq_memRegion _ 1200 (by decide),
      memRegion_split_sub s0.sp 8192 6992 1200]
    sep_entail
  · intro sf Q hpcf hrunf hout
    rcases hout with ⟨_, ⟨hret, hspf, hcsf, hproc, howned⟩, hQ⟩
    refine ⟨hspf, hcsf, Entails.trans hQ ?_⟩
    apply Entails.trans (sepConj_mono_left howned)
    refine Entails.sepExists_right (nestedInputReleasedBudget values h.budget) ?_
    have hret' : sf.readReg64 .x0 = BitVec.ofNat 64 (encodeVecVecU8Result values).length := by
      simpa only [encodeVecVecU8_length] using hret
    apply Entails.pure_right ⟨hret', hproc⟩
    have hbudget := nestedInput_released_reviewed_budget { h with iface := mallocngIface } values
    apply Entails.trans (Entails.pure_right hbudget (Entails.refl _))
    rw [← tierCAllocator_postEnv_match, ← nestedInputBorrowed_reviewed]
    simp only [heapScratchBytes, ← hsp0]
    rw [stackFrameAt_eq_memRegion _ 1200 (by decide),
      memRegion_split_sub s0.sp 8192 6992 1200]
    sep_entail

end CaseStudies.AlloyRlp.Proofs
