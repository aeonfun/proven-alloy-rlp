module

public import CaseStudies.AlloyRlp.Proofs.TierCNestedEncodeResources
public import CaseStudies.AlloyRlp.Proofs.NestedVecEncodeFunded
public import CaseStudies.AlloyRlp.Proofs.NestedVecEncodePost
public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorConcrete

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng
open VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Complete funded nested encoder against the unchanged reviewed contract. -/
theorem nestedVec_encode_funded_reviewed_post_nonempty [RlpTierCHeapPlaced]
    (hAlloc : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl → AllocatorContract mallocngIface (tierCAllocatorPlacement mpl))
    (h : HeapContext) (values : List (List UInt8)) (ptrs : List (BitVec 64))
    (initial : List UInt8) (m : CallMemory) (s0 : State) (hne : values ≠ [])
    (hpc : s0.pc = nestedPl15.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem) :
    let ctx := { h with iface := mallocngIface }
    let spec := tierCEncodeNestedSpec nestedMpl ctx values ptrs initial false
    SepWP (nestedPC15.rebase nestedPl15.base (fun _ => none)) (s0.readReg64 .lr) s0
      (spec.pre m s0)
      (fun sf Q => sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧ (Q ⊢ spec.post m s0 sf))
      (fun _ => ⌜False⌝) := by
  dsimp only
  unfold tierCEncodeNestedSpec tierCHeapCallSpec
  simp only [Bool.false_eq_true, ↓reduceIte]
  apply SepWP.pure_elim
  rintro ⟨hargs, hdomain, hsp0, hscratch, _, hfit⟩
  have hx0 := hargs (.x0, m.input) (by simp)
  have hx1 := hargs (.x1, BitVec.ofNat 64 values.length) (by simp)
  have hx2 := hargs (.x2, m.output) (by simp)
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
  have hsize := hdomain.2.1
  rw [encodeVecVecU8_length] at hsize
  let size := headerLength ⟨true, nestedListPayloadLength values⟩ + nestedListPayloadLength values
  have hsizes := nestedEncode_sizes values (fun bs hc => by have hn := (hr.2.2.2 bs hc).1; omega) hsize
  have horeq : size ≤ tierCFundingMaxRequest (tierCNestedEncodeFundingProfile values) := by
    exact nestedEncode_funding_output_request values
      (fun bs hc => by have hn := (hr.2.2.2 bs hc).1; omega) hsize
  have hpeaks := nestedInput_funding_peaks h values
  have hinit : initial.length = 40 := hdomain.2.2 True.intro
  have hmem : pointsToBytes m.output (initial.map UInt8.toBitVec) ⊢ memRegion m.output 40 := by
    simpa only [List.length_map, hinit] using
      pointsToBytes_entails_memRegion m.output (initial.map UInt8.toBitVec)
  have ht := nestedVec_encode_funded_nonempty hAlloc h (tierCNestedEncodeFundingProfile values) s0 h.γ s0 (values.zip ptrs) m.input m.output
    h.tp h.brkStart h.budget h.dynamicIvs hz (by simpa only [hlen] using hr.1)
    (by simpa only [hlen] using hr.2.1) hchildren (by simpa only [hmap] using hsize)
    (by simpa only [hmap] using horeq) hpc hrun hsp hx0 (by simpa only [hlen] using hx1) hx2 hcl hfit
    (by simpa only [hmap, hlen] using hpeaks.1)
    (by simpa only [hmap, hlen] using hpeaks.2)
    rfl (heapRwCover_refl _ _) hfit.2.2.1
  dsimp only at ht
  rw [hmap, hlen] at ht
  refine SepWP.mono (SepWP.weaken_pre ?_ (heapVecU8_frame ht
    (F := memRegion (m.sp - 8192#64) 6896 ∗ tierCHeapLibraryData nestedMpl))) ?_
    (fun _ _ _ ho => ho)
  · rw [← tierCAllocator_env_match, ← nestedInputBorrowed_reviewed]
    simp only [heapScratchBytes, ← hsp0]
    rw [stackFrameAt_eq_memRegion _ 1296 (by decide),
      memRegion_split_sub s0.sp 8192 6896 1296]
    apply Entails.trans (sepConj_mono_left (sepConj_mono_right hmem))
    sep_entail
  · intro sf Q hpcf hrunf hout
    rcases hout with ⟨_, ⟨hret, hspf, hcsf, hproc, data, hdata, halign, hwrap, howned⟩, hQ⟩
    refine ⟨hspf, hcsf, Entails.trans hQ ?_⟩
    apply Entails.trans (sepConj_mono_left howned)
    refine Entails.sepExists_right (nestedEncodeBudget values size h.budget) ?_
    apply Entails.pure_right ⟨hret, hproc⟩
    have hbudget := nestedEncode_reviewed_budget { h with iface := mallocngIface } values size
      hsizes.1 (by dsimp only [size]; omega)
    have hfresh := nestedEncode_fresh_output { h with iface := mallocngIface } values m.output data
      (nestedEncodeBudget values size h.budget) hdata hsize hsizes.1 (by omega) hbudget
    dsimp only at hfresh
    simp only [nestedEncodeBudget, hne, ↓reduceIte] at hfresh
    rw [← tierCAllocator_postEnv_match, ← nestedInputBorrowed_reviewed]
    simp only [nestedEncodeBudget, hne, ↓reduceIte, heapScratchBytes, ← hsp0, encodeVecVecU8_length]
    rw [stackFrameAt_eq_memRegion _ 1296 (by decide),
      memRegion_split_sub s0.sp 8192 6896 1296]
    refine Entails.trans ?_ (sepConj_mono_left (sepConj_mono_right hfresh))
    sep_entail

end CaseStudies.AlloyRlp.Proofs
