module

public import CaseStudies.AlloyRlp.Proofs.TierCVecU64EncodeFundedEmpty
public import CaseStudies.AlloyRlp.Proofs.TierCVecU64EncodeEmptyPost
public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorConcrete

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng
open VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Empty encoder under fixed-count funding, preserving the reviewed return postcondition. -/
theorem tierCVecU64_encode_empty_funded_reviewed_post [RlpTierCHeapPlaced]
    (h : HeapContext) (initial : List UInt8) (m : CallMemory) (s0 : State)
    (hpc : s0.pc = nestedPl14.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem) :
    let ctx := { h with iface := mallocngIface }
    let spec := tierCEncodeWordsSpec nestedMpl ctx [] initial false
    SepWP (nestedPC14.rebase nestedPl14.base (fun _ => none)) (s0.readReg64 .lr) s0
      (spec.pre m s0)
      (fun sf Q => sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧ (Q ⊢ spec.post m s0 sf))
      (fun _ => ⌜False⌝) := by
  dsimp only
  unfold tierCEncodeWordsSpec tierCHeapCallSpec
  simp only [List.map_nil, List.flatten_nil, List.length_nil, ↓reduceIte, List.cons_append,
    List.append_nil, List.nil_append, Bool.false_eq_true, List.length_map]
  apply SepWP.pure_elim
  rintro ⟨hargs, hdomain, hsp0, hscratch, _, hfit⟩
  have hx1 := hargs (.x1, 0#64) (by simp)
  have hx2 := hargs (.x2, m.output) (by simp)
  have hinit : initial.length = 40 := hdomain.2.2 True.intro
  have hmem : pointsToBytes m.output (initial.map UInt8.toBitVec) ⊢ memRegion m.output 40 := by
    simpa only [List.length_map, hinit] using
      pointsToBytes_entails_memRegion m.output (initial.map UInt8.toBitVec)
  have ht := tierCVecU64_encode_empty_funded h s0 m.output h.tp h.brkStart
    hpc hrun hsp hx1 hx2 hcl hfit
  dsimp only at ht
  refine SepWP.mono (SepWP.weaken_pre ?_ (heapVecU8_frame ht
    (F := memRegion (m.sp - 8192#64) (8048 - mallocngStackBytes) ∗
      tierCHeapLibraryData nestedMpl))) ?_ (fun _ _ _ ho => ho)
  · rw [← tierCAllocator_env_match]
    simp only [inputBytes, List.map_nil, pointsToBytesRO_nil, emp_sepConj, heapScratchBytes, ← hsp0]
    rw [stackFrameAt_eq_memRegion _ mallocngStackBytes (by decide),
      memRegion_split_sub s0.sp 8192 (8048 - mallocngStackBytes) (144 + mallocngStackBytes),
      memRegion_split_sub s0.sp (144 + mallocngStackBytes) mallocngStackBytes 144,
      show s0.sp - BitVec.ofNat 64 (144 + mallocngStackBytes) =
        s0.sp - 144#64 - BitVec.ofNat 64 mallocngStackBytes by bv_arith]
    exact Entails.trans (sepConj_mono_left hmem) (by sep_entail)
  · intro sf Q hpcf hrunf hout
    rcases hout with ⟨_, ⟨hret, hspf, hcsf, hproc, data, hdata, halign, hwrap, howned⟩, hQ⟩
    refine ⟨hspf, hcsf, Entails.trans hQ ?_⟩
    apply Entails.trans (sepConj_mono_left howned)
    refine Entails.sepExists_right (mallocngAllocBudget true 1 h.budget) ?_
    apply Entails.pure_right ⟨hret, hproc⟩
    have he : encodeVecU64Result [] = ⟨[192], 1, 0, 0⟩ := by decide
    simp only [he, tierCFreshOutput, HeapResult.error, ne_eq, not_true_eq_false, ↓reduceIte,
      inputBytes, List.map_nil, pointsToBytesRO_nil, emp_sepConj]
    refine Entails.trans ?_ (sepConj_mono_left
      (Entails.sepExists_intro (P := fun data : BitVec 64 => ∃∗ capacity : Nat,
        pointsToBytes m.output ((heapRecord data.toNat capacity ⟨[192], 1, 0, 0⟩).map UInt8.toBitVec) ∗
          tierCOwnedVec { h with iface := mallocngIface } data 1 1 1 capacity [192] ∗
          ⌜TierCFreshVecShape data 1 1 capacity ∧ capacity = 1 ∧
            TierCHeapBudgetPost { h with iface := mallocngIface } 0 [] [1 * capacity]
              (mallocngAllocBudget true 1 h.budget)⌝) data))
    refine Entails.trans ?_ (sepConj_mono_left (Entails.sepExists_intro (P := fun capacity : Nat =>
      pointsToBytes m.output ((heapRecord data.toNat capacity ⟨[192], 1, 0, 0⟩).map UInt8.toBitVec) ∗
        tierCOwnedVec { h with iface := mallocngIface } data 1 1 1 capacity [192] ∗
        ⌜TierCFreshVecShape data 1 1 capacity ∧ capacity = 1 ∧
          TierCHeapBudgetPost { h with iface := mallocngIface } 0 [] [1 * capacity]
            (mallocngAllocBudget true 1 h.budget)⌝) 1))
    have hbudget := tierC_single_byte_budget { h with iface := mallocngIface }
    have hshape : TierCFreshVecShape data 1 1 1 := by simp [TierCFreshVecShape]
    have hp : ([192] : List UInt8).length = 1 * 1 ∧ 1 ≤ 1 ∧ data ≠ 0#64 ∧
        data.toNat % 1 = 0 ∧ 1 * 1 < 2^63 ∧ data.toNat + 1 * 1 ≤ 2^64 := by
      exact ⟨rfl, by decide, hdata, Nat.mod_one _, by decide, by omega⟩
    have hfull : TierCFreshVecShape data 1 1 1 ∧ 1 = 1 ∧
        TierCHeapBudgetPost { h with iface := mallocngIface } 0 [] [1 * 1]
          (mallocngAllocBudget true 1 h.budget) := ⟨hshape, rfl, hbudget⟩
    apply Entails.trans (Entails.pure_right hp (Entails.refl _))
    apply Entails.trans (Entails.pure_right hfull (Entails.refl _))
    simp only [tierCOwnedVec, tierCVecStorage, Nat.one_ne_zero, ↓reduceIte,
      List.map_cons, List.map_nil, show (192 : UInt8).toBitVec = 0xc0#8 from rfl,
      List.length_cons, List.length_nil, Nat.reduceAdd, Nat.one_mul,
      Nat.sub_self, memRegion_zero, sepConj_emp]
    rw [← tierCAllocator_postEnv_match]
    simp only [heapScratchBytes, ← hsp0]
    rw [stackFrameAt_eq_memRegion _ mallocngStackBytes (by decide),
      memRegion_split_sub s0.sp 8192 (8048 - mallocngStackBytes) (144 + mallocngStackBytes),
      memRegion_split_sub s0.sp (144 + mallocngStackBytes) mallocngStackBytes 144,
      show s0.sp - BitVec.ofNat 64 (144 + mallocngStackBytes) =
        s0.sp - 144#64 - BitVec.ofNat 64 mallocngStackBytes by bv_arith]
    sep_entail

end CaseStudies.AlloyRlp.Proofs
