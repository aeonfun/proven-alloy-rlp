module

public import CaseStudies.AlloyRlp.Proofs.TierCVecU64LengthPure
public import CaseStudies.AlloyRlp.Proofs.HeapVecU8AllocatedStep

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- The empty-input branch satisfies every clause of the unchanged reviewed
Tier C length contract. It uses the real no-allocation path, with original
library data, scratch, heap budget and process state all returned. -/
theorem tierCVecU64_length_empty_placed [RlpTierCHeapPlaced] (h : HeapContext) :
    let prog := nestedPC17.rebase nestedPl17.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "rlp_length_vec_u64")
      (alloyRlpTierCHeapMultiLib.withCodeLoaded nestedMpl
        (tierCEncodeWordsSpec nestedMpl h [] [] true)) := by
  dsimp only
  wp_entry
  have hargs : ∀ rv ∈ [(.x0, a.input), (.x1, 0#64)], s0.readReg64 rv.1 = rv.2 := by assumption
  have hx1 : s0.readReg64 .x1 = 0#64 := hargs (.x1, 0#64) (by simp)
  have hsp0 : s0.sp = a.sp := by assumption
  have hpure := SepWP.lift_noSyscalls
    (prog := nestedPC17.rebase nestedPl17.base (fun _ => none))
    (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _)
    (pure_tierCVecU64_length_empty s0 (by wp_norm_lhs) (by assumption) (by assumption) hx1)
  have hpure' : SepWP _ _ _ _
      (sepPost (fun sf => ProofLib.NonSyscallPreserved s0 sf ∧
        sf.readReg64 .x0 = 1#64 ∧ sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧
        MallocngProcPreserved s0 sf) (memRegion (s0.sp - 48#64) 48)) :=
    SepWP.mono hpure (fun _ _ _ _ ht => ⟨⟨ht.1, ht.2.1⟩, ht.2.2⟩)
  refine SepWP.mono (SepWP.weaken_pre ?_ (SepWP.frame_sepPost hpure'
    (F := memRegion (a.sp - 8192#64) 8144 ∗ tierCHeapLibraryData nestedMpl ∗
      MallocngEnv h.iface h.γ (heapMallocngAddrs nestedMpl) h.tp h.brkStart
        h.budget h.dynamicIvs s0))) ?_
  · simp only [inputBytes, List.flatten_nil, List.map_nil, pointsToBytesRO_nil, emp_sepConj, sepConj_emp]
    rw [hsp0, show heapScratchBytes = 8192 from rfl,
      memRegion_split_sub a.sp 8192 8144 48]
    sep_entail
  · intro sf Q hpcf hrunf hout
    rcases hout with ⟨⟨hvm, hret, hspf, hcsf, hprocf⟩, hQ⟩
    refine ⟨?_, hspf, hcsf⟩
    intro hm
    apply Satisfies.mono (sepConj_mono_left (Entails.trans hQ ?_)) hm
    have henv := heapVecU8_env_to_post h.iface h.γ (heapMallocngAddrs nestedMpl)
      h.tp h.brkStart h.budget h.dynamicIvs s0 sf hprocf hvm.2.2.1 hvm.2.1
    dsimp only [tierCEncodeWordsSpec, tierCHeapCallSpec, encodeVecU64Result,
      heapByteResult, encodeVecU64, encodeListU64, heapWordResult]
    refine Entails.sepExists_right h.budget ?_
    apply Entails.pure_right ⟨hret, hprocf⟩
    have hb := tierCHeapBudgetPost_unchanged h 0
    apply Entails.trans (Entails.pure_right hb (Entails.refl _))
    simp only [List.map_nil, List.flatten_nil, List.length_nil, List.append_nil,
      Bool.true_eq_false, ↓reduceIte, inputBytes, pointsToBytesRO_nil, emp_sepConj,
      heapScratchBytes]
    rw [memRegion_split_sub a.sp 8192 8144 48, ← hsp0]
    refine Entails.trans ?_ (Entails.trans (sepConj_mono_right
      (P := ⌜TierCHeapBudgetPost h 0 [] [] h.budget⌝ ∗
        memRegion (s0.sp - 8192#64) 8144 ∗ memRegion (s0.sp - 48#64) 48 ∗
        tierCHeapLibraryData nestedMpl) henv) ?_)
    all_goals sep_entail

end CaseStudies.AlloyRlp.Proofs
