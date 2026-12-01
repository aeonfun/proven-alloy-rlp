module

public import CaseStudies.AlloyRlp.Proofs.NestedVecLengthFundedPost
public import CaseStudies.AlloyRlp.Proofs.NestedVecLengthEmptyPtrs

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

set_option maxHeartbeats 2000000
set_option Elab.async false

/-- All nonempty length inputs execute a funded stock malloc and their real
copy, sizing, free and return instructions against the reviewed contract. -/
theorem nestedVec_length_concrete_nonempty_placed [RlpTierCHeapPlaced]
    (hAlloc : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl → AllocatorContract mallocngIface (tierCAllocatorPlacement mpl))
    (h : HeapContext) (values : List (List UInt8)) (ptrs : List (BitVec 64)) (hne : values ≠ []) :
    let prog := nestedPC18.rebase nestedPl18.base (fun _ => none)
    subroutine_ok prog nestedPl18.base
      (alloyRlpTierCHeapMultiLib.withCodeLoaded nestedMpl
        (tierCEncodeNestedSpec nestedMpl { h with iface := mallocngIface } values ptrs [] true)) := by
  dsimp only
  apply subroutine_ok_of_sepWP_init
  intro m R s0 hpc hrun hpre hsp
  dsimp only [MultiPlacedLib.withCodeLoaded] at hpre ⊢
  rw [sepConj_comm _ ⌜alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem⌝,
    sepConj_assoc, satisfies_pure_sepConj] at hpre
  obtain ⟨hcl, hpre⟩ := hpre
  refine ⟨_, hpre, ?_⟩
  have hp := nestedVec_length_funded_reviewed_post hAlloc h values ptrs m s0 hne hpc hrun hsp hcl
  dsimp only at hp
  refine SepWP.mono hp ?_
  intro sf Q _ _ ⟨hspf, hcsf, hQ⟩
  exact ⟨Satisfies.mono (sepConj_mono_left hQ), hspf, hcsf⟩

/-- Placement-generic correctness of the original Vec<u64> length wrapper. -/
theorem nestedVec_length_concrete (h : HeapContext)
    (hAlloc : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl → AllocatorContract mallocngIface (tierCAllocatorPlacement mpl)) (values : List (List UInt8)) (ptrs : List (BitVec 64)) :
    alloyRlpTierCHeapMultiLib.subroutineOk "rlp_length_vec_vec_u8"
      (fun mpl => tierCEncodeNestedSpec mpl { h with iface := mallocngIface } values ptrs [] true) := by
  refine ⟨by decide, 18, 0, by decide, fun mpl hpl => ?_⟩
  letI : RlpTierCHeapPlaced := ⟨mpl, hpl⟩
  have hf : alloyRlpTierCHeapMultiLib.fnAddr mpl "rlp_length_vec_vec_u8" = nestedPl18.base := by
    have hlook : lookupBlockSym "rlp_length_vec_vec_u8" alloyRlpTierCHeapMultiLib.blocks = some (18, 0) := by decide
    simp only [MultiPlacedLib.fnAddr, hlook, nestedPl18, MultiPlacedLib.blockPlacement, BitVec.add_zero]
    rfl
  rw [hf]
  change subroutine_ok (nestedPC18.rebase nestedPl18.base (fun _ => none)) nestedPl18.base
    (alloyRlpTierCHeapMultiLib.withCodeLoaded nestedMpl
      (tierCEncodeNestedSpec nestedMpl { h with iface := mallocngIface } values ptrs [] true))
  by_cases hn : values = []
  · subst values
    have ht := nestedVec_length_empty_ptrs_placed { h with iface := mallocngIface } ptrs
    simpa only [Program.fnAddr_rebase, nestedPC18_fnOff_0x0, BitVec.add_zero] using ht
  · exact nestedVec_length_concrete_nonempty_placed hAlloc h values ptrs hn

end CaseStudies.AlloyRlp.Proofs
