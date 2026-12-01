module

public import CaseStudies.AlloyRlp.Proofs.NestedVecEncodeFundedPost
public import CaseStudies.AlloyRlp.Proofs.NestedVecEncodeFundedEmptyPost

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

set_option maxHeartbeats 2000000
set_option Elab.async false

/-- Every input of the original nested encoder satisfies its unchanged reviewed contract with funded allocations. -/
theorem nestedVec_encode_concrete_placed [RlpTierCHeapPlaced]
    (hAlloc : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl → AllocatorContract mallocngIface (tierCAllocatorPlacement mpl))
    (h : HeapContext) (values : List (List UInt8)) (ptrs : List (BitVec 64)) (initial : List UInt8) :
    let prog := nestedPC15.rebase nestedPl15.base (fun _ => none)
    subroutine_ok prog nestedPl15.base
      (alloyRlpTierCHeapMultiLib.withCodeLoaded nestedMpl
        (tierCEncodeNestedSpec nestedMpl { h with iface := mallocngIface } values ptrs initial false)) := by
  dsimp only
  apply subroutine_ok_of_sepWP_init
  intro m R s0 hpc hrun hpre hsp
  dsimp only [MultiPlacedLib.withCodeLoaded] at hpre ⊢
  rw [sepConj_comm _ ⌜alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem⌝,
    sepConj_assoc, satisfies_pure_sepConj] at hpre
  obtain ⟨hcl, hpre⟩ := hpre
  refine ⟨_, hpre, ?_⟩
  have hp : SepWP (nestedPC15.rebase nestedPl15.base (fun _ => none)) (s0.readReg64 .lr) s0
      ((tierCEncodeNestedSpec nestedMpl { h with iface := mallocngIface } values ptrs initial false).pre m s0)
      (fun sf Q => sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧
        (Q ⊢ (tierCEncodeNestedSpec nestedMpl { h with iface := mallocngIface } values ptrs initial false).post m s0 sf))
      (fun _ => ⌜False⌝) := by
    by_cases hn : values = []
    · subst values
      exact nestedVec_encode_empty_funded_reviewed_post h ptrs initial m s0 hpc hrun hsp hcl
    · exact nestedVec_encode_funded_reviewed_post_nonempty hAlloc h values ptrs initial m s0 hn hpc hrun hsp hcl
  refine SepWP.mono hp ?_
  intro sf Q _ _ ⟨hspf, hcsf, hQ⟩
  exact ⟨Satisfies.mono (sepConj_mono_left hQ), hspf, hcsf⟩

/-- All-input, placement-generic word encoder over the reviewed heap contract. -/
theorem nestedVec_encode_concrete (h : HeapContext)
    (hAlloc : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl → AllocatorContract mallocngIface (tierCAllocatorPlacement mpl))
    (values : List (List UInt8)) (ptrs : List (BitVec 64)) (initial : List UInt8) :
    alloyRlpTierCHeapMultiLib.subroutineOk "rlp_encode_vec_vec_u8"
      (fun mpl => tierCEncodeNestedSpec mpl { h with iface := mallocngIface } values ptrs initial false) := by
  refine ⟨by decide, 15, 0, by decide, fun mpl hpl => ?_⟩
  letI : RlpTierCHeapPlaced := ⟨mpl, hpl⟩
  have hf : alloyRlpTierCHeapMultiLib.fnAddr mpl "rlp_encode_vec_vec_u8" = nestedPl15.base := by
    have hlook : lookupBlockSym "rlp_encode_vec_vec_u8" alloyRlpTierCHeapMultiLib.blocks = some (15, 0) := by decide
    simp only [MultiPlacedLib.fnAddr, hlook, nestedPl15, MultiPlacedLib.blockPlacement, BitVec.add_zero]
    rfl
  rw [hf]
  exact nestedVec_encode_concrete_placed hAlloc h values ptrs initial

end CaseStudies.AlloyRlp.Proofs
