module

public import CaseStudies.AlloyRlp.Proofs.TierCVecU64EncodeFundedPost
public import CaseStudies.AlloyRlp.Proofs.TierCVecU64EncodeFundedEmptyPost

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

set_option maxHeartbeats 2000000
set_option Elab.async false

/-- Every input of the original word encoder satisfies the unchanged reviewed
contract at the real allocator interface. Both stock malloc calls execute
funded machine proofs; the sole allocator premise is used for the final free. -/
theorem tierCVecU64_encode_concrete_placed [RlpTierCHeapPlaced]
    (hAlloc : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl → AllocatorContract mallocngIface (tierCAllocatorPlacement mpl))
    (h : HeapContext) (values : List (BitVec 64)) (initial : List UInt8) :
    let prog := nestedPC14.rebase nestedPl14.base (fun _ => none)
    subroutine_ok prog nestedPl14.base
      (alloyRlpTierCHeapMultiLib.withCodeLoaded nestedMpl
        (tierCEncodeWordsSpec nestedMpl { h with iface := mallocngIface } values initial false)) := by
  dsimp only
  apply subroutine_ok_of_sepWP_init
  intro m R s0 hpc hrun hpre hsp
  dsimp only [MultiPlacedLib.withCodeLoaded] at hpre ⊢
  rw [sepConj_comm _ ⌜alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem⌝,
    sepConj_assoc, satisfies_pure_sepConj] at hpre
  obtain ⟨hcl, hpre⟩ := hpre
  refine ⟨_, hpre, ?_⟩
  have hp : SepWP (nestedPC14.rebase nestedPl14.base (fun _ => none)) (s0.readReg64 .lr) s0
      ((tierCEncodeWordsSpec nestedMpl { h with iface := mallocngIface } values initial false).pre m s0)
      (fun sf Q => sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧
        (Q ⊢ (tierCEncodeWordsSpec nestedMpl { h with iface := mallocngIface } values initial false).post m s0 sf))
      (fun _ => ⌜False⌝) := by
    by_cases hn : values = []
    · subst values
      exact tierCVecU64_encode_empty_funded_reviewed_post h initial m s0 hpc hrun hsp hcl
    · exact tierCVecU64_encode_funded_reviewed_post hAlloc h values initial m s0 hn hpc hrun hsp hcl
  refine SepWP.mono hp ?_
  intro sf Q _ _ ⟨hspf, hcsf, hQ⟩
  exact ⟨Satisfies.mono (sepConj_mono_left hQ), hspf, hcsf⟩

/-- All-input, placement-generic word encoder over the reviewed heap contract. -/
theorem tierCVecU64_encode_concrete (h : HeapContext)
    (hAlloc : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl → AllocatorContract mallocngIface (tierCAllocatorPlacement mpl))
    (values : List (BitVec 64)) (initial : List UInt8) :
    alloyRlpTierCHeapMultiLib.subroutineOk "rlp_encode_vec_u64"
      (fun mpl => tierCEncodeWordsSpec mpl { h with iface := mallocngIface } values initial false) := by
  refine ⟨by decide, 14, 0, by decide, fun mpl hpl => ?_⟩
  letI : RlpTierCHeapPlaced := ⟨mpl, hpl⟩
  have hf : alloyRlpTierCHeapMultiLib.fnAddr mpl "rlp_encode_vec_u64" = nestedPl14.base := by
    have hlook : lookupBlockSym "rlp_encode_vec_u64" alloyRlpTierCHeapMultiLib.blocks = some (14, 0) := by decide
    simp only [MultiPlacedLib.fnAddr, hlook, nestedPl14, MultiPlacedLib.blockPlacement, BitVec.add_zero]
    rfl
  rw [hf]
  exact tierCVecU64_encode_concrete_placed hAlloc h values initial

end CaseStudies.AlloyRlp.Proofs
