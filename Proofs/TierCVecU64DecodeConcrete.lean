module

public import CaseStudies.AlloyRlp.Proofs.TierCVecU64FundedDecodeComplete

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

set_option maxHeartbeats 2000000
set_option Elab.async false

/-- Every input of the original word decoder satisfies the unchanged reviewed
contract. First and repeated growth use funded actual machine proofs; the
sole allocator premise is used for error cleanup. -/
theorem tierCVecU64_decode_concrete_placed [RlpTierCHeapPlaced]
    (hAlloc : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl → AllocatorContract mallocngIface (tierCAllocatorPlacement mpl))
    (h : HeapContext) (bytes : List UInt8) (initial : List UInt8) :
    let prog := nestedPC12.rebase nestedPl12.base (fun _ => none)
    subroutine_ok prog nestedPl12.base
      (alloyRlpTierCHeapMultiLib.withCodeLoaded nestedMpl
        (tierCFreshSpec nestedMpl { h with iface := mallocngIface } bytes initial (decodeVecU64Result bytes))) := by
  dsimp only
  apply subroutine_ok_of_sepWP_init
  intro m R s0 hpc hrun hpre hsp
  dsimp only [MultiPlacedLib.withCodeLoaded] at hpre ⊢
  rw [sepConj_comm _ ⌜alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem⌝,
    sepConj_assoc, satisfies_pure_sepConj] at hpre
  obtain ⟨hcl, hpre⟩ := hpre
  refine ⟨_, hpre, ?_⟩
  have hp := tierCVecU64_decode_all_funded_post hAlloc h bytes initial m s0 hpc hrun hsp hcl
  dsimp only at hp
  refine SepWP.mono hp ?_
  intro sf Q _ _ ⟨hspf, hcsf, hQ⟩
  exact ⟨Satisfies.mono (sepConj_mono_left hQ), hspf, hcsf⟩

/-- All-input, placement-generic word decoder over the reviewed heap contract. -/
theorem tierCVecU64_decode_concrete (h : HeapContext)
    (hAlloc : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl → AllocatorContract mallocngIface (tierCAllocatorPlacement mpl))
    (bytes : List UInt8) (initial : List UInt8) :
    alloyRlpTierCHeapMultiLib.subroutineOk "rlp_decode_vec_u64"
      (fun mpl => tierCFreshSpec mpl { h with iface := mallocngIface } bytes initial (decodeVecU64Result bytes)) := by
  refine ⟨by decide, 12, 0, by decide, fun mpl hpl => ?_⟩
  letI : RlpTierCHeapPlaced := ⟨mpl, hpl⟩
  have hf : alloyRlpTierCHeapMultiLib.fnAddr mpl "rlp_decode_vec_u64" = nestedPl12.base := by
    have hlook : lookupBlockSym "rlp_decode_vec_u64" alloyRlpTierCHeapMultiLib.blocks = some (12, 0) := by decide
    simp only [MultiPlacedLib.fnAddr, hlook, nestedPl12, MultiPlacedLib.blockPlacement, BitVec.add_zero]
    rfl
  rw [hf]
  exact tierCVecU64_decode_concrete_placed hAlloc h bytes initial

end CaseStudies.AlloyRlp.Proofs
