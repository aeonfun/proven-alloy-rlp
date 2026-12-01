module

public import CaseStudies.AlloyRlp.Proofs.TierCVecU64DecodeSuccess
public import CaseStudies.AlloyRlp.Proofs.TierCVecU64DecodeEmpty
public import CaseStudies.AlloyRlp.Proofs.TierCVecU64DecodeEmptyModel

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng
open VerifiedLibraries.Mallocng.Proofs

/-- Every reviewed successful u64-vector input, including canonical empty lists,
executes from original entry with exactly the unchanged reviewed pre/post.
All representation facts are derived from the reviewed parser. Genuine reached
stock OOM remains an internal alternative on allocating paths. -/
theorem tierCVecU64_decode_all_success_reviewed_resources [RlpTierCHeapPlaced]
    (hAlloc : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl → AllocatorContract mallocngIface (tierCAllocatorPlacement mpl))
    (h : HeapContext) (s0 : State) (m : CallMemory) (bytes initial : List UInt8)
    (values : List Nat) (consumed : Nat) (ho : decodeVecU64 bytes = .ok (values, consumed))
    (hpc : s0.pc = nestedPl12.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem) :
    let ctx := { h with iface := mallocngIface }
    let spec := tierCFreshSpec nestedMpl ctx bytes initial (decodeVecU64Result bytes)
    SepWP (nestedPC12.rebase nestedPl12.base (fun _ => none)) (s0.readReg64 .lr) s0
      (spec.pre m s0)
      (fun sf Q => sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧ (Q ⊢ spec.post m s0 sf))
      (fun sf => ⌜TierCU64AppendResourceOom mallocngIface h.γ h.tp h.brkStart 0 [] values h.budget s0 sf⌝) := by
  by_cases hn : values = []
  · subst values
    obtain ⟨suffix, hbytes, _⟩ := tierCVecU64_decode_empty_cases bytes consumed ho
    exact SepWP.mono (tierCVecU64_decode_empty_reviewed h s0 m bytes initial suffix hbytes
      hpc hrun hsp hcl) (fun _ _ _ _ hp => hp) (by wp_close_oom_default)
  · exact tierCVecU64_decode_success_reviewed_resources hAlloc h s0 m bytes initial values consumed ho hn
      hpc hrun hsp hcl

/-- Previous internal outcome follows by forgetting the exact accepted-prefix resources. -/
theorem tierCVecU64_decode_all_success_reviewed [RlpTierCHeapPlaced]
    (hAlloc : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl → AllocatorContract mallocngIface (tierCAllocatorPlacement mpl))
    (h : HeapContext) (s0 : State) (m : CallMemory) (bytes initial : List UInt8)
    (values : List Nat) (consumed : Nat) (ho : decodeVecU64 bytes = .ok (values, consumed))
    (hpc : s0.pc = nestedPl12.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem) :
    let ctx := { h with iface := mallocngIface }
    let spec := tierCFreshSpec nestedMpl ctx bytes initial (decodeVecU64Result bytes)
    SepWP (nestedPC12.rebase nestedPl12.base (fun _ => none)) (s0.readReg64 .lr) s0
      (spec.pre m s0)
      (fun sf Q => sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧ (Q ⊢ spec.post m s0 sf))
      (fun sf => ⌜TierCU64AppendLoopOom s0 sf⌝) := by
  dsimp only
  refine SepWP.mono (tierCVecU64_decode_all_success_reviewed_resources hAlloc h s0 m bytes initial values consumed ho hpc hrun hsp hcl)
    (fun _ _ _ _ hp => hp) ?_
  intro sf R hs hm
  simp only [satisfies_pure_sepConj] at hm ⊢
  exact ⟨tierCU64AppendResourceOom_forget hm.1, hm.2⟩

end CaseStudies.AlloyRlp.Proofs
