module

public import CaseStudies.AlloyRlp.Proofs.NestedVecEncodeEmptyPost

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng
open VerifiedLibraries.Mallocng.Proofs

/-- All-input execution refinement of the actual nested encoder, with the
precise reviewed pre and successful post. The internal OOM alternative names
real stock allocations and must be excluded for the unchanged total-return
target. No public export or new reviewed terminal outcome is claimed. -/
theorem nestedVec_encode_all_reviewed_post [RlpTierCHeapPlaced]
    (hAlloc : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl → AllocatorContract mallocngIface (tierCAllocatorPlacement mpl))
    (h : HeapContext) (values : List (List UInt8)) (ptrs : List (BitVec 64))
    (initial : List UInt8) (m : CallMemory) (s0 : State)
    (hpc : s0.pc = nestedPl15.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem) :
    let ctx := { h with iface := mallocngIface }
    let spec := tierCEncodeNestedSpec nestedMpl ctx values ptrs initial false
    SepWP (nestedPC15.rebase nestedPl15.base (fun _ => none)) (s0.readReg64 .lr) s0
      (spec.pre m s0)
      (fun sf Q => sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧ (Q ⊢ spec.post m s0 sf))
      (fun sf => ⌜if values = [] then
        MallocngOomCond Syscall.standard 1 h.budget.peakCount s0 sf
        else NestedEncodeOom values h.budget s0 sf⌝) := by
  dsimp only
  by_cases he : values = []
  · subst values
    simpa only [↓reduceIte] using
      nestedVec_encode_empty_reviewed_post hAlloc h ptrs initial m s0 hpc hrun hsp hcl
  · simpa only [he, ↓reduceIte] using
      nestedVec_encode_reviewed_post_nonempty hAlloc h values ptrs initial m s0 he hpc hrun hsp hcl

end CaseStudies.AlloyRlp.Proofs
