module

public import CaseStudies.AlloyRlp.Proofs.TierCVecU64EncodePost
public import CaseStudies.AlloyRlp.Proofs.TierCVecU64EncodeEmptyPost

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng
open VerifiedLibraries.Mallocng.Proofs

/-- All-input execution refinement of the actual u64 encoder against exactly
the reviewed precondition and success postcondition. The auxiliary terminal
alternative names the real one-byte malloc for empty input or either actual
reachable stock malloc for nonempty input. It must be excluded to establish
the unchanged reviewed total-return contract; no public theorem is claimed. -/
theorem tierCVecU64_encode_all_reviewed_post [RlpTierCHeapPlaced]
    (hAlloc : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl → AllocatorContract mallocngIface (tierCAllocatorPlacement mpl))
    (h : HeapContext) (values : List (BitVec 64)) (initial : List UInt8)
    (m : CallMemory) (s0 : State)
    (hpc : s0.pc = nestedPl14.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem) :
    let ctx := { h with iface := mallocngIface }
    let spec := tierCEncodeWordsSpec nestedMpl ctx values initial false
    SepWP (nestedPC14.rebase nestedPl14.base (fun _ => none)) (s0.readReg64 .lr) s0
      (spec.pre m s0)
      (fun sf Q => sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧ (Q ⊢ spec.post m s0 sf))
      (fun sf => ⌜if values = [] then
        MallocngOomCond Syscall.standard 1 h.budget.peakCount s0 sf
        else WordEncodeOom values h.budget s0 sf⌝) := by
  dsimp only
  by_cases hn : values = []
  · subst values
    simpa only [↓reduceIte] using
      tierCVecU64_encode_empty_reviewed_post hAlloc h initial m s0 hpc hrun hsp hcl
  · simpa only [hn, ↓reduceIte] using
      tierCVecU64_encode_reviewed_post hAlloc h values initial m s0 hn hpc hrun hsp hcl

end CaseStudies.AlloyRlp.Proofs
