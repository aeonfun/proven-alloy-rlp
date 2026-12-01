module

public import CaseStudies.AlloyRlp.Proofs.NestedVecFundedDecodeSuccess

public import CaseStudies.AlloyRlp.Proofs.NestedVecHeaderEntry
public import CaseStudies.AlloyRlp.Proofs.NestedVecSuccessModel
public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorConcrete

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng
open VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Original actual nested decoder entry, every successful nonempty reviewed
result, all real allocations and canonical header paths through full RET, with
precisely the existing reviewed pre and success post. Genuine reachable stock
OOM is retained internally; this is not a final total-return export. -/
theorem nestedVec_decode_success_reviewed [RlpTierCHeapPlaced]
    (hAlloc : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl → AllocatorContract mallocngIface (tierCAllocatorPlacement mpl))
    (h : HeapContext) (s0 : State) (m : CallMemory) (bytes initial : List UInt8)
    (values : List (List UInt8)) (consumed : Nat) (ho : decodeVecVecU8 bytes = .ok (values, consumed))
    (hne : values ≠ []) (hpc : s0.pc = nestedPl13.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem) :
    let ctx := { h with iface := mallocngIface }
    let spec := nestedHeapSpec nestedMpl ctx bytes initial (decodeVecVecU8Result bytes)
    SepWP (nestedPC13.rebase nestedPl13.base (fun _ => none)) (s0.readReg64 .lr) s0
      (spec.pre m s0)
      (fun sf Q => sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧ (Q ⊢ spec.post m s0 sf))
      (fun sf => ⌜NestedVecLoopOom s0 sf⌝) := by
  exact SepWP.mono (nestedVec_decode_success_funded_post h s0 m bytes initial values consumed ho hne hpc hrun hsp hcl)
    (fun _ _ _ _ hp => hp) (by wp_close_oom_default)

end CaseStudies.AlloyRlp.Proofs
