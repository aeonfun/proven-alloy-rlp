module

public import CaseStudies.AlloyRlp.Proofs.NestedVecFundedDecodeError

public import CaseStudies.AlloyRlp.Proofs.NestedVecHeaderEntry
public import CaseStudies.AlloyRlp.Proofs.NestedVecHeaderLoopError
public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorConcrete

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng
open VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Original actual decoder entry for every canonical nonempty outer list
whose reviewed child parse fails, including arbitrarily many accepted children.
Every actual allocation/growth/free, error field, full8192scratch, library data,
released global budget, no-orphan heap and ABI RET satisfy the unchanged Spec.
Only genuine reachable stock OOM remains as an internal alternative. -/
theorem nestedVec_decode_error_reviewed [RlpTierCHeapPlaced]
    (hAlloc : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl → AllocatorContract mallocngIface (tierCAllocatorPlacement mpl))
    (h : HeapContext) (s0 : State) (m : CallMemory) (bytes initial : List UInt8)
    (header : Header) (off : Nat) (e : DecodeError)
    (hh : decodeHeader bytes = .ok (header, off)) (hl : header.list = true)
    (hi : decodeVecU8Items ((bytes.drop off).take header.payloadLength).length
      ((bytes.drop off).take header.payloadLength) = .error e)
    (hpc : s0.pc = nestedPl13.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem) :
    let ctx := { h with iface := mallocngIface }
    let spec := nestedHeapSpec nestedMpl ctx bytes initial (decodeVecVecU8Result bytes)
    SepWP (nestedPC13.rebase nestedPl13.base (fun _ => none)) (s0.readReg64 .lr) s0
      (spec.pre m s0)
      (fun sf Q => sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧ (Q ⊢ spec.post m s0 sf))
      (fun sf => ⌜NestedVecLoopOom s0 sf⌝) := by
  exact SepWP.mono (nestedVec_decode_error_funded_post hAlloc h s0 m bytes initial header off e hh hl hi hpc hrun hsp hcl)
    (fun _ _ _ _ hp => hp) (by wp_close_oom_default)

end CaseStudies.AlloyRlp.Proofs
