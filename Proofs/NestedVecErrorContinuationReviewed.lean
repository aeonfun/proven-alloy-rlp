module

public import CaseStudies.AlloyRlp.Proofs.NestedVecErrorContinuation

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

/-- Complete actual outer error continuation with the independently reviewed
failed child's exact error code. The reachable table ordinal is derived from
the wire model, including exclusion of the differing final outer-table slot. -/
theorem nestedVec_child_error_cleanup_reviewed [RlpTierCHeapPlaced] {J : MallocngIface}
    (hAlloc : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl → AllocatorContract J (tierCAllocatorPlacement mpl)) (γ : GhostName)
    (entry s0 : State) (children : List (List UInt8 × TierCAllocation))
    (data out tp brkStart : BitVec 64) (capacity index : Nat) (b : MallocngBudget)
    (ivs : List (BitVec 64 × Nat))
    (hchildren : ∀ child ∈ children, child.2.capacity < 2^64)
    (hfit : children.length ≤ capacity) (hcap : 24 * capacity < 2^64) (hi : index < 10)
    (bytes : List UInt8) (e : DecodeError) (he : decodeVecU8 bytes = .error e)
    (hc : heapU8ErrorCode index = e.code)
    (hpc : s0.pc = nestedPl13.base + 408#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hfp : s0.readReg64 .fp = s0.sp + 80#64)
    (hx19 : s0.readReg64 .x19 = out)
    (hx27 : s0.readReg64 .x27 = entry.readReg64 .x27)
    (hx28 : s0.readReg64 .x28 = entry.readReg64 .x28)
    (hv : calleeSavedVRegs s0 = calleeSavedVRegs entry)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem) :
    let A := mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
    SepWP (nestedPC13.rebase nestedPl13.base (fun _ => none)) (entry.readReg64 .lr) s0
      (nestedDecodeChildErrorSaved s0.sp entry data capacity children.length index ∗
        nestedDecodedChildren J γ data children ∗ nestedDecodedOuter J γ data capacity children.length ∗
        memRegion out 40 ∗ pointsToBytesRO (nestedMpl.ρ nestedErrorTableSym) alloyRlpTierCHeapPlacedData5 ∗
        MallocngEnv J γ A tp brkStart b ivs s0 ∗ stackFrameAt s0.sp mallocngStackBytes)
      (fun sf Q => sf.readReg64 .x0 = BitVec.ofNat 64 (e.code) ∧
        sf.sp = s0.sp + 160#64 ∧ CalleeSavedPreserved entry sf ∧ MallocngProcPreserved s0 sf ∧
        MallocngCallAccounting 0 0 s0 sf ∧
        (Q ⊢ memRegion s0.sp 160 ∗ pointsToBytes out
          ((heapRecord 0 0 { error := e.code }).map UInt8.toBitVec) ∗
          pointsToBytesRO (nestedMpl.ρ nestedErrorTableSym) alloyRlpTierCHeapPlacedData5 ∗
          MallocngPostEnv J γ A tp brkStart (nestedDecodedErrorBudget capacity children b) ivs s0 sf ∗
          stackFrameAt s0.sp mallocngStackBytes)) := by
  simpa only [nestedDecode_child_error_table bytes e index he hi hc] using
    nestedVec_child_error_cleanup_return hAlloc γ entry s0 children data out tp brkStart
      capacity index b ivs hchildren hfit hcap hi hpc hrun hsp hfp hx19 hx27 hx28 hv hcl

end CaseStudies.AlloyRlp.Proofs
