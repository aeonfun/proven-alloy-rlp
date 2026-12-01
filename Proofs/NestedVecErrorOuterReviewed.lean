module

public import CaseStudies.AlloyRlp.Proofs.NestedVecErrorOuterFree
public import CaseStudies.AlloyRlp.Proofs.NestedVecErrorModel

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

/-- The actual outer stock-free/epilogue continuation returns exactly the
reviewed failed child's error, despite the distinct outer and Tier B tables.
The reachable ordinal bound follows from the model and is not assumed. -/
theorem nestedVec_error_outer_free_reviewed [RlpTierCHeapPlaced] {J : MallocngIface}
    (hAlloc : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl → AllocatorContract J (tierCAllocatorPlacement mpl)) (γ : GhostName)
    (entry s0 : State) (data out tp brkStart : BitVec 64) (capacity index : Nat)
    (b : MallocngBudget) (ivs : List (BitVec 64 × Nat)) (hi : index < 10)
    (bytes : List UInt8) (e : DecodeError) (he : decodeVecU8 bytes = .error e)
    (hc : heapU8ErrorCode index = e.code)
    (hpc : s0.pc = nestedMpl.base 21) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx0 : s0.readReg64 .x0 = data)
    (hlr : s0.readReg64 .lr = nestedPl13.base + 292#64)
    (hx19 : s0.readReg64 .x19 = out) (hx23 : s0.readReg64 .x23 = BitVec.ofNat 64 index)
    (hx27 : s0.readReg64 .x27 = entry.readReg64 .x27)
    (hx28 : s0.readReg64 .x28 = entry.readReg64 .x28)
    (hv : calleeSavedVRegs s0 = calleeSavedVRegs entry)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem) :
    let A := mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
    let budget := mallocngFreeBudget (data == 0#64) (24 * capacity) b
    SepWP (nestedPC13.rebase nestedPl13.base (fun _ => none)) (entry.readReg64 .lr) s0
      ((⌜(MallocngFreeableBlock J γ).pureWf data (24 * capacity)⌝ ∗
        (MallocngFreeableBlock J γ).interp data (24 * capacity) ∗
        MallocngEnv J γ A tp brkStart b ivs s0 ∗ stackFrameAt s0.sp mallocngStackBytes) ∗
        memRegion s0.sp 80 ∗ nestedVecSaved s0.sp entry ∗ memRegion out 40 ∗
        pointsToBytesRO (nestedMpl.ρ nestedErrorTableSym) alloyRlpTierCHeapPlacedData5)
      (fun sf Q => sf.readReg64 .x0 = BitVec.ofNat 64 (e.code) ∧
        sf.sp = s0.sp + 160#64 ∧ CalleeSavedPreserved entry sf ∧ MallocngProcPreserved s0 sf ∧
        MallocngCallAccounting 0 0 s0 sf ∧
        (Q ⊢ memRegion s0.sp 160 ∗ pointsToBytes out
          ((heapRecord 0 0 { error := e.code }).map UInt8.toBitVec) ∗
          pointsToBytesRO (nestedMpl.ρ nestedErrorTableSym) alloyRlpTierCHeapPlacedData5 ∗
          MallocngPostEnv J γ A tp brkStart budget ivs s0 sf ∗ stackFrameAt s0.sp mallocngStackBytes)) := by
  simpa only [nestedDecode_child_error_table bytes e index he hi hc] using
    nestedVec_error_outer_free_return hAlloc γ entry s0 data out tp brkStart capacity index b ivs hi
      hpc hrun hsp hx0 hlr hx19 hx23 hx27 hx28 hv hcl

end CaseStudies.AlloyRlp.Proofs
