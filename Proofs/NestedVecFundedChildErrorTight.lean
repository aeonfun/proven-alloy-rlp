module

public import CaseStudies.AlloyRlp.Proofs.NestedVecFundedChildErrorComplete
public import CaseStudies.AlloyRlp.Proofs.NestedVecFundedDecodedLayout
public import CaseStudies.AlloyRlp.Proofs.NestedVecErrorContinuationReviewed
public import CaseStudies.AlloyRlp.Proofs.NestedVecLoopLocals

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- A failed child at any actual outer iteration runs through the real BL,
all child scalar/header/growth/error paths, all accepted-child frees, the grown
outer free and full160-byte ABI RET. Only reachable child stock OOM remains
internal, and the original input and entire shared scratch are returned. -/
theorem nestedVec_child_error_complete_tight_funded [RlpTierCHeapPlaced] (h : HeapContext)
    (hAlloc : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl → AllocatorContract mallocngIface (tierCAllocatorPlacement mpl))
    (global : HeapContext) (n : Nat) (sInit : State)
    (entry s0 : State) (bytes : List UInt8) (e : DecodeError) (he : decodeVecU8 bytes = .error e)
    (children : List (List UInt8 × TierCAllocation)) (p data out : BitVec 64) (capacity : Nat)
    (hchildren : ∀ child ∈ children, child.2.capacity < 2^64)
    (hroom : children.length ≤ capacity) (hcap : 24 * capacity < 2^64)
    (hcount : bytes.length ≤ n) (hb : bytes.length < 2^64) (hfit : p.toNat + bytes.length ≤ 2^64)
    (hpc : s0.pc = nestedPl13.base + 396#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hfp : s0.readReg64 .fp = s0.sp + 80#64)
    (hx19 : s0.readReg64 .x19 = out)
    (hx27 : s0.readReg64 .x27 = entry.readReg64 .x27)
    (hx28 : s0.readReg64 .x28 = entry.readReg64 .x28)
    (hv : calleeSavedVRegs s0 = calleeSavedVRegs entry)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem)
    (hResources : TierCNestedDecodeResourcesFit global n sInit)
    (hbaseCount : heapPeakCount h ≤ tierCPeakCount global n)
    (hbaseCost : heapPeakCost h bytes.length ≤ tierCPeakCost global n)
    (hconserve : physPlusRw s0 = physPlusRw sInit)
    (hcover : HeapRwCover sInit.mem s0.mem h.dynamicIvs)
    (hmapped : ∀ a, (s0.mem.perm a).mapped = true → MallocngInIntervals (global.staticIvs ++ h.dynamicIvs) a) :
    let A := mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
    SepWP (nestedPC13.rebase nestedPl13.base (fun _ => none)) (entry.readReg64 .lr) s0
      ((inputBytes p bytes ∗ memRegion (s0.sp - 224#64) 224 ∗ memRegion (s0.sp + 48#64) 32 ∗
        ((s0.sp + 32#64) ↦₆₄ p) ∗ ((s0.sp + 40#64) ↦₆₄ BitVec.ofNat 64 bytes.length) ∗
        MallocngEnv mallocngIface h.γ A h.tp h.brkStart h.budget h.dynamicIvs s0 ∗
        stackFrameAt (s0.sp - 224#64) mallocngStackBytes) ∗
        memRegion s0.sp 8 ∗ ((s0.sp + 8#64) ↦₆₄ BitVec.ofNat 64 capacity) ∗
        ((s0.sp + 16#64) ↦₆₄ data) ∗ ((s0.sp + 24#64) ↦₆₄ BitVec.ofNat 64 children.length) ∗
        nestedVecSaved s0.sp entry ∗ nestedDecodedChildren mallocngIface h.γ data children ∗
        nestedDecodedOuterTight h.γ data capacity children.length ∗ memRegion out 40 ∗
        pointsToBytesRO (nestedMpl.ρ nestedErrorTableSym) alloyRlpTierCHeapPlacedData5)
      (fun sf Q => sf.readReg64 .x0 = BitVec.ofNat 64 e.code ∧ sf.sp = s0.sp + 160#64 ∧
        CalleeSavedPreserved entry sf ∧ MallocngProcPreserved s0 sf ∧
        ∃ budget : MallocngBudget, HeapBudgetPost { h with iface := mallocngIface } bytes.length 0 budget ∧
          (Q ⊢ inputBytes p bytes ∗ memRegion s0.sp 160 ∗
            memRegion (s0.sp - 224#64) 224 ∗ pointsToBytes out
              ((heapRecord 0 0 { error := e.code }).map UInt8.toBitVec) ∗
            pointsToBytesRO (nestedMpl.ρ nestedErrorTableSym) alloyRlpTierCHeapPlacedData5 ∗
            MallocngPostEnv mallocngIface h.γ A h.tp h.brkStart
              (nestedDecodedErrorBudget capacity children budget) h.dynamicIvs s0 sf ∗
            stackFrameAt (s0.sp - 224#64) mallocngStackBytes))
      := by
  dsimp only
  have hp := nestedVec_child_error_complete_funded h hAlloc global n sInit entry s0 bytes e he children
    p data out capacity hchildren hroom hcap hcount hb hfit hpc hrun hsp hfp hx19 hx27 hx28 hv hcl
    hResources hbaseCount hbaseCost hconserve hcover hmapped
  dsimp only at hp
  refine SepWP.weaken_pre ?_ hp
  have hForget := nestedDecodedOuterTight_to_outer h.γ data capacity children.length
  let F : SepProp :=
    ((inputBytes p bytes ∗ memRegion (s0.sp - 224#64) 224 ∗ memRegion (s0.sp + 48#64) 32 ∗
      ((s0.sp + 32#64) ↦₆₄ p) ∗ ((s0.sp + 40#64) ↦₆₄ BitVec.ofNat 64 bytes.length) ∗
      MallocngEnv mallocngIface h.γ
        (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl)))
        h.tp h.brkStart h.budget h.dynamicIvs s0 ∗ stackFrameAt (s0.sp - 224#64) mallocngStackBytes) ∗
      memRegion s0.sp 8 ∗ ((s0.sp + 8#64) ↦₆₄ BitVec.ofNat 64 capacity) ∗
      ((s0.sp + 16#64) ↦₆₄ data) ∗ ((s0.sp + 24#64) ↦₆₄ BitVec.ofNat 64 children.length) ∗
      nestedVecSaved s0.sp entry ∗ nestedDecodedChildren mallocngIface h.γ data children ∗ memRegion out 40 ∗
      pointsToBytesRO (nestedMpl.ρ nestedErrorTableSym) alloyRlpTierCHeapPlacedData5)
  refine Entails.trans (Q := nestedDecodedOuterTight h.γ data capacity children.length ∗ F) ?_
    (Entails.trans (sepConj_mono_left hForget) ?_)
  all_goals dsimp only [F]; sep_entail

end CaseStudies.AlloyRlp.Proofs
