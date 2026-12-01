module

public import CaseStudies.AlloyRlp.Proofs.NestedVecFundedLoopReturn
public import CaseStudies.AlloyRlp.Proofs.NestedVecFundedSuccessDecoded
public import CaseStudies.AlloyRlp.Proofs.NestedVecDecodeModel

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Every successful outer payload executes from the actual loop entry to
RET, including all allocations and the real same-buffer collection. Original
input, the whole160-byte frame and all1248shared scratch bytes return, with
the exact allocation history and every child/outer token and spare region. -/
theorem nestedVec_loop_success_funded_post [RlpTierCHeapPlaced] (γ : GhostName)
    (h : HeapContext) (n : Nat) (sInit entry s0 : State)
    (fuel : Nat) (bytes : List UInt8) (values : List (List UInt8))
    (ho : decodeVecU8Items fuel bytes = .ok values)
    (children : List (List UInt8 × TierCAllocation))
    (p oldData out tp brkStart : BitVec 64) (total suffix : Nat)
    (b : MallocngBudget) (ivs : List (BitVec 64 × Nat))
    (hfit : TierCNestedDecodeResourcesFit h n sInit) (hne : bytes ≠ [])
    (htotal : children.length + ((children.map Prod.fst).map List.length).sum + bytes.length ≤ n) (hb : bytes.length < 2^64)
    (hcount : suffix ≤ total)
    (hpc : s0.pc = nestedPl13.base + 396#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hfp : s0.readReg64 .fp = s0.sp + 80#64)
    (hx19 : s0.readReg64 .x19 = out) (hx20 : s0.readReg64 .x20 = 24#64)
    (hx21 : s0.readReg64 .x21 = BitVec.ofNat 64 total)
    (hx22 : s0.readReg64 .x22 = BitVec.ofNat 64 suffix)
    (hx27 : s0.readReg64 .x27 = entry.readReg64 .x27)
    (hx28 : s0.readReg64 .x28 = entry.readReg64 .x28)
    (hv : calleeSavedVRegs s0 = calleeSavedVRegs entry)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem)
    (hBudget : NestedVecBudgetState h n (children.map Prod.fst) b)
    (hconserve : physPlusRw s0 = physPlusRw sInit)
    (hcover : HeapRwCover sInit.mem s0.mem ivs)
    (hmapped : ∀ a, (s0.mem.perm a).mapped = true → MallocngInIntervals (h.staticIvs ++ ivs) a) :
    let A := mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
    let capacity := tierCVecCapacity 4 0 children.length
    let newCapacity := tierCVecCapacity 4 0 (children.length + values.length)
    SepWP (nestedPC13.rebase nestedPl13.base (fun _ => none)) (entry.readReg64 .lr) s0
      ((nestedVecLoopLocals s0.sp p oldData capacity children.length bytes.length ∗
        memRegion (s0.sp + 48#64) 32 ∗ inputBytes p bytes ∗
        nestedDecodedChildren mallocngIface γ oldData children ∗ nestedDecodedOuterTight γ oldData capacity children.length ∗
        memRegion (s0.sp - 224#64) 224 ∗ stackFrameAt (s0.sp - 224#64) mallocngStackBytes ∗
        MallocngEnv mallocngIface γ A tp brkStart b ivs s0) ∗
        memRegion s0.sp 8 ∗ memRegion out 40 ∗ nestedVecSaved s0.sp entry)
      (fun sf Q => sf.readReg64 .x0 = 0#64 ∧ sf.sp = s0.sp + 160#64 ∧
        CalleeSavedPreserved entry sf ∧ MallocngProcPreserved s0 sf ∧
        ∃ (data : BitVec 64) (after : List (List UInt8 × TierCAllocation)),
          after.map Prod.fst = values ∧
          (∀ child ∈ after, child.2.capacity = tierCVecCapacity 8 0 child.1.length ∧
            (child.2.capacity = 0 → child.2.data = 1#64)) ∧
          (Q ⊢ inputBytes p bytes ∗ memRegion s0.sp 160 ∗
            memRegion (s0.sp - 224#64) 224 ∗ stackFrameAt (s0.sp - 224#64) mallocngStackBytes ∗
            pointsToBytes out ((heapRecord data.toNat newCapacity
              ⟨tierCNestedRecords ((children ++ after).map Prod.fst) ((children ++ after).map Prod.snd),
                children.length + values.length, total - suffix, 0⟩).map UInt8.toBitVec) ∗
            pointsToBytes data ((tierCNestedRecords ((children ++ after).map Prod.fst)
              ((children ++ after).map Prod.snd)).map UInt8.toBitVec) ∗
            nestedDecodedOuter mallocngIface γ data newCapacity (children.length + values.length) ∗
            nestedDecodedTokens mallocngIface γ (children ++ after) ∗
            MallocngPostEnv mallocngIface γ A tp brkStart (nestedVecRunBudget children.length values b) ivs s0 sf))
      := by
  dsimp only
  have hp := nestedVec_loop_success_return_funded γ h n sInit entry s0 fuel bytes values ho children
    p oldData out tp brkStart total suffix b ivs hfit hne htotal hb hcount hpc hrun hsp hfp
    hx19 hx20 hx21 hx22 hx27 hx28 hv hcl hBudget hconserve hcover hmapped
  dsimp only at hp
  refine SepWP.mono hp ?_
  rintro sf Q _ _ ⟨h0f, hspf, hcsf, hprocf, hconf, roots, hcovf, hmapf, hno,
    data, after, hvalues, hshape, hQ⟩
  refine ⟨h0f, hspf, hcsf, hprocf, data, after, hvalues, hshape, Entails.trans hQ ?_⟩
  have hOuter := nestedDecodedOuterTight_to_outer γ data
    (tierCVecCapacity 4 0 (children.length + values.length)) (children.length + values.length)
  have hEnv : MallocngEnv mallocngIface γ
      (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl)))
      tp brkStart (nestedVecRunBudget children.length values b) roots sf ⊢
      MallocngPostEnv mallocngIface γ
      (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl)))
      tp brkStart (nestedVecRunBudget children.length values b) ivs s0 sf := by
    unfold MallocngPostEnv
    exact Entails.sepExists_right roots (Entails.pure_right hno (Entails.refl _))
  repeat' (first | exact hEnv | apply sepConj_mono hOuter | apply sepConj_mono_right)

end CaseStudies.AlloyRlp.Proofs
