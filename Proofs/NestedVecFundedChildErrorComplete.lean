module

public import CaseStudies.AlloyRlp.Proofs.NestedVecFundedChildErrorCall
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
theorem nestedVec_child_error_complete_funded [RlpTierCHeapPlaced] (h : HeapContext)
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
        nestedDecodedOuter mallocngIface h.γ data capacity children.length ∗ memRegion out 40 ∗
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
  have hc := nestedVec_child_error_call_funded h hAlloc global n sInit s0 bytes e he p hcount hb hfit
    hpc hrun hsp hfp hcl hResources hbaseCount hbaseCost hconserve hcover hmapped
  dsimp only at hc
  apply MultiPlacedLib.seq_codeLoaded (mid := nestedPl13.base + 408#64) hcl
  refine heapVecU8_seq_frame hc ?_
  intro sm Q hpcm hrunm hm
  rcases hm with ⟨hspm, hcsm, hprocm, budget, index, hbudget, hi, hcode, hQ⟩
  apply SepWP.weaken_pre (sepConj_mono_left hQ)
  wp_conv_pre =>
    unfold MallocngPostEnv
    simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  apply SepWP.exists_elim
  intro ivsm
  refine SepWP.weaken_pre (P' := ⌜MallocngNoOrphanMappings h.dynamicIvs ivsm s0.mem sm.mem⌝ ∗
    ((nestedDecodeChildErrorSaved s0.sp entry data capacity children.length index ∗
      nestedDecodedChildren mallocngIface h.γ data children ∗
      nestedDecodedOuter mallocngIface h.γ data capacity children.length ∗
      memRegion out 40 ∗ pointsToBytesRO (nestedMpl.ρ nestedErrorTableSym) alloyRlpTierCHeapPlacedData5 ∗
      MallocngEnv mallocngIface h.γ (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement
        (tierCAllocatorPlacement nestedMpl))) h.tp h.brkStart budget ivsm sm ∗
      stackFrameAt s0.sp mallocngStackBytes) ∗
      inputBytes p bytes ∗ memRegion (s0.sp - 1248#64) 224)) ?_ ?_
  · unfold nestedDecodeChildErrorSaved
    apply Entails.trans (Q :=
      (memRegion (s0.sp - 224#64) 224 ∗ stackFrameAt (s0.sp - 224#64) mallocngStackBytes) ∗
      (⌜MallocngNoOrphanMappings h.dynamicIvs ivsm s0.mem sm.mem⌝ ∗
        inputBytes p bytes ∗ nestedChildErr (s0.sp + 48#64) (BitVec.ofNat 64 index) ∗
        memRegion (s0.sp + 32#64) 16 ∗ memRegion s0.sp 8 ∗
        ((s0.sp + 8#64) ↦₆₄ BitVec.ofNat 64 capacity) ∗ ((s0.sp + 16#64) ↦₆₄ data) ∗
        ((s0.sp + 24#64) ↦₆₄ BitVec.ofNat 64 children.length) ∗ nestedVecSaved s0.sp entry ∗
        nestedDecodedChildren mallocngIface h.γ data children ∗ nestedDecodedOuter mallocngIface h.γ data capacity children.length ∗
        memRegion out 40 ∗ pointsToBytesRO (nestedMpl.ρ nestedErrorTableSym) alloyRlpTierCHeapPlacedData5 ∗
        MallocngEnv mallocngIface h.γ (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement
          (tierCAllocatorPlacement nestedMpl))) h.tp h.brkStart budget ivsm sm)) (by sep_entail)
    rw [nestedVec_child_cleanup_scratch]
    sep_entail
  · apply SepWP.pure_elim
    intro hno
    apply SepWP.done hpcm hrunm
    intro hclm
    have hfpm : sm.readReg64 .fp = sm.sp + 80#64 := by
      unfold CalleeSavedPreserved at hcsm
      simp_all
    have h19m : sm.readReg64 .x19 = out := by unfold CalleeSavedPreserved at hcsm; simp_all
    have h27m : sm.readReg64 .x27 = entry.readReg64 .x27 := by unfold CalleeSavedPreserved at hcsm; simp_all
    have h28m : sm.readReg64 .x28 = entry.readReg64 .x28 := by unfold CalleeSavedPreserved at hcsm; simp_all
    have hvm : calleeSavedVRegs sm = calleeSavedVRegs entry := by unfold CalleeSavedPreserved at hcsm; simp_all
    have ht := nestedVec_child_error_cleanup_reviewed hAlloc h.γ entry sm children data out h.tp h.brkStart
      capacity index budget ivsm hchildren hroom hcap hi bytes e he hcode hpcm hrunm
      (by simpa only [State.spAligned, hspm] using hsp) hfpm h19m h27m h28m hvm hclm
    dsimp only at ht
    refine SepWP.mono (SepWP.weaken_pre ?_ (heapVecU8_frame ht
      (F := inputBytes p bytes ∗ memRegion (s0.sp - 1248#64) 224))) ?_ (by wp_close_oom_default)
    · rw [hspm]
      exact Entails.refl _
    · intro sf R hpcf hrunf hf
      rcases hf with ⟨_, ⟨h0f, hspf, hcsf, hprocf, _, hR⟩, hframe⟩
      have hproc : MallocngProcPreserved s0 sf := by unfold MallocngProcPreserved at *; simp_all
      refine ⟨h0f, by simpa only [hspm] using hspf, hcsf, hproc, budget, hbudget, Entails.trans hframe ?_⟩
      apply Entails.trans (sepConj_mono_left hR)
      have henv := heapVecU8_postEnv_trans mallocngIface h.γ
        (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl)))
        h.tp h.brkStart (nestedDecodedErrorBudget capacity children budget) h.dynamicIvs ivsm s0 sm sf hno
      rw [hspm]
      apply Entails.trans (Q :=
        (inputBytes p bytes ∗ memRegion s0.sp 160 ∗ pointsToBytes out
          ((heapRecord 0 0 { error := e.code }).map UInt8.toBitVec) ∗
          pointsToBytesRO (nestedMpl.ρ nestedErrorTableSym) alloyRlpTierCHeapPlacedData5 ∗
          (stackFrameAt s0.sp mallocngStackBytes ∗ memRegion (s0.sp - 1248#64) 224)) ∗
          MallocngPostEnv mallocngIface h.γ
            (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl)))
            h.tp h.brkStart (nestedDecodedErrorBudget capacity children budget) ivsm sm sf) (by sep_entail)
      apply Entails.trans (sepConj_mono_right henv)
      rw [← nestedVec_child_cleanup_scratch]
      sep_entail

end CaseStudies.AlloyRlp.Proofs
