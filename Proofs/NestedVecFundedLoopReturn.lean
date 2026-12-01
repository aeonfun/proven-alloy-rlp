module

public import CaseStudies.AlloyRlp.Proofs.NestedVecFundedLoop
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
theorem nestedVec_loop_success_return_funded [RlpTierCHeapPlaced] (γ : GhostName)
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
        CalleeSavedPreserved entry sf ∧ MallocngProcPreserved s0 sf ∧ physPlusRw sf = physPlusRw sInit ∧
        ∃ roots : List (BitVec 64 × Nat), HeapRwCover sInit.mem sf.mem roots ∧
          (∀ a, (sf.mem.perm a).mapped = true → MallocngInIntervals (h.staticIvs ++ roots) a) ∧
          MallocngNoOrphanMappings ivs roots s0.mem sf.mem ∧ ∃ (data : BitVec 64) (after : List (List UInt8 × TierCAllocation)),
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
            nestedDecodedOuterTight γ data newCapacity (children.length + values.length) ∗
            nestedDecodedTokens mallocngIface γ (children ++ after) ∗
            MallocngEnv mallocngIface γ A tp brkStart (nestedVecRunBudget children.length values b) roots sf))
      := by
  dsimp only
  have hl := nestedVec_growing_loop_funded γ h n sInit fuel bytes values ho s0 children
    p oldData tp brkStart b ivs hfit hne htotal hb hpc hrun hsp hfp hx20 hcl hBudget hconserve hcover hmapped
  dsimp only at hl
  apply MultiPlacedLib.seq_codeLoaded (mid := nestedPl13.base + 528#64) hcl
  refine heapVecU8_seq_frame hl ?_
  intro sm Q hpcm hrunm hm
  rcases hm with ⟨h24m, hstablem, hconm, roots, hcovm, hmapm, hnom, data, after, hvalues, hshape, hQ⟩
  have hlen : after.length = values.length := by
    simpa only [List.length_map] using congrArg List.length hvalues
  have hall : (children ++ after).length = children.length + values.length := by simp [hlen]
  have hspm := hstablem.1
  have h19m : sm.readReg64 .x19 = out := by unfold nestedVecLoopStable at hstablem; simp_all
  have h21m : sm.readReg64 .x21 = BitVec.ofNat 64 total := by unfold nestedVecLoopStable at hstablem; simp_all
  have h22m : sm.readReg64 .x22 = BitVec.ofNat 64 suffix := by unfold nestedVecLoopStable at hstablem; simp_all
  have h27m : sm.readReg64 .x27 = entry.readReg64 .x27 := by unfold nestedVecLoopStable at hstablem; simp_all
  have h28m : sm.readReg64 .x28 = entry.readReg64 .x28 := by unfold nestedVecLoopStable at hstablem; simp_all
  have hvm : calleeSavedVRegs sm = calleeSavedVRegs entry := by unfold nestedVecLoopStable at hstablem; simp_all
  have hsize := nestedVec_items_size fuel bytes values ho
  have hnum := hfit.1
  change 64 * n + 256 ≤ 0x7fffffffffffeffe at hnum
  have hcapbounds := tierCVecCapacity_fresh_bounds 4 (by decide) (children.length + values.length)
  apply SepWP.done hpcm hrunm
  intro _hclm
  have ht := nestedVec_success_decoded_return_tight γ entry sm (children ++ after) out
    (p + BitVec.ofNat 64 bytes.length) data (tierCVecCapacity 4 0 (children.length + values.length))
    total suffix (by omega) (by rw [hall]; omega) hcount hpcm hrunm
    (by simpa only [State.spAligned, hspm] using hsp) h19m h21m h22m
    (by simpa only [hall] using h24m) h27m h28m hvm
  refine SepWP.mono (SepWP.weaken_pre ?_ (SepWP.frame_sepPost ht
    (F := inputBytes p bytes ∗ memRegion (s0.sp - 224#64) 224 ∗
      stackFrameAt (s0.sp - 224#64) mallocngStackBytes ∗
      MallocngEnv mallocngIface γ (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement
        (tierCAllocatorPlacement nestedMpl))) tp brkStart
        (nestedVecRunBudget children.length values b) roots sm))) ?_ (by wp_close_oom_default)
  · apply Entails.trans (sepConj_mono_left hQ)
    rw [hspm, hall]
    sep_entail
  · intro sf R hpcf hrunf hf
    rcases hf with ⟨⟨hvmf, h0f, hspf, hcsf, hprocf⟩, hR⟩
    have hproc : MallocngProcPreserved s0 sf := by unfold nestedVecLoopStable MallocngProcPreserved at *; simp_all
    refine ⟨h0f, by simpa only [hspm] using hspf, hcsf, hproc,
      (by unfold physPlusRw; rw [hvmf.2.2.2.2.1, rwBytes_congr (congrFun hvmf.2.1)]; exact hconm),
      roots, heapRwCover_of_perm _ _ _ roots hcovm (congrFun hvmf.2.1),
      (by simpa only [hvmf.2.1] using hmapm),
      tierCAllocator_noOrphan_trans hnom
        (VerifiedLibraries.Mallocng.Proofs.LibcFreeH.noOrphanMappings_refl_of_perm_eq hvmf.2.1),
      data, after, hvalues, hshape, Entails.trans hR ?_⟩
    have he : MallocngEnv mallocngIface γ
        (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl)))
        tp brkStart (nestedVecRunBudget children.length values b) roots sm =
        MallocngEnv mallocngIface γ
        (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl)))
        tp brkStart (nestedVecRunBudget children.length values b) roots sf := by
      unfold MallocngEnv
      rw [hvmf.2.2.1, hprocf.2.2.1, hprocf.2.2.2.1]
    rw [hspm, hall]
    apply Entails.trans (Q :=
      (inputBytes p bytes ∗ memRegion s0.sp 160 ∗
        memRegion (s0.sp - 224#64) 224 ∗ stackFrameAt (s0.sp - 224#64) mallocngStackBytes ∗
        pointsToBytes out ((heapRecord data.toNat (tierCVecCapacity 4 0 (children.length + values.length))
          ⟨tierCNestedRecords ((children ++ after).map Prod.fst) ((children ++ after).map Prod.snd),
            children.length + values.length, total - suffix, 0⟩).map UInt8.toBitVec) ∗
        pointsToBytes data ((tierCNestedRecords ((children ++ after).map Prod.fst)
          ((children ++ after).map Prod.snd)).map UInt8.toBitVec) ∗
        nestedDecodedOuterTight γ data (tierCVecCapacity 4 0 (children.length + values.length))
          (children.length + values.length) ∗ nestedDecodedTokens mallocngIface γ (children ++ after)) ∗
        MallocngEnv mallocngIface γ (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement
          (tierCAllocatorPlacement nestedMpl))) tp brkStart
          (nestedVecRunBudget children.length values b) roots sm) (by sep_entail)
    exact Entails.trans (sepConj_mono_right (Entails.of_eq he)) (by sep_entail)

end CaseStudies.AlloyRlp.Proofs
