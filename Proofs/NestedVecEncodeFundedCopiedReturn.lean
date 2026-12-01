module

public import CaseStudies.AlloyRlp.Proofs.NestedVecEncodeFundedOutput

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Actual first size pass, funded output malloc, canonical writes and complete temporary cleanup/return. -/
theorem nestedVec_encode_funded_copied_return_nonempty [RlpTierCHeapPlaced]
    (hAlloc : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl → AllocatorContract mallocngIface (tierCAllocatorPlacement mpl))
    (h : HeapContext) (n : TierCFundingProfile) (sInit : State) (γ : GhostName)
    (entry s0 : State) (children : List (List UInt8 × BitVec 64))
    (out copy tp brkStart : BitVec 64) (b : MallocngBudget)
    (ivs : List (BitVec 64 × Nat)) (hne : children ≠ []) (hb : 24 * children.length < 2^64)
    (hchildren : ∀ child ∈ children,
      child.1.length < 2^64 ∧ byteListPayloadLength child.1 < 2^64)
    (hsize : headerLength ⟨true, nestedListPayloadLength (children.map Prod.fst)⟩ +
      nestedListPayloadLength (children.map Prod.fst) < 2^63)
    (hreq : headerLength ⟨true, nestedListPayloadLength (children.map Prod.fst)⟩ +
      nestedListPayloadLength (children.map Prod.fst) ≤ tierCFundingMaxRequest n)
    (hwf : (MallocngFreeableBlock mallocngIface γ).pureWf copy (24 * children.length)) (hcopy : copy ≠ 0#64)
    (hpc : s0.pc = nestedPl15.base + 52#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hfp : s0.readReg64 .fp = s0.sp + 80#64)
    (hx19 : s0.readReg64 .x19 = out)
    (hv : calleeSavedVRegs s0 = calleeSavedVRegs entry)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem)
    (hf : TierCFundingResourcesFit h n sInit)
    (hcost : b.peakCost ≤ tierCFundingPeakCost h n) (hcount : b.peakCount ≤ tierCFundingPeakCount h n)
    (hconserve : physPlusRw s0 = physPlusRw sInit)
    (hcover : HeapRwCover sInit.mem s0.mem ivs)
    (hmapped : ∀ a, (s0.mem.perm a).mapped = true → MallocngInIntervals (h.staticIvs ++ ivs) a) :
    let A := mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
    let size := headerLength ⟨true, nestedListPayloadLength (children.map Prod.fst)⟩ +
      nestedListPayloadLength (children.map Prod.fst)
    let b' := mallocngFreeBudget false (24 * children.length)
      (nestedInputFreeBudget (children.map Prod.fst) (mallocngAllocBudget true size b))
    SepWP (nestedPC15.rebase nestedPl15.base (fun _ => none)) (entry.readReg64 .lr) s0
      (nestedEncodeCopiedSaved s0.sp entry copy children.length ∗ memRegion out 40 ∗
        nestedInputCopied mallocngIface γ copy children ∗ mallocngIface.Block γ copy (24 * children.length) ∗
        MallocngEnv mallocngIface γ A tp brkStart b ivs s0 ∗ stackFrameAt s0.sp mallocngStackBytes)
      (fun sf Q => sf.readReg64 .x0 = 0#64 ∧ sf.sp = s0.sp + 176#64 ∧
        CalleeSavedPreserved entry sf ∧ MallocngProcPreserved s0 sf ∧
        ∃ data : BitVec 64, data ≠ 0#64 ∧ 16 ∣ data.toNat ∧ data.toNat + size < 2^64 ∧
          (Q ⊢ memRegion s0.sp 176 ∗
            pointsToBytes out ((heapRecord data.toNat size
              (encodeVecVecU8Result (children.map Prod.fst))).map UInt8.toBitVec) ∗
            pointsToBytes data ((encodeVecVecU8 (children.map Prod.fst)).map UInt8.toBitVec) ∗
            mallocngIface.Block γ data size ∗ MallocngPostEnv mallocngIface γ A tp brkStart b' ivs s0 sf ∗
            stackFrameAt s0.sp mallocngStackBytes))
      (fun _ => ⌜False⌝) := by
  dsimp only
  let size := headerLength ⟨true, nestedListPayloadLength (children.map Prod.fst)⟩ +
    nestedListPayloadLength (children.map Prod.fst)
  have hsizepass := nestedVec_encode_size_nonempty s0 children copy hne hb hchildren hsize
    hpc hrun hsp hcl
  dsimp only at hsizepass
  have hp := SepWP.mono hsizepass (fun _ _ _ _ hx => hx)
    (oom' := fun _ => ⌜False⌝)
    (by wp_close_oom_default)
  apply MultiPlacedLib.seq_codeLoaded (mid := nestedMpl.base 22) hcl
  refine SepWP.bind_sepPost hp
    (F := memRegion s0.sp 24 ∗ ((s0.sp + 24#64) ↦₆₄ BitVec.ofNat 64 children.length) ∗
      memRegion (s0.sp + 48#64) 32 ∗ nestedEncodeSaveSlots s0.sp entry ∗ memRegion out 40 ∗
      nestedInputCopyTokens mallocngIface γ copy children ∗ mallocngIface.Block γ copy (24 * children.length) ∗
      MallocngEnv mallocngIface γ (mallocngAddrsOfPlacement
        (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))) tp brkStart b ivs s0 ∗
      stackFrameAt s0.sp mallocngStackBytes) ?_ ?_
  · rw [nestedInputCopied_length]
    unfold nestedEncodeCopiedSaved
    sep_entail
  · intro sm hpcm hrunm hm
    rcases hm with ⟨hvm, h0m, h21m, hlrm, hspm, hfpm, h19m, _, h23m, h24m, h25m, hhighm⟩
    have hprocm : MallocngProcPreserved s0 sm := hhighm.2.2.2.2
    have hvecm : calleeSavedVRegs sm = calleeSavedVRegs entry := hhighm.2.2.2.1.trans hv
    apply SepWP.done hpcm hrunm
    intro hclm
    have htail := nestedVec_encode_output_funded_return_nonempty hAlloc h n sInit γ entry sm children
      out copy tp brkStart b ivs hne hb hchildren hsize hreq hwf hcopy hpcm hrunm
      (by simpa only [State.spAligned, hspm] using hsp)
      (by rw [hfpm, hfp, hspm]) h0m (h19m.trans hx19) h21m h23m h24m h25m hlrm hvecm hclm hf hcost hcount
      (by unfold physPlusRw; rw [hvm.2.2.2.2.1, rwBytes_congr (congrFun hvm.2.1)]; exact hconserve)
      (heapRwCover_of_perm _ _ _ ivs hcover (congrFun hvm.2.1))
      (by simpa only [hvm.2.1] using hmapped)
    dsimp only at htail
    refine SepWP.mono (SepWP.weaken_pre ?_ htail) ?_ ?_
    · rw [hspm, ← heapVecU8_env_prefix mallocngIface γ _ tp brkStart b ivs s0 sm hprocm hvm.2.2.1,
        nestedInputCopied_length]
      unfold nestedEncodeCopiedSaved
      sep_entail
    · intro sf Q hpcf hrunf hf
      rcases hf with ⟨h0f, hspf, hcsf, hprocf, data, hdata, hdalign, hdwrap, hQ⟩
      have hproc : MallocngProcPreserved s0 sf := by unfold MallocngProcPreserved at *; simp_all
      refine ⟨h0f, by simpa only [hspm] using hspf, hcsf, hproc,
        data, hdata, hdalign, hdwrap, ?_⟩
      rw [heapVecU8_postEnv_prefix mallocngIface γ _ tp brkStart
        (mallocngFreeBudget false (24 * children.length)
          (nestedInputFreeBudget (children.map Prod.fst) (mallocngAllocBudget true size b)))
        ivs s0 sm sf hvm.2.1, hspm] at hQ
      exact hQ
    · intro sf R hs ho
      exact ho

end CaseStudies.AlloyRlp.Proofs
