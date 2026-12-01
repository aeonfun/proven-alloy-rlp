module

public import CaseStudies.AlloyRlp.Proofs.NestedVecEncodeOutputMalloc

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Complete actual nonempty encoder after owned-copy return: first length
pass, exact output stock malloc, second size pass, all canonical writes,
result stores, temporary cleanup and ABI return. The only terminal outcome
is the real output malloc's OOM, transported across its allocation-free prefix. -/
theorem nestedVec_encode_copied_return_nonempty [RlpTierCHeapPlaced] {J : MallocngIface}
    (hAlloc : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl → AllocatorContract J (tierCAllocatorPlacement mpl)) (γ : GhostName)
    (entry s0 : State) (children : List (List UInt8 × BitVec 64))
    (out copy tp brkStart : BitVec 64) (b : MallocngBudget)
    (ivs : List (BitVec 64 × Nat)) (hne : children ≠ []) (hb : 24 * children.length < 2^64)
    (hchildren : ∀ child ∈ children,
      child.1.length < 2^64 ∧ byteListPayloadLength child.1 < 2^64)
    (hsize : headerLength ⟨true, nestedListPayloadLength (children.map Prod.fst)⟩ +
      nestedListPayloadLength (children.map Prod.fst) < 2^63)
    (hmax : headerLength ⟨true, nestedListPayloadLength (children.map Prod.fst)⟩ +
      nestedListPayloadLength (children.map Prod.fst) ≤ MallocngMaxAllocSize)
    (hwf : (MallocngFreeableBlock J γ).pureWf copy (24 * children.length)) (hcopy : copy ≠ 0#64)
    (hpc : s0.pc = nestedPl15.base + 52#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hfp : s0.readReg64 .fp = s0.sp + 80#64)
    (hx19 : s0.readReg64 .x19 = out)
    (hv : calleeSavedVRegs s0 = calleeSavedVRegs entry)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem) :
    let A := mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
    let size := headerLength ⟨true, nestedListPayloadLength (children.map Prod.fst)⟩ +
      nestedListPayloadLength (children.map Prod.fst)
    let b' := mallocngFreeBudget false (24 * children.length)
      (nestedInputFreeBudget (children.map Prod.fst) (mallocngAllocBudget true size b))
    SepWP (nestedPC15.rebase nestedPl15.base (fun _ => none)) (entry.readReg64 .lr) s0
      (nestedEncodeCopiedSaved s0.sp entry copy children.length ∗ memRegion out 40 ∗
        nestedInputCopied J γ copy children ∗ J.Block γ copy (24 * children.length) ∗
        MallocngEnv J γ A tp brkStart b ivs s0 ∗ stackFrameAt s0.sp mallocngStackBytes)
      (fun sf Q => sf.readReg64 .x0 = 0#64 ∧ sf.sp = s0.sp + 176#64 ∧
        CalleeSavedPreserved entry sf ∧ MallocngProcPreserved s0 sf ∧
        ∃ data : BitVec 64, data ≠ 0#64 ∧ 16 ∣ data.toNat ∧ data.toNat + size < 2^64 ∧
          (Q ⊢ memRegion s0.sp 176 ∗
            pointsToBytes out ((heapRecord data.toNat size
              (encodeVecVecU8Result (children.map Prod.fst))).map UInt8.toBitVec) ∗
            pointsToBytes data ((encodeVecVecU8 (children.map Prod.fst)).map UInt8.toBitVec) ∗
            J.Block γ data size ∗ MallocngPostEnv J γ A tp brkStart b' ivs s0 sf ∗
            stackFrameAt s0.sp mallocngStackBytes))
      (fun sf => ⌜MallocngOomCond Syscall.standard size b.peakCount s0 sf⌝) := by
  dsimp only
  let size := headerLength ⟨true, nestedListPayloadLength (children.map Prod.fst)⟩ +
    nestedListPayloadLength (children.map Prod.fst)
  have hsizepass := nestedVec_encode_size_nonempty s0 children copy hne hb hchildren hsize
    hpc hrun hsp hcl
  dsimp only at hsizepass
  have hp := SepWP.mono hsizepass (fun _ _ _ _ hx => hx)
    (oom' := fun sf => ⌜MallocngOomCond Syscall.standard size b.peakCount s0 sf⌝)
    (by wp_close_oom_default)
  apply MultiPlacedLib.seq_codeLoaded (mid := nestedMpl.base 22) hcl
  refine SepWP.bind_sepPost hp
    (F := memRegion s0.sp 24 ∗ ((s0.sp + 24#64) ↦₆₄ BitVec.ofNat 64 children.length) ∗
      memRegion (s0.sp + 48#64) 32 ∗ nestedEncodeSaveSlots s0.sp entry ∗ memRegion out 40 ∗
      nestedInputCopyTokens J γ copy children ∗ J.Block γ copy (24 * children.length) ∗
      MallocngEnv J γ (mallocngAddrsOfPlacement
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
    have htail := nestedVec_encode_output_malloc_return_nonempty hAlloc γ entry sm children
      out copy tp brkStart b ivs hne hb hchildren hsize hmax hwf hcopy hpcm hrunm
      (by simpa only [State.spAligned, hspm] using hsp)
      (by rw [hfpm, hfp, hspm]) h0m (h19m.trans hx19) h21m h23m h24m h25m hlrm hvecm hclm
    dsimp only at htail
    refine SepWP.mono (SepWP.weaken_pre ?_ htail) ?_ ?_
    · rw [hspm, ← heapVecU8_env_prefix J γ _ tp brkStart b ivs s0 sm hprocm hvm.2.2.1,
        nestedInputCopied_length]
      unfold nestedEncodeCopiedSaved
      sep_entail
    · intro sf Q hpcf hrunf hf
      rcases hf with ⟨h0f, hspf, hcsf, hprocf, data, hdata, hdalign, hdwrap, hQ⟩
      have hproc : MallocngProcPreserved s0 sf := by unfold MallocngProcPreserved at *; simp_all
      refine ⟨h0f, by simpa only [hspm] using hspf, hcsf, hproc,
        data, hdata, hdalign, hdwrap, ?_⟩
      rw [heapVecU8_postEnv_prefix J γ _ tp brkStart
        (mallocngFreeBudget false (24 * children.length)
          (nestedInputFreeBudget (children.map Prod.fst) (mallocngAllocBudget true size b)))
        ivs s0 sm sf hvm.2.1, hspm] at hQ
      exact hQ
    · intro sf R hs ho
      simp only [satisfies_pure_sepConj] at ho ⊢
      exact ⟨(heapVecU8_oom_prefix hprocm hvm.2.1).mp ho.1, ho.2⟩

end CaseStudies.AlloyRlp.Proofs
