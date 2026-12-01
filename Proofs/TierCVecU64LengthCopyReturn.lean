module

public import CaseStudies.AlloyRlp.Proofs.TierCVecU64LengthCopy
public import CaseStudies.AlloyRlp.Proofs.HeapVecU8GrowingLoop

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Every instruction after a successful initial allocation: borrowed-source
memcpy, all-value length loop, actual stock free, enclosing list length, full
frame/ABI restoration and RET. The copy's token and bytes are consumed once. -/
theorem tierCVecU64_length_copy_free_return [RlpTierCHeapPlaced] {J : MallocngIface}
    (hAlloc : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl → AllocatorContract J (tierCAllocatorPlacement mpl)) (γ : GhostName)
    (entry s0 : State) (values : List (BitVec 64)) (input data tp brkStart : BitVec 64)
    (b : MallocngBudget) (ivs : List (BitVec 64 × Nat))
    (hne : values ≠ []) (hb : 8 * values.length < 2^64)
    (hpayload : u64PayloadLength values < 2^64)
    (hdata : data ≠ 0#64) (halign : 16 ∣ data.toNat)
    (hwrap : data.toNat + 8 * values.length < 2^64)
    (hpc : s0.pc = nestedPl17.base + 68#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx0 : s0.readReg64 .x0 = data)
    (hx19 : s0.readReg64 .x19 = BitVec.ofNat 64 (8 * values.length))
    (hx21 : s0.readReg64 .x21 = input)
    (hx22 : s0.readReg64 .x22 = BitVec.ofNat 64 values.length)
    (hstable : tierCWordLengthEntryStable entry s0)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem) :
    let A := mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
    let b' := mallocngFreeBudget false (8 * values.length) b
    SepWP (nestedPC17.rebase nestedPl17.base (fun _ => none)) (entry.readReg64 .lr) s0
      ((memRegion data (8 * values.length) ∗ inputBytes input (u64Slice values)) ∗
        J.Block γ data (8 * values.length) ∗
        MallocngEnv J γ A tp brkStart b ivs s0 ∗ stackFrameAt s0.sp mallocngStackBytes ∗
        tierCWordLengthSaved s0.sp entry)
      (fun sf Q =>
        sf.readReg64 .x0 = BitVec.ofNat 64
          (headerLength ⟨true, u64PayloadLength values⟩ + u64PayloadLength values) ∧
        sf.sp = s0.sp + 48#64 ∧ CalleeSavedPreserved entry sf ∧
        MallocngProcPreserved s0 sf ∧ MallocngCallAccounting 0 0 s0 sf ∧
        (Q ⊢ inputBytes input (u64Slice values) ∗ memRegion s0.sp 48 ∗
          MallocngPostEnv J γ A tp brkStart b' ivs s0 sf ∗
          stackFrameAt s0.sp mallocngStackBytes)) := by
  dsimp only
  have hcopy := tierCVecU64_length_copy s0 values input data hne hb hdata
    hpc hrun hsp hx0 hx19 hx21 hx22 hcl
  apply MultiPlacedLib.seq_codeLoaded (mid := nestedPl17.base + 108#64) hcl
  refine SepWP.bind_sepPost hcopy
    (F := J.Block γ data (8 * values.length) ∗
      MallocngEnv J γ (mallocngAddrsOfPlacement
        (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))) tp brkStart b ivs s0 ∗
      stackFrameAt s0.sp mallocngStackBytes ∗ tierCWordLengthSaved s0.sp entry)
    (by sep_entail) ?_
  intro sm hpcm hrunm hm
  rcases hm with ⟨hvm, hspm, h8m, h9m, h19m, h20m, h21m, h22m, hstablem⟩
  have hprocm : MallocngProcPreserved s0 sm := hstablem.2.2.2.2.2.2.2
  have hent : tierCWordLengthEntryStable entry sm := by
    unfold tierCWordLengthEntryStable MallocngProcPreserved at *
    simp_all
  apply SepWP.done hpcm hrunm
  intro hclm
  have htail := tierCVecU64_length_loop_free_return hAlloc γ entry sm values data tp brkStart b ivs
    hne hb hpayload hdata halign hwrap hpcm hrunm
    (by simpa only [State.spAligned, hspm] using hsp)
    h8m h9m h19m h20m h21m h22m hent hclm
  dsimp only at htail
  refine SepWP.mono (SepWP.weaken_pre ?_
    (heapVecU8_frame (F := inputBytes input (u64Slice values)) htail)) ?_
  · rw [hspm, ← heapVecU8_env_prefix J γ _ tp brkStart b ivs s0 sm hprocm hvm.2.2.1]
    sep_entail
  · intro sf Q hpcf hrunf hf
    rcases hf with ⟨Q', ⟨h0f, hspf, hcsf, hprocf, haccount, hQ'⟩, hQ⟩
    have hproc : MallocngProcPreserved s0 sf := by
      unfold MallocngProcPreserved at *
      simp_all
    refine ⟨h0f, by simpa only [hspm] using hspf, hcsf, hproc,
      heapVecU8_callAccounting_prefix hprocm hvm.2.1 haccount, ?_⟩
    rw [heapVecU8_postEnv_prefix J γ _ tp brkStart
      (mallocngFreeBudget false (8 * values.length) b) ivs s0 sm sf hvm.2.1, hspm] at hQ'
    apply Entails.trans hQ
    apply Entails.trans (sepConj_mono_left hQ')
    sep_entail

end CaseStudies.AlloyRlp.Proofs
