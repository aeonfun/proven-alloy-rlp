module

public import CaseStudies.AlloyRlp.Proofs.TierCVecU64LengthCopyReturn
public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorLinearCall

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Fund the actual temporary malloc from the linear resource profile, then
execute the original copy, length, free and return instructions. -/
theorem tierCVecU64_length_linear_malloc_return [RlpTierCHeapPlaced]
    (hAlloc : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl → AllocatorContract mallocngIface (tierCAllocatorPlacement mpl)) (h : HeapContext) (γ : GhostName)
    (entry s0 : State) (values : List (BitVec 64)) (input tp brkStart : BitVec 64)
    (hne : values ≠ []) (hb : 8 * values.length < 2^64)
    (hpayload : u64PayloadLength values < 2^64)
    (hfit : TierCRawResourcesFit h values.length s0)
    (hpc : s0.pc = nestedMpl.base 22) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hx0 : s0.readReg64 .x0 = BitVec.ofNat 64 (8 * values.length))
    (hx19 : s0.readReg64 .x19 = BitVec.ofNat 64 (8 * values.length))
    (hx21 : s0.readReg64 .x21 = input)
    (hx22 : s0.readReg64 .x22 = BitVec.ofNat 64 values.length)
    (hlr : s0.readReg64 .lr = nestedPl17.base + 68#64)
    (hstable : tierCWordLengthEntryStable entry s0)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem) :
    let A := mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
    let request := 8 * values.length
    let b' := mallocngFreeBudget false request (mallocngAllocBudget true request h.budget)
    SepWP (nestedPC17.rebase nestedPl17.base (fun _ => none)) (entry.readReg64 .lr) s0
      ((MallocngEnv mallocngIface γ A tp brkStart h.budget h.dynamicIvs s0 ∗ stackFrameAt s0.sp mallocngStackBytes) ∗
        inputBytes input (u64Slice values) ∗ tierCWordLengthSaved s0.sp entry)
      (fun sf Q =>
        sf.readReg64 .x0 = BitVec.ofNat 64
          (headerLength ⟨true, u64PayloadLength values⟩ + u64PayloadLength values) ∧
        sf.sp = s0.sp + 48#64 ∧ CalleeSavedPreserved entry sf ∧
        MallocngProcPreserved s0 sf ∧
        MallocngCallAccounting 16 (MallocngStepBound request h.budget.peakCount) s0 sf ∧
        (Q ⊢ inputBytes input (u64Slice values) ∗ memRegion s0.sp 48 ∗
          MallocngPostEnv mallocngIface γ A tp brkStart b' h.dynamicIvs s0 sf ∗
          stackFrameAt s0.sp mallocngStackBytes)) := by
  dsimp only
  have hreq : (BitVec.ofNat 64 (8 * values.length)).toNat = 8 * values.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb]
  have hcall := tierCAllocator_malloc_linear_call
    (nestedPC17.rebase nestedPl17.base (fun _ => none))
    (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _) rfl
    hAlloc h values.length γ (BitVec.ofNat 64 (8 * values.length)) tp brkStart s0
    (by rw [hreq]; omega) hpc hrun hsp hx0 hcl hfit
  dsimp only at hcall
  rw [hreq, hlr] at hcall
  apply MultiPlacedLib.seq_codeLoaded (mid := nestedPl17.base + 68#64) hcl
  refine heapVecU8_seq_frame hcall ?_
  intro sm Q hpcm hrunm hm
  rcases hm with ⟨hspm, hcsm, _, hQ⟩
  apply SepWP.weaken_pre (sepConj_mono_left hQ)
  simp only [sepConj_assoc]
  apply SepWP.pure_elim
  rintro ⟨hdata, halign, hwrap, haccount⟩
  wp_conv_pre =>
    unfold MallocngPostEnv
    simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  apply SepWP.exists_elim
  intro ivsm
  apply SepWP.weaken_pre (P' :=
    ⌜MallocngNoOrphanMappings h.dynamicIvs ivsm s0.mem sm.mem⌝ ∗
      (mallocngIface.Block γ (sm.readReg64 .x0) (8 * values.length) ∗
        memRegion (sm.readReg64 .x0) (8 * values.length) ∗
        MallocngEnv mallocngIface γ (mallocngAddrsOfPlacement
          (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))) tp brkStart
          (mallocngAllocBudget true (8 * values.length) h.budget) ivsm sm ∗
        stackFrameAt s0.sp mallocngStackBytes ∗ inputBytes input (u64Slice values) ∗
        tierCWordLengthSaved s0.sp entry)) (by sep_entail)
  apply SepWP.pure_elim
  intro hno
  apply SepWP.done hpcm hrunm
  intro hclm
  have hprocm : MallocngProcPreserved s0 sm := haccount.1
  have hent : tierCWordLengthEntryStable entry sm := by
    unfold tierCWordLengthEntryStable CalleeSavedPreserved MallocngProcPreserved at *
    simp_all
  have htail := tierCVecU64_length_copy_free_return hAlloc γ entry sm values input
    (sm.readReg64 .x0) tp brkStart (mallocngAllocBudget true (8 * values.length) h.budget) ivsm
    hne hb hpayload hdata halign hwrap hpcm hrunm
    (by simpa only [State.spAligned, hspm] using hsp) rfl
    (hcsm.1.trans hx19) (hcsm.2.2.1.trans hx21) (hcsm.2.2.2.1.trans hx22) hent hclm
  dsimp only at htail
  refine SepWP.mono (SepWP.weaken_pre ?_ htail) ?_ (by wp_close_oom_default)
  · rw [hspm]
    sep_entail
  · intro sf R hpcf hrunf hf
    rcases hf with ⟨h0f, hspf, hcsf, hprocf, haccf, hR⟩
    have hproc : MallocngProcPreserved s0 sf := by
      unfold MallocngProcPreserved at *
      simp_all
    have hacc : MallocngCallAccounting 16 (MallocngStepBound (8 * values.length) h.budget.peakCount) s0 sf :=
      ⟨hproc, by simpa using MallocngMappedDelta.trans haccount.2 haccf.2⟩
    refine ⟨h0f, by simpa only [hspm] using hspf, hcsf, hproc, hacc, ?_⟩
    apply Entails.trans hR
    rw [hspm]
    have henv := heapVecU8_postEnv_trans mallocngIface γ
      (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl)))
      tp brkStart (mallocngFreeBudget false (8 * values.length)
        (mallocngAllocBudget true (8 * values.length) h.budget)) h.dynamicIvs ivsm s0 sm sf hno
    exact sepConj_mono_right (sepConj_mono_right (sepConj_mono_left henv))

end CaseStudies.AlloyRlp.Proofs
