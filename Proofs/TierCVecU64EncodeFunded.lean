module

public import CaseStudies.AlloyRlp.Proofs.TierCVecU64EncodeFundedInitial
public import CaseStudies.AlloyRlp.Proofs.TierCVecU64EncodeBudget
public import CaseStudies.AlloyRlp.Proofs.TierCVecU64EncodeFundedOutput

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Complete nonempty encoder with both actual funded stock malloc bodies.
The reviewed resource envelope supplies their funding; only the final free
uses the allocator contract. There is no terminal-OOM alternative. -/
theorem tierCVecU64_encode_funded [RlpTierCHeapPlaced]
    (hAlloc : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl → AllocatorContract mallocngIface (tierCAllocatorPlacement mpl)) (h : HeapContext)
    (s0 : State) (values : List (BitVec 64)) (input out tp brkStart : BitVec 64)
    (hne : values ≠ []) (hb : 8 * values.length < 2^63)
    (hsize : headerLength ⟨true, u64PayloadLength values⟩ + u64PayloadLength values < 2^63)
    (hpc : s0.pc = nestedPl14.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx0 : s0.readReg64 .x0 = input)
    (hx1 : s0.readReg64 .x1 = BitVec.ofNat 64 values.length) (hx2 : s0.readReg64 .x2 = out)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem)
    (hfit : TierCFundingResourcesFit h (tierCWordEncodeFundingProfile values.length) s0) :
    let A := mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
    let size := headerLength ⟨true, u64PayloadLength values⟩ + u64PayloadLength values
    let bcopy := mallocngAllocBudget true (8 * values.length) h.budget
    let bfinal := mallocngFreeBudget false (8 * values.length) (mallocngAllocBudget true size bcopy)
    SepWP (nestedPC14.rebase nestedPl14.base (fun _ => none)) (s0.readReg64 .lr) s0
      (memRegion (s0.sp - 144#64) 144 ∗ MallocngEnv mallocngIface h.γ A tp brkStart h.budget h.dynamicIvs s0 ∗
        stackFrameAt (s0.sp - 144#64) mallocngStackBytes ∗
        inputBytes input (u64Slice values) ∗ memRegion out 40)
      (fun sf Q => sf.readReg64 .x0 = 0#64 ∧ sf.sp = s0.sp ∧
        CalleeSavedPreserved s0 sf ∧ MallocngProcPreserved s0 sf ∧
        ∃ data : BitVec 64, data ≠ 0#64 ∧ 16 ∣ data.toNat ∧ data.toNat + size < 2^64 ∧
          (Q ⊢ memRegion (s0.sp - 144#64) 144 ∗ inputBytes input (u64Slice values) ∗
            pointsToBytes out ((heapRecord data.toNat size
              (encodeVecU64Result (values.map BitVec.toNat))).map UInt8.toBitVec) ∗
            pointsToBytes data ((encodeListU64 (values.map BitVec.toNat)).map UInt8.toBitVec) ∗
            mallocngIface.Block h.γ data size ∗ MallocngPostEnv mallocngIface h.γ A tp brkStart bfinal h.dynamicIvs s0 sf ∗
            stackFrameAt (s0.sp - 144#64) mallocngStackBytes))
      (fun _ => ⌜False⌝) := by
  dsimp only
  let size := headerLength ⟨true, u64PayloadLength values⟩ + u64PayloadLength values
  let bc := mallocngAllocBudget true (8 * values.length) h.budget
  have hsizes := tierCVecU64_encode_linear_sizes values hsize
  have hpeaks := tierCVecU64_encode_linear_copy_peaks h values.length
  have hinitial := tierCVecU64_encode_initial_funded h (tierCWordEncodeFundingProfile values.length) s0 h.γ s0 values
    input out tp brkStart h.budget h.dynamicIvs hne hb (by simp only [tierCFundingMaxRequest, tierCWordEncodeFundingProfile, tierCWordEncodeProfile]; omega)
    hsize hpc hrun hsp hx0 hx1 hx2 hcl hfit (Nat.le_max_left _ _) (Nat.le_max_left _ _)
    rfl (heapRwCover_refl _ _) hfit.2.2.1
  dsimp only at hinitial
  apply MultiPlacedLib.seq_codeLoaded (mid := nestedMpl.base 22) hcl
  apply SepWP.seq hinitial
  intro sm Q hpcm hrunm hm
  rcases hm with ⟨h0m, h22m, hlrm, hspm, hfpm, h19m, h21m, h24m,
    hhighm, hconm, hresm, ivsm, hcovm, hmapm, hno, copy, h20m, h23m, hcopy, halign, hwrap, hQ⟩
  apply SepWP.weaken_pre hQ
  apply SepWP.done hpcm hrunm
  intro hclm
  have hfpm' : sm.readReg64 .fp = sm.sp + 48#64 := by rw [hfpm, hspm]; bv_arith
  have hvm : calleeSavedVRegs sm = calleeSavedVRegs s0 := hhighm.2.2.2.2.1
  have hspal : sm.spAligned = true := by
    have hs := hsp
    simp only [State.spAligned, beq_iff_eq] at hs ⊢
    rw [hspm]; bv_arith
  have htail := tierCVecU64_encode_output_funded_return hAlloc h (tierCWordEncodeFundingProfile values.length) s0 h.γ s0 sm values out copy tp brkStart
    bc ivsm hne (by omega) hsize hsizes.2 hcopy halign hwrap hpcm hrunm hspal hfpm'
    h0m h19m h20m h21m h22m h23m h24m hlrm hvm hclm hfit hpeaks.1 hpeaks.2 hconm hcovm hmapm
  dsimp only at htail
  refine SepWP.mono (SepWP.weaken_pre ?_ (heapVecU8_frame htail
    (F := inputBytes input (u64Slice values)))) ?_ ?_
  · rw [hspm]; sep_entail
  · intro sf R hpcf hrunf hf
    rcases hf with ⟨R', ⟨h0f, hspf, hcsf, hprocf, data, hdata, hdalign, hdwrap, hR'⟩, hR⟩
    have hproc : MallocngProcPreserved s0 sf := by
      have hprocm := hhighm.2.2.2.2.2
      unfold MallocngProcPreserved at *; simp_all
    refine ⟨h0f, by rw [hspf, hspm]; bv_arith, hcsf, hproc,
      data, hdata, hdalign, hdwrap, Entails.trans hR ?_⟩
    apply Entails.trans (sepConj_mono_left hR')
    rw [hspm]
    have henv := heapVecU8_postEnv_trans mallocngIface h.γ
      (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl)))
      tp brkStart (mallocngFreeBudget false (8 * values.length) (mallocngAllocBudget true size bc))
      h.dynamicIvs ivsm s0 sm sf hno
    refine Entails.trans (sepConj_mono_left (sepConj_mono_right (sepConj_mono_right
      (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left henv)))))) (by sep_entail)
  · intro sf R hs ho
    exact ho

end CaseStudies.AlloyRlp.Proofs
