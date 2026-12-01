module

public import CaseStudies.AlloyRlp.Proofs.NestedVecErrorOuterRequest
public import CaseStudies.AlloyRlp.Proofs.NestedVecErrorDecodedLoop

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj Arm64.CType ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Complete actual cleanup of an arbitrary nonempty decoded prefix, all
capacity-sized child frees, the grown outer allocation, error stores and RET. -/
theorem nestedVec_error_decoded_cleanup_return [RlpTierCHeapPlaced] {J : MallocngIface}
    (hAlloc : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl → AllocatorContract J (tierCAllocatorPlacement mpl)) (γ : GhostName)
    (entry s0 : State) (children : List (List UInt8 × TierCAllocation))
    (data out tp brkStart : BitVec 64) (capacity index : Nat) (b : MallocngBudget)
    (ivs : List (BitVec 64 × Nat)) (hne : children ≠ []) (hb : 24 * children.length < 2^64)
    (hchildren : ∀ child ∈ children, child.2.capacity < 2^64)
    (hfit : children.length ≤ capacity) (hcap : 24 * capacity < 2^64) (hi : index < 10)
    (hwf : (MallocngFreeableBlock J γ).pureWf data (24 * capacity)) (hdata : data ≠ 0#64)
    (hpc : s0.pc = nestedPl13.base + 508#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hx20 : s0.readReg64 .x20 = data)
    (hx24 : s0.readReg64 .x24 = BitVec.ofNat 64 children.length)
    (hx21 : s0.readReg64 .x21 = data + 8#64)
    (hx19 : s0.readReg64 .x19 = out) (hx23 : s0.readReg64 .x23 = BitVec.ofNat 64 index)
    (hx27 : s0.readReg64 .x27 = entry.readReg64 .x27)
    (hx28 : s0.readReg64 .x28 = entry.readReg64 .x28)
    (hv : calleeSavedVRegs s0 = calleeSavedVRegs entry)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem) :
    let A := mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
    let b' := mallocngFreeBudget false (24 * capacity)
      (nestedDecodedFreeBudget children b)
    SepWP (nestedPC13.rebase nestedPl13.base (fun _ => none)) (entry.readReg64 .lr) s0
      ((nestedDecodedChildren J γ data children ∗
        MallocngEnv J γ A tp brkStart b ivs s0 ∗ stackFrameAt s0.sp mallocngStackBytes) ∗
        nestedDecodeErrorSaved s0.sp entry capacity ∗
        J.Block γ data (24 * capacity) ∗
        memRegion (data + BitVec.ofNat 64 (24 * children.length)) (24 * (capacity - children.length)) ∗
        memRegion out 40 ∗ pointsToBytesRO (nestedMpl.ρ nestedErrorTableSym) alloyRlpTierCHeapPlacedData5)
      (fun sf Q => sf.readReg64 .x0 = BitVec.ofNat 64 (nestedDecodeErrorCode index) ∧
        sf.sp = s0.sp + 160#64 ∧ CalleeSavedPreserved entry sf ∧ MallocngProcPreserved s0 sf ∧ MallocngCallAccounting 0 0 s0 sf ∧
        (Q ⊢ memRegion s0.sp 160 ∗ pointsToBytes out
          ((heapRecord 0 0 { error := nestedDecodeErrorCode index }).map UInt8.toBitVec) ∗
          pointsToBytesRO (nestedMpl.ρ nestedErrorTableSym) alloyRlpTierCHeapPlacedData5 ∗ MallocngPostEnv J γ A tp brkStart b' ivs s0 sf ∗
          stackFrameAt s0.sp mallocngStackBytes)) := by
  dsimp only
  have hloop := nestedVec_error_decoded_free_loop hAlloc γ s0 children data tp brkStart b ivs
    hne hb hchildren hpc hrun hsp hx24 hx21 hcl
  dsimp only at hloop
  apply MultiPlacedLib.seq_codeLoaded (mid := nestedPl13.base + 276#64) hcl
  refine heapVecU8_seq_frame hloop ?_
  intro sm Q hpcm hrunm hm
  rcases hm with ⟨_, _, hstablem, haccountm, hQ⟩
  apply SepWP.weaken_pre (sepConj_mono_left hQ)
  wp_conv_pre =>
    unfold MallocngPostEnv
    simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  apply SepWP.exists_elim
  intro ivsm
  apply SepWP.weaken_pre (P' := ⌜MallocngNoOrphanMappings ivs ivsm s0.mem sm.mem⌝ ∗
    (memRegion data (24 * children.length) ∗
      MallocngEnv J γ (mallocngAddrsOfPlacement
        (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))) tp brkStart
        (nestedDecodedFreeBudget children b) ivsm sm ∗
      stackFrameAt s0.sp mallocngStackBytes ∗
      nestedDecodeErrorSaved s0.sp entry capacity ∗ J.Block γ data (24 * capacity) ∗
        memRegion (data + BitVec.ofNat 64 (24 * children.length)) (24 * (capacity - children.length)) ∗
        memRegion out 40 ∗ pointsToBytesRO (nestedMpl.ρ nestedErrorTableSym) alloyRlpTierCHeapPlacedData5))
    (by sep_entail)
  apply SepWP.pure_elim
  intro hno
  apply SepWP.done hpcm hrunm
  intro hclm
  have htail := nestedVec_error_outer_request_return hAlloc γ entry sm data out tp brkStart
    capacity index (nestedDecodedFreeBudget children b) ivsm
    (by have hh := List.length_pos_iff.mpr hne; omega) (by omega) hi hwf hdata hpcm hrunm
    (by simpa only [State.spAligned, hstablem.1] using hsp)
    (hstablem.2.2.2.1.trans hx20) (hstablem.2.2.1.trans hx19)
    (hstablem.2.2.2.2.2.1.trans hx23)
    (hstablem.2.2.2.2.2.2.2.2.1.trans hx27)
    (hstablem.2.2.2.2.2.2.2.2.2.1.trans hx28)
    (hstablem.2.2.2.2.2.2.2.2.2.2.1.trans hv) hclm
  dsimp only at htail
  refine SepWP.mono (SepWP.weaken_pre ?_ htail) ?_
  · rw [hstablem.1]
    have hsize : 24 * capacity = 24 * children.length + 24 * (capacity - children.length) := by omega
    rw [hsize, memRegion_split data (24 * children.length) (24 * (capacity - children.length)) (by omega)]
    sep_entail
  · intro sf R hpcf hrunf hf
    rcases hf with ⟨h0f, hspf, hcsf, hprocf, haccountf, hR⟩
    have hproc : MallocngProcPreserved s0 sf := by
      have hp := hstablem.2.2.2.2.2.2.2.2.2.2.2
      unfold MallocngProcPreserved at *
      simp_all
    refine ⟨h0f, by simpa only [hstablem.1] using hspf, hcsf, hproc, ⟨hproc, by simpa using VerifiedLibraries.Mallocng.Proofs.MallocngMappedDelta.trans haccountm.2 haccountf.2⟩, Entails.trans hR ?_⟩
    have henv := heapVecU8_postEnv_trans J γ
      (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl)))
      tp brkStart (mallocngFreeBudget false (24 * capacity)
        (nestedDecodedFreeBudget children b)) ivs ivsm s0 sm sf hno
    rw [hstablem.1]
    exact sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left henv)))

end CaseStudies.AlloyRlp.Proofs
