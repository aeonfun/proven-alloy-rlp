module

public import CaseStudies.AlloyRlp.Proofs.NestedVecErrorOuterRequest

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- With zero outer capacity the real free guard skips the dangling pointer,
then all error stores and the full ABI return preserve the allocator exactly. -/
theorem nestedVec_error_outer_empty_return [RlpTierCHeapPlaced]
    (J : MallocngIface) (γ : GhostName) (entry s0 : State) (out tp brkStart : BitVec 64)
    (index : Nat) (b : MallocngBudget) (ivs : List (BitVec 64 × Nat)) (hi : index < 10)
    (hpc : s0.pc = nestedPl13.base + 276#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hx19 : s0.readReg64 .x19 = out) (hx23 : s0.readReg64 .x23 = BitVec.ofNat 64 index)
    (hx27 : s0.readReg64 .x27 = entry.readReg64 .x27)
    (hx28 : s0.readReg64 .x28 = entry.readReg64 .x28)
    (hv : calleeSavedVRegs s0 = calleeSavedVRegs entry)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem) :
    let A := mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
    SepWP (nestedPC13.rebase nestedPl13.base (fun _ => none)) (entry.readReg64 .lr) s0
      (nestedDecodeErrorSaved s0.sp entry 0 ∗ memRegion out 40 ∗
        pointsToBytesRO (nestedMpl.ρ nestedErrorTableSym) alloyRlpTierCHeapPlacedData5 ∗
        MallocngEnv J γ A tp brkStart b ivs s0 ∗ stackFrameAt s0.sp mallocngStackBytes)
      (fun sf Q => sf.readReg64 .x0 = BitVec.ofNat 64 (nestedDecodeErrorCode index) ∧
        sf.sp = s0.sp + 160#64 ∧ CalleeSavedPreserved entry sf ∧ MallocngProcPreserved s0 sf ∧
        MallocngCallAccounting 0 0 s0 sf ∧
        (Q ⊢ memRegion s0.sp 160 ∗ pointsToBytes out
          ((heapRecord 0 0 { error := nestedDecodeErrorCode index }).map UInt8.toBitVec) ∗
          pointsToBytesRO (nestedMpl.ρ nestedErrorTableSym) alloyRlpTierCHeapPlacedData5 ∗
          MallocngPostEnv J γ A tp brkStart b ivs s0 sf ∗ stackFrameAt s0.sp mallocngStackBytes)) := by
  dsimp only
  have hp := SepWP.lift_noSyscalls
    (prog := nestedPC13.rebase nestedPl13.base (fun _ => none))
    (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _)
    (pure_nestedVec_error_outer_free_empty s0 hpc hrun hsp)
  have hp' : SepWP _ _ _ _
      (sepPost (fun sm => ProofLib.NonSyscallPreserved s0 sm ∧
        sm.readReg64 .x21 = s0.readReg64 .x21 ∧ sm.readReg64 .x24 = s0.readReg64 .x24 ∧
        nestedDecodeCleanupStable s0 sm) ((s0.sp + 8#64) ↦₆₄ 0#64)) :=
    SepWP.mono hp (fun _ _ _ _ ht => ⟨⟨ht.1, ht.2.1⟩, ht.2.2⟩)
  apply MultiPlacedLib.seq_codeLoaded (mid := nestedPl13.base + 292#64) hcl
  refine SepWP.bind_sepPost hp'
    (F := memRegion s0.sp 8 ∗ memRegion (s0.sp + 16#64) 64 ∗ nestedVecSaved s0.sp entry ∗
      memRegion out 40 ∗ pointsToBytesRO (nestedMpl.ρ nestedErrorTableSym) alloyRlpTierCHeapPlacedData5 ∗
      MallocngEnv J γ (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement
        (tierCAllocatorPlacement nestedMpl))) tp brkStart b ivs s0 ∗ stackFrameAt s0.sp mallocngStackBytes)
    (by unfold nestedDecodeErrorSaved; sep_entail) ?_
  intro sm hpcm hrunm hm
  rcases hm with ⟨hvm, _, _, hstablem⟩
  apply SepWP.done hpcm hrunm
  intro _
  have hprocm := hstablem.2.2.2.2.2.2.2.2.2.2.2
  have ht := SepWP.lift_noSyscalls
    (prog := nestedPC13.rebase nestedPl13.base (fun _ => none))
    (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _)
    (pure_nestedVec_error_return entry sm out index hi hpcm hrunm
      (by simpa only [State.spAligned, hstablem.1] using hsp)
      (hstablem.2.2.1.trans hx19) (hstablem.2.2.2.2.2.1.trans hx23)
      (hstablem.2.2.2.2.2.2.2.2.1.trans hx27)
      (hstablem.2.2.2.2.2.2.2.2.2.1.trans hx28)
      (hstablem.2.2.2.2.2.2.2.2.2.2.1.trans hv))
  have ht' : SepWP _ _ _ _
      (sepPost (fun sf => ProofLib.NonSyscallPreserved sm sf ∧
        sf.readReg64 .x0 = BitVec.ofNat 64 (nestedDecodeErrorCode index) ∧
        sf.sp = sm.sp + 160#64 ∧ CalleeSavedPreserved entry sf ∧ MallocngProcPreserved sm sf)
        (memRegion sm.sp 160 ∗ pointsToBytes out
          ((heapRecord 0 0 { error := nestedDecodeErrorCode index }).map UInt8.toBitVec) ∗
          pointsToBytesRO (nestedMpl.ρ nestedErrorTableSym) alloyRlpTierCHeapPlacedData5)) :=
    SepWP.mono ht (fun _ _ _ _ hh => ⟨⟨hh.1, hh.2.1⟩, hh.2.2⟩)
  refine SepWP.mono (SepWP.weaken_pre ?_ (SepWP.frame_sepPost ht'
    (F := MallocngEnv J γ (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement
      (tierCAllocatorPlacement nestedMpl))) tp brkStart b ivs s0 ∗ stackFrameAt s0.sp mallocngStackBytes))) ?_
  · rw [hstablem.1, memRegion_split s0.sp 8 72 (by decide),
      memRegion_split (s0.sp + 8#64) 8 64 (by decide),
      show s0.sp + 8#64 + 8#64 = s0.sp + 16#64 by bv_arith]
    have hh := pointsTo64_entails_memRegion (s0.sp + 8#64) 0#64
    apply Entails.trans (sepConj_mono_left hh)
    sep_entail
  · intro sf Q hpcf hrunf hf
    rcases hf with ⟨⟨hvmf, h0f, hspf, hcsf, hprocf⟩, hQ⟩
    have hproc : MallocngProcPreserved s0 sf := by unfold MallocngProcPreserved at *; simp_all
    have hperm : sf.mem.perm = s0.mem.perm := hvmf.2.1.trans hvm.2.1
    have hav : sf.brk = s0.brk := hvmf.2.2.1.trans hvm.2.2.1
    have he := heapVecU8_env_to_post J γ (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement
      (tierCAllocatorPlacement nestedMpl))) tp brkStart b ivs s0 sf hproc hav hperm
    refine ⟨h0f, by simpa only [hstablem.1] using hspf, hcsf, hproc,
      ⟨hproc, [], by simp, by simp, ?_⟩, Entails.trans hQ ?_⟩
    · intro addr hm
      exact Or.inl (by simpa only [hperm] using hm)
    · rw [hstablem.1]
      apply Entails.trans (sepConj_mono_right (sepConj_mono_left he))
      sep_entail

end CaseStudies.AlloyRlp.Proofs
