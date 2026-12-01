module

public import CaseStudies.AlloyRlp.Proofs.HeapVecU64GrowingLoop

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Both real growth frames and the stock allocator stack remain inside the
reviewed scratch region and merge back after successful decoding. -/
theorem heapU64_growth_scratch (sp : BitVec 64) :
    memRegion (sp - 64#64) 64 ∗ memRegion (sp - 112#64) 48 ∗
      stackFrameAt (sp - 112#64) mallocngStackBytes = stackFrameAt sp 1136 := by
  rw [show (1136 : Nat) = 112 + 1024 by decide, stackFrameAt_split sp 112 1024,
    show (112 : Nat) = 64 + 48 by decide, stackFrameAt_split sp 64 48]
  rw [stackFrameAt_eq_memRegion sp 64, stackFrameAt_eq_memRegion (sp - 64#64) 48]
  have ha : sp - 64#64 - 48#64 = sp - 112#64 := by bv_arith
  rw [ha]
  simp only [sepConj_assoc]

/-- The real success epilogue and RET, with every initialized/spare byte
and the state-indexed post-environment received from the growing loop. -/
theorem heapVecU64_allocated_success_return [RlpHeapPlaced] (h : HeapContext)
    (origin entry s0 : State) (out cursor data : BitVec 64)
    (capacity length total suffix : Nat) (payload : List UInt8)
    (b : MallocngBudget) (ivs : List (BitVec 64 × Nat))
    (hcap : capacity < 2^63) (hcount : suffix ≤ total)
    (hpc : s0.pc = heapPl11.base + 692#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hx1 : s0.readReg64 .x1 = BitVec.ofNat 64 total) (hx19 : s0.readReg64 .x19 = out)
    (hx21 : s0.readReg64 .x21 = BitVec.ofNat 64 suffix)
    (hx22 : s0.readReg64 .x22 = BitVec.ofNat 64 length)
    (hx26 : s0.readReg64 .x26 = entry.readReg64 .x26)
    (hx27 : s0.readReg64 .x27 = entry.readReg64 .x27)
    (hx28 : s0.readReg64 .x28 = entry.readReg64 .x28)
    (hv : calleeSavedVRegs s0 = calleeSavedVRegs entry) :
    let A := mallocngAddrsOfPlacement (heapAllocatorSparsePlacement heapMpl)
    SepWP (heapPC11.rebase heapPl11.base (fun _ => none)) (entry.readReg64 .lr) s0
      ((heapU64LoopMemory h s0.sp cursor data capacity length (payload.map UInt8.toBitVec) [] ∗
        MallocngPostEnv h.iface h.γ A h.tp h.brkStart b ivs origin s0) ∗
        memRegion (s0.sp + 40#64) 24 ∗ heapU64SavedRegs s0.sp entry ∗ memRegion out 40)
      (fun sf Q => sf.readReg64 .x0 = 0#64 ∧ sf.sp = s0.sp + 144#64 ∧
        CalleeSavedPreserved entry sf ∧ MallocngProcPreserved s0 sf ∧
        (Q ⊢ memRegion s0.sp 144 ∗
          pointsToBytes out ((heapRecord data.toNat capacity
            ⟨payload, length, total - suffix, 0⟩).map UInt8.toBitVec) ∗
          (MallocngInitBlock h.iface h.γ).interp data (8 * capacity, payload.map UInt8.toBitVec) ∗
          stackFrameAt s0.sp 1136 ∗
          MallocngPostEnv h.iface h.γ A h.tp h.brkStart b ivs origin sf)) := by
  dsimp only
  have ht := SepWP.lift_noSyscalls
    (prog := heapPC11.rebase heapPl11.base (fun _ => none))
    (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _)
    (heapVecU64_pure_return entry s0 out cursor data capacity length total suffix
      payload hcap hcount hpc hrun hsp hx1 hx19 hx21 hx22 hx26 hx27 hx28 hv)
  have ht' : SepWP _ _ _ _
      (sepPost (fun sf => ProofLib.NonSyscallPreserved s0 sf ∧
        sf.readReg64 .x0 = 0#64 ∧ sf.sp = s0.sp + 144#64 ∧
        CalleeSavedPreserved entry sf ∧ MallocngProcPreserved s0 sf)
        (memRegion s0.sp 144 ∗ pointsToBytes out ((heapRecord data.toNat capacity
          ⟨payload, length, total - suffix, 0⟩).map UInt8.toBitVec))) :=
    SepWP.mono ht (fun _ _ _ _ hp => ⟨⟨hp.1, hp.2.1⟩, hp.2.2⟩)
  refine SepWP.mono (SepWP.weaken_pre ?_ (SepWP.frame_sepPost ht'
    (F := (MallocngInitBlock h.iface h.γ).interp data (8 * capacity, payload.map UInt8.toBitVec) ∗
      stackFrameAt s0.sp 1136 ∗
      MallocngPostEnv h.iface h.γ
        (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement heapMpl))
        h.tp h.brkStart b ivs origin s0))) ?_
  · unfold heapU64LoopMemory
    rw [← heapU64_growth_scratch]
    simp only [List.length_map, List.length_nil, inputBytes, List.map_nil, pointsToBytesRO_nil]
    sep_entail
  · intro sf R hpcf hrunf hf
    rcases hf with ⟨⟨hvm, h0f, hspf, hcsf, hprocf⟩, hR⟩
    refine ⟨h0f, hspf, hcsf, hprocf, ?_⟩
    apply Entails.trans hR
    have he := heapVecU8_postEnv_resume h.iface h.γ
      (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement heapMpl))
      h.tp h.brkStart b ivs origin s0 sf hprocf hvm.2.2.1 hvm.2.1
    simp only [sepConj_assoc]
    repeat' (first | exact he | apply sepConj_mono_right)

end CaseStudies.AlloyRlp.Proofs
