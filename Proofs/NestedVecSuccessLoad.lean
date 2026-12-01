module

public import CaseStudies.AlloyRlp.Proofs.NestedVecSuccess

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- The real success backedge target loads the original outer data pointer
before the in-place descriptor permutation. -/
theorem pure_nestedVec_success_load [RlpTierCHeapPlaced] (s0 : State) (data : BitVec 64)
    (hpc : s0.pc = nestedPl13.base + 528#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) :
    SepWP (nestedPurePC13.rebase nestedPl13.base (fun _ => none)) (nestedPl13.base + 532#64) s0
      ((s0.sp + 16#64) ↦₆₄ data)
      (sepPost (fun sf => sf = (s0.writeReg64 .x20 data).setPC (nestedPl13.base + 532#64))
        ((s0.sp + 16#64) ↦₆₄ data)) := by
  wp_steps
  wp_done

/-- From the actual loop exit through pointer load, complete same-buffer
collection, all five result fields, restored registers/frame and RET. -/
theorem nestedVec_success_load_return [RlpTierCHeapPlaced] (entry s0 : State)
    (values : List (List UInt8)) (allocs : List TierCAllocation) (out data : BitVec 64)
    (capacity total suffix : Nat) (ha : allocs.length = values.length)
    (hcap : capacity < 2^63) (hb : 24 * values.length < 2^64) (hcount : suffix ≤ total)
    (hpc : s0.pc = nestedPl13.base + 528#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hx19 : s0.readReg64 .x19 = out)
    (hx21 : s0.readReg64 .x21 = BitVec.ofNat 64 total)
    (hx22 : s0.readReg64 .x22 = BitVec.ofNat 64 suffix)
    (hx24 : s0.readReg64 .x24 = BitVec.ofNat 64 values.length)
    (hx27 : s0.readReg64 .x27 = entry.readReg64 .x27)
    (hx28 : s0.readReg64 .x28 = entry.readReg64 .x28)
    (hv : calleeSavedVRegs s0 = calleeSavedVRegs entry) :
    SepWP (nestedPC13.rebase nestedPl13.base (fun _ => none)) (entry.readReg64 .lr) s0
      (((s0.sp + 16#64) ↦₆₄ data) ∗
        (((s0.sp + 8#64) ↦₆₄ BitVec.ofNat 64 capacity) ∗
          nestedVecRustRows data (nestedVecRowsOf values allocs)) ∗
        memRegion out 40 ∗ nestedVecSaved s0.sp entry)
      (sepPost (fun sf => ProofLib.NonSyscallPreserved s0 sf ∧
        sf.readReg64 .x0 = 0#64 ∧ sf.sp = s0.sp + 160#64 ∧
        CalleeSavedPreserved entry sf ∧ MallocngProcPreserved s0 sf)
        (pointsToBytes out ((heapRecord data.toNat capacity
          ⟨tierCNestedRecords values allocs, values.length, total - suffix, 0⟩).map UInt8.toBitVec) ∗
          pointsToBytes data ((tierCNestedRecords values allocs).map UInt8.toBitVec) ∗
          ((s0.sp + 8#64) ↦₆₄ BitVec.ofNat 64 capacity) ∗
          ((s0.sp + 16#64) ↦₆₄ data) ∗ memRegion (s0.sp + 80#64) 80)) := by
  have hp := SepWP.lift_noSyscalls
    (prog := nestedPC13.rebase nestedPl13.base (fun _ => none))
    (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _)
    (pure_nestedVec_success_load s0 data hpc hrun hsp)
  have hp' : SepWP _ _ _ _
      (sepPost (fun sf => ProofLib.NonSyscallPreserved s0 sf ∧
        sf = (s0.writeReg64 .x20 data).setPC (nestedPl13.base + 532#64))
        ((s0.sp + 16#64) ↦₆₄ data)) :=
    SepWP.mono hp (fun _ _ _ _ ht => ⟨⟨ht.1, ht.2.1⟩, ht.2.2⟩)
  refine SepWP.bind_sepPost hp'
    (F := (((s0.sp + 8#64) ↦₆₄ BitVec.ofNat 64 capacity) ∗
      nestedVecRustRows data (nestedVecRowsOf values allocs)) ∗
      memRegion out 40 ∗ nestedVecSaved s0.sp entry) (Entails.refl _) ?_
  intro sm hpcm hrunm hm
  rcases hm with ⟨hvm, hm⟩
  subst sm
  have ht := nestedVec_success_return entry
    ((s0.writeReg64 .x20 data).setPC (nestedPl13.base + 532#64)) values allocs out data
    capacity total suffix ha hcap hb hcount hpcm hrunm
    (by simpa [State.spAligned] using hsp) (by simpa using hx19) (by simp)
    (by simpa using hx21) (by simpa using hx22) (by simpa using hx24)
    (by simpa using hx27) (by simpa using hx28) (by simpa using hv)
  simp only [State.sp_setPC, State.sp_writeReg64, show Reg.x20 ≠ Reg.sp by decide, ↓reduceIte] at ht
  refine SepWP.mono (SepWP.weaken_pre (by sep_entail)
    (SepWP.frame_sepPost ht (F := ((s0.sp + 16#64) ↦₆₄ data)))) ?_ (by wp_close_oom_default)
  intro sf Q hpcf hrunf hf
  rcases hf with ⟨⟨hvmf, h0f, hspf, hcsf, hprocf⟩, hQ⟩
  refine ⟨⟨hvm.trans hvmf, h0f, by simpa using hspf, hcsf, ?_⟩, ?_⟩
  · simpa [MallocngProcPreserved] using hprocf
  · apply Entails.trans hQ
    sep_entail

end CaseStudies.AlloyRlp.Proofs
