module

public import CaseStudies.AlloyRlp.Proofs.NestedVecReturn

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Complete actual success continuation, from same-buffer collection through
all HeapOut fields and RET. The initialized descriptor bytes are exactly the
reviewed C rows; no child allocation is freed or reallocated on this tail. -/
theorem nestedVec_success_return [RlpTierCHeapPlaced] (entry s0 : State)
    (values : List (List UInt8)) (allocs : List TierCAllocation) (out data : BitVec 64)
    (capacity total suffix : Nat) (ha : allocs.length = values.length)
    (hcap : capacity < 2^63) (hb : 24 * values.length < 2^64) (hcount : suffix ≤ total)
    (hpc : s0.pc = nestedPl13.base + 532#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hx19 : s0.readReg64 .x19 = out) (hx20 : s0.readReg64 .x20 = data)
    (hx21 : s0.readReg64 .x21 = BitVec.ofNat 64 total)
    (hx22 : s0.readReg64 .x22 = BitVec.ofNat 64 suffix)
    (hx24 : s0.readReg64 .x24 = BitVec.ofNat 64 values.length)
    (hx27 : s0.readReg64 .x27 = entry.readReg64 .x27)
    (hx28 : s0.readReg64 .x28 = entry.readReg64 .x28)
    (hv : calleeSavedVRegs s0 = calleeSavedVRegs entry) :
    SepWP (nestedPC13.rebase nestedPl13.base (fun _ => none)) (entry.readReg64 .lr) s0
      ((((s0.sp + 8#64) ↦₆₄ BitVec.ofNat 64 capacity) ∗
        nestedVecRustRows data (nestedVecRowsOf values allocs)) ∗
        memRegion out 40 ∗ nestedVecSaved s0.sp entry)
      (sepPost (fun sf => ProofLib.NonSyscallPreserved s0 sf ∧
        sf.readReg64 .x0 = 0#64 ∧ sf.sp = s0.sp + 160#64 ∧
        CalleeSavedPreserved entry sf ∧ MallocngProcPreserved s0 sf)
        (pointsToBytes out ((heapRecord data.toNat capacity
          ⟨tierCNestedRecords values allocs, values.length, total - suffix, 0⟩).map UInt8.toBitVec) ∗
          pointsToBytes data ((tierCNestedRecords values allocs).map UInt8.toBitVec) ∗
          ((s0.sp + 8#64) ↦₆₄ BitVec.ofNat 64 capacity) ∗ memRegion (s0.sp + 80#64) 80)) := by
  have hp := nestedVec_permute_reviewed s0 values allocs data (BitVec.ofNat 64 capacity)
    ha hb hpc hrun hsp hx20 hx24
  refine SepWP.bind_sepPost hp (F := memRegion out 40 ∗ nestedVecSaved s0.sp entry)
    (Entails.refl _) ?_
  intro sm hpcm hrunm hm
  rcases hm with ⟨hvmm, h25m, h23m, h1m, hstablem⟩
  have hspm := hstablem.1
  have h19m : sm.readReg64 .x19 = out := by
    unfold nestedVecPermuteStable MallocngProcPreserved at hstablem
    simp_all
  have h20m : sm.readReg64 .x20 = data := by
    unfold nestedVecPermuteStable MallocngProcPreserved at hstablem
    simp_all
  have h22m : sm.readReg64 .x22 = BitVec.ofNat 64 suffix := by
    unfold nestedVecPermuteStable MallocngProcPreserved at hstablem
    simp_all
  have h27m : sm.readReg64 .x27 = entry.readReg64 .x27 := by
    unfold nestedVecPermuteStable MallocngProcPreserved at hstablem
    simp_all
  have h28m : sm.readReg64 .x28 = entry.readReg64 .x28 := by
    unfold nestedVecPermuteStable MallocngProcPreserved at hstablem
    simp_all
  have hvm : calleeSavedVRegs sm = calleeSavedVRegs entry := by
    unfold nestedVecPermuteStable MallocngProcPreserved at hstablem
    simp_all
  have hret := SepWP.lift_noSyscalls
    (prog := nestedPC13.rebase nestedPl13.base (fun _ => none))
    (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _)
    (pure_nestedVec_return entry sm out data capacity values.length total suffix
      (tierCNestedRecords values allocs) hcap hb hcount hpcm hrunm
      (by simpa only [State.spAligned, hspm] using hsp) (h1m.trans hx21)
      h19m h20m h22m h23m h25m h27m h28m hvm)
  have hret' : SepWP _ _ _ _
      (sepPost (fun sf => ProofLib.NonSyscallPreserved sm sf ∧ sf.readReg64 .x0 = 0#64 ∧
        sf.sp = sm.sp + 160#64 ∧ CalleeSavedPreserved entry sf ∧ MallocngProcPreserved sm sf)
        (pointsToBytes out ((heapRecord data.toNat capacity
          ⟨tierCNestedRecords values allocs, values.length, total - suffix, 0⟩).map UInt8.toBitVec) ∗
          memRegion (sm.sp + 80#64) 80)) :=
    SepWP.mono hret (fun _ _ _ _ hp => ⟨⟨hp.1, hp.2.1⟩, hp.2.2⟩)
  refine SepWP.done_sepPost hret'
    (F := ((s0.sp + 8#64) ↦₆₄ BitVec.ofNat 64 capacity) ∗
      pointsToBytes data ((tierCNestedRecords values allocs).map UInt8.toBitVec))
    (by rw [hspm]; sep_entail) ?_ (by rw [hspm]; sep_entail)
  intro sf _ _ hf
  rcases hf with ⟨hvmf, h0f, hspf, hcsf, hprocf⟩
  have hprocm : MallocngProcPreserved s0 sm := by
    unfold nestedVecPermuteStable at hstablem
    exact hstablem.2.2.2.2.2.2.2.2.2.2.2.2
  refine ⟨hvmm.trans hvmf, h0f, by simpa only [hspm] using hspf, hcsf, ?_⟩
  unfold MallocngProcPreserved at *
  simp_all

end CaseStudies.AlloyRlp.Proofs
