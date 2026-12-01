module

public import CaseStudies.AlloyRlp.Proofs.HeapVecU64FinishResume
public import CaseStudies.AlloyRlp.Proofs.HeapVecU8AllocRequests

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

theorem heapU64FinishStable_trans {s0 sm sf : State}
    (hm : heapU64FinishStable s0 sm) (hf : heapU64FinishStable sm sf) :
    heapU64FinishStable s0 sf := by
  unfold heapU64FinishStable MallocngProcPreserved at *
  simp_all

theorem heapU64FinishStable_of_calleeSaved {s0 sf : State}
    (hcs : CalleeSavedPreserved s0 sf) (hp : MallocngProcPreserved s0 sf) :
    heapU64FinishStable s0 sf := by
  unfold heapU64FinishStable CalleeSavedPreserved MallocngProcPreserved at *
  simp_all

/-- From finish_grow entry to the actual stock malloc entry, with the exact
byte request 8*capacity. The compiler marker and alignment branch execute;
no allocator behavior is assumed. -/
theorem heapVecU64_finish_to_malloc [RlpHeapPlaced] (s0 : State)
    (out : BitVec 64) (capacity : Nat) (hpos : 0 < capacity) (hcap : capacity < 2^60)
    (hpc : s0.pc = heapPl8.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hcl : alloyRlpHeapMultiLib.CodeLoaded heapMpl s0.mem)
    (hx0 : s0.readReg64 .x0 = out) (hx1 : s0.readReg64 .x1 = 0#64)
    (hx3 : s0.readReg64 .x3 = BitVec.ofNat 64 capacity)
    (hx4 : s0.readReg64 .x4 = 8#64) (hx5 : s0.readReg64 .x5 = 8#64) :
    SepWP (heapPC8.rebase heapPl8.base (fun _ => none)) (heapMpl.base 44) s0
      (memRegion out 24 ∗ memRegion (s0.sp - 48#64) 48)
      (sepPost (fun sf =>
        sf.sp = s0.sp - 48#64 ∧ sf.readReg64 .fp = s0.sp - 48#64 ∧
        sf.readReg64 .lr = heapPl8.base + 200#64 ∧
        sf.readReg64 .x0 = BitVec.ofNat 64 (8 * capacity) ∧
        sf.readReg64 .x19 = out ∧ sf.readReg64 .x20 = BitVec.ofNat 64 (8 * capacity) ∧
        sf.readReg64 .x21 = 8#64 ∧ heapU64FinishStable s0 sf)
        (memRegion out 24 ∗ heapU64FinishSaved (s0.sp - 48#64) s0)) := by
  apply MultiPlacedLib.seq_codeLoaded (mid := heapPl8.base + 116#64) hcl
  refine SepWP.bind_sepPost
    (heapVecU64_finish_alloc_enter s0 out capacity hpos hcap hpc hrun hsp hx0 hx1 hx3 hx4 hx5)
    (F := emp) (by sep_frame) ?_
  intro sm hpcm hrunm hm
  rcases hm with ⟨hspm, hfpm, h19m, h20m, h21m, hstablem⟩
  apply SepWP.done hpcm hrunm
  intro hclm
  refine SepWP.done_sepPost
    (heapVecU64_finish_marker_request sm (8 * capacity) (by omega) (by omega)
      hpcm hrunm (by unfold State.spAligned at *; rw [hspm]; bv_bits)
      hclm h20m h21m)
    (F := memRegion out 24 ∗ heapU64FinishSaved (s0.sp - 48#64) s0)
    (by sep_frame) ?_ (by sep_entail)
  intro sf _ _ hf
  rcases hf with ⟨h0f, hlrf, hspf, hcsf, hprocf⟩
  refine ⟨hspf.trans hspm, ?_, hlrf, h0f, ?_, ?_, ?_,
    heapU64FinishStable_trans hstablem (heapU64FinishStable_of_calleeSaved hcsf hprocf)⟩
  all_goals
    unfold CalleeSavedPreserved at hcsf
    simp_all

end CaseStudies.AlloyRlp.Proofs
