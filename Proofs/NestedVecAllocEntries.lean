module

public import CaseStudies.AlloyRlp.Proofs.NestedVecAllocRequests
public import CaseStudies.AlloyRlp.Proofs.HeapVecU64AllocRequests

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- The actual 24-byte-descriptor finish-grow routine through the compiler
marker and allocation shim to stock malloc. No allocator outcome is assumed. -/
theorem nestedOuter_finish_to_malloc [RlpTierCHeapPlaced] (s0 : State)
    (out : BitVec 64) (capacity : Nat) (hpos : 0 < capacity) (hcap : capacity < 2^58)
    (hpc : s0.pc = nestedPl46.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem)
    (hx0 : s0.readReg64 .x0 = out) (hx1 : s0.readReg64 .x1 = 0#64)
    (hx3 : s0.readReg64 .x3 = BitVec.ofNat 64 capacity)
    (hx4 : s0.readReg64 .x4 = 8#64) (hx5 : s0.readReg64 .x5 = 24#64) :
    SepWP (nestedPC46.rebase nestedPl46.base (fun _ => none)) (nestedMpl.base 22) s0
      (memRegion out 24 ∗ memRegion (s0.sp - 48#64) 48)
      (sepPost (fun sf =>
        sf.sp = s0.sp - 48#64 ∧ sf.readReg64 .fp = s0.sp - 48#64 ∧
        sf.readReg64 .lr = nestedPl46.base + 120#64 ∧
        sf.readReg64 .x0 = BitVec.ofNat 64 (24 * capacity) ∧
        sf.readReg64 .x19 = out ∧ sf.readReg64 .x20 = BitVec.ofNat 64 (24 * capacity) ∧
        sf.readReg64 .x21 = 8#64 ∧ heapU64FinishStable s0 sf)
        (memRegion out 24 ∗ heapU64FinishSaved (s0.sp - 48#64) s0)) := by
  apply MultiPlacedLib.seq_codeLoaded (mid := nestedPl46.base + 104#64) hcl
  refine SepWP.bind_sepPost
    (nestedOuter_finish_alloc_enter s0 out capacity hpos hcap hpc hrun hsp hx0 hx1 hx3 hx4 hx5)
    (F := emp) (by sep_frame) ?_
  intro sm hpcm hrunm hm
  rcases hm with ⟨hspm, hfpm, h19m, h20m, h21m, hstablem⟩
  apply SepWP.done hpcm hrunm
  intro hclm
  apply MultiPlacedLib.seq_codeLoaded (mid := nestedPl4.base) hclm
  refine SepWP.bind_sepPost
    (nestedOuter_finish_marker_request sm (24 * capacity) hpcm hrunm
      (by unfold State.spAligned at *; rw [hspm]; bv_bits) hclm h20m h21m)
    (F := memRegion out 24 ∗ heapU64FinishSaved (s0.sp - 48#64) s0)
    (by sep_frame) ?_
  intro sa hpca hruna ha
  rcases ha with ⟨h0a, h1a, hlra, hspa, hcsa, hproca⟩
  apply SepWP.done hpca hruna
  intro hcla
  apply MultiPlacedLib.sepWP_of_other_block (j := 4) (by decide) hcla
  refine SepWP.done_sepPost
    (nestedOuter_malloc_shim sa (24 * capacity) (by omega) (by omega) hpca hruna h0a h1a)
    (F := memRegion out 24 ∗ heapU64FinishSaved (s0.sp - 48#64) s0)
    (by sep_frame) ?_ (by sep_entail)
  intro sf _ _ hf
  rcases hf with ⟨h0f, hlrf, hspf, hcsf, hprocf⟩
  have hstablea := heapU64FinishStable_of_calleeSaved hcsa hproca
  have hstablef := heapU64FinishStable_of_calleeSaved hcsf hprocf
  refine ⟨hspf.trans (hspa.trans hspm), ?_, hlrf.trans hlra, h0f, ?_, ?_, ?_,
    heapU64FinishStable_trans (heapU64FinishStable_trans hstablem hstablea) hstablef⟩
  all_goals
    unfold CalleeSavedPreserved at hcsa hcsf
    simp_all

/-- Repeated outer growth reaches the actual stock realloc with new request
24*capacity and preserves the decoder's descriptor/child ownership frame. -/
theorem nestedOuter_finish_to_realloc [RlpTierCHeapPlaced] (s0 : State)
    (out data : BitVec 64) (oldCapacity capacity : Nat)
    (hold : 0 < oldCapacity) (holdb : oldCapacity < 2^64)
    (hpos : 0 < capacity) (hcap : capacity < 2^58)
    (hpc : s0.pc = nestedPl46.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem)
    (hx0 : s0.readReg64 .x0 = out)
    (hx1 : s0.readReg64 .x1 = BitVec.ofNat 64 oldCapacity)
    (hx2 : s0.readReg64 .x2 = data)
    (hx3 : s0.readReg64 .x3 = BitVec.ofNat 64 capacity)
    (hx4 : s0.readReg64 .x4 = 8#64) (hx5 : s0.readReg64 .x5 = 24#64) :
    SepWP (nestedPC46.rebase nestedPl46.base (fun _ => none)) (nestedMpl.base 30) s0
      (memRegion out 24 ∗ memRegion (s0.sp - 48#64) 48)
      (sepPost (fun sf =>
        sf.sp = s0.sp - 48#64 ∧ sf.readReg64 .fp = s0.sp - 48#64 ∧
        sf.readReg64 .lr = nestedPl46.base + 92#64 ∧
        sf.readReg64 .x0 = data ∧ sf.readReg64 .x1 = BitVec.ofNat 64 (24 * capacity) ∧
        sf.readReg64 .x19 = out ∧ sf.readReg64 .x20 = BitVec.ofNat 64 (24 * capacity) ∧
        sf.readReg64 .x21 = 8#64 ∧ heapU64FinishStable s0 sf)
        (memRegion out 24 ∗ heapU64FinishSaved (s0.sp - 48#64) s0)) := by
  apply MultiPlacedLib.seq_codeLoaded (mid := nestedPl5.base) hcl
  refine SepWP.bind_sepPost
    (nestedOuter_finish_realloc_enter s0 out data oldCapacity capacity hold holdb hpos hcap
      hpc hrun hsp hx0 hx1 hx2 hx3 hx4 hx5) (F := emp) (by sep_frame) ?_
  intro sm hpcm hrunm hm
  rcases hm with ⟨hspm, hfpm, hlrm, h0m, h1m, h2m, h3m, h19m, h20m, h21m, hstablem⟩
  apply SepWP.done hpcm hrunm
  intro hclm
  apply MultiPlacedLib.sepWP_of_other_block (j := 5) (by decide) hclm
  refine SepWP.done_sepPost
    (nestedOuter_realloc_shim sm data (24 * oldCapacity) (24 * capacity)
      (by omega) (by omega) hpcm hrunm h0m h1m h2m h3m)
    (F := memRegion out 24 ∗ heapU64FinishSaved (s0.sp - 48#64) s0)
    (by sep_frame) ?_ (by sep_entail)
  intro sf _ _ hf
  rcases hf with ⟨h0f, h1f, hlrf, hspf, hcsf, hprocf⟩
  have hstablef := heapU64FinishStable_of_calleeSaved hcsf hprocf
  refine ⟨hspf.trans hspm, ?_, hlrf.trans hlrm, h0f, h1f, ?_, ?_, ?_,
    heapU64FinishStable_trans hstablem hstablef⟩
  all_goals
    unfold CalleeSavedPreserved at hcsf
    simp_all

end CaseStudies.AlloyRlp.Proofs
