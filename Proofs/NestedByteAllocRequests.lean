module

public import CaseStudies.AlloyRlp.Proofs.NestedByteAllocShims

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

theorem nestedByteGrowStable_trans {s0 sm sf : State}
    (hm : nestedByteGrowStable s0 sm) (hf : nestedByteGrowStable sm sf) :
    nestedByteGrowStable s0 sf := by
  unfold nestedByteGrowStable MallocngProcPreserved at *
  simp_all

theorem nestedByteGrowStable_of_calleeSaved {s0 sf : State}
    (hcs : CalleeSavedPreserved s0 sf) (hp : MallocngProcPreserved s0 sf) :
    nestedByteGrowStable s0 sf := by
  unfold nestedByteGrowStable CalleeSavedPreserved MallocngProcPreserved at *
  simp_all

/-- All instructions from the first-allocation finish_grow entry, through the
actual compiler marker and System shim, up to the stock musl malloc entry.
No allocator postcondition, successful-allocation premise or hook is used. -/
theorem nestedByte_finish_to_malloc [RlpTierCHeapPlaced] (s0 : State)
    (out : BitVec 64) (capacity : Nat) (hpos : 0 < capacity) (hcap : capacity < 2^63)
    (hpc : s0.pc = nestedBytePl42.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem)
    (hx0 : s0.readReg64 .x0 = out) (hx1 : s0.readReg64 .x1 = 0#64)
    (hx3 : s0.readReg64 .x3 = BitVec.ofNat 64 capacity) :
    SepWP (nestedBytePC42.rebase nestedBytePl42.base (fun _ => none)) (nestedMpl.base 22) s0
      (memRegion out 24 ∗ memRegion (s0.sp - 32#64) 32)
      (sepPost (fun sf =>
        sf.sp = s0.sp - 32#64 ∧ sf.readReg64 .fp = s0.sp - 32#64 ∧
        sf.readReg64 .lr = nestedBytePl42.base + 100#64 ∧
        sf.readReg64 .x0 = BitVec.ofNat 64 capacity ∧
        sf.readReg64 .x19 = BitVec.ofNat 64 capacity ∧ sf.readReg64 .x20 = out ∧
        nestedByteGrowStable s0 sf)
        (memRegion out 24 ∗ nestedByteFinishSaved (s0.sp - 32#64) s0)) := by
  apply MultiPlacedLib.seq_codeLoaded (mid := nestedBytePl42.base + 84#64) hcl
  refine SepWP.bind_sepPost
    (nestedByte_finish_alloc_enter s0 out capacity hpos hcap hpc hrun hsp hx0 hx1 hx3)
    (F := emp) (by sep_frame) ?_
  intro sm hpcm hrunm hm
  rcases hm with ⟨hspm, hfpm, h19m, h20m, hstablem⟩
  apply SepWP.done hpcm hrunm
  intro hclm
  apply MultiPlacedLib.seq_codeLoaded (mid := nestedBytePl4.base) hclm
  refine SepWP.bind_sepPost
    (nestedByte_finish_marker_request sm capacity hpcm hrunm
      (by unfold State.spAligned at *; rw [hspm]; bv_bits) hclm h19m)
    (F := memRegion out 24 ∗ nestedByteFinishSaved (s0.sp - 32#64) s0)
    (by sep_frame) ?_
  intro sa hpca hruna ha
  rcases ha with ⟨h0a, h1a, hlra, hspa, hcsa, hproca⟩
  apply SepWP.done hpca hruna
  intro hcla
  apply MultiPlacedLib.sepWP_of_other_block (j := 4) (by decide) hcla
  refine SepWP.done_sepPost
    (nestedByte_malloc_shim sa capacity hpos (by omega) hpca hruna h0a h1a)
    (F := memRegion out 24 ∗ nestedByteFinishSaved (s0.sp - 32#64) s0)
    (by sep_frame) ?_ (by sep_entail)
  intro sf _ _ hf
  rcases hf with ⟨h0f, hlrf, hspf, hcsf, hprocf⟩
  have hstablea := nestedByteGrowStable_of_calleeSaved hcsa hproca
  have hstablef := nestedByteGrowStable_of_calleeSaved hcsf hprocf
  refine ⟨hspf.trans (hspa.trans hspm), ?_, hlrf.trans hlra, h0f, ?_, ?_,
    nestedByteGrowStable_trans (nestedByteGrowStable_trans hstablem hstablea) hstablef⟩
  all_goals
    unfold CalleeSavedPreserved at hcsa hcsf
    simp_all

/-- The growing-buffer route reaches stock musl realloc directly, with the
exact old pointer/new byte request, through the unmodified System shim. -/
theorem nestedByte_finish_to_realloc [RlpTierCHeapPlaced] (s0 : State)
    (out data : BitVec 64) (oldCapacity capacity : Nat)
    (hold : 0 < oldCapacity) (holdb : oldCapacity < 2^64)
    (hpos : 0 < capacity) (hcap : capacity < 2^63)
    (hpc : s0.pc = nestedBytePl42.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem)
    (hx0 : s0.readReg64 .x0 = out)
    (hx1 : s0.readReg64 .x1 = BitVec.ofNat 64 oldCapacity)
    (hx2 : s0.readReg64 .x2 = data)
    (hx3 : s0.readReg64 .x3 = BitVec.ofNat 64 capacity) :
    SepWP (nestedBytePC42.rebase nestedBytePl42.base (fun _ => none)) (nestedMpl.base 30) s0
      (memRegion out 24 ∗ memRegion (s0.sp - 32#64) 32)
      (sepPost (fun sf =>
        sf.sp = s0.sp - 32#64 ∧ sf.readReg64 .fp = s0.sp - 32#64 ∧
        sf.readReg64 .lr = nestedBytePl42.base + 44#64 ∧
        sf.readReg64 .x0 = data ∧ sf.readReg64 .x1 = BitVec.ofNat 64 capacity ∧
        sf.readReg64 .x19 = BitVec.ofNat 64 capacity ∧ sf.readReg64 .x20 = out ∧
        nestedByteGrowStable s0 sf)
        (memRegion out 24 ∗ nestedByteFinishSaved (s0.sp - 32#64) s0)) := by
  apply MultiPlacedLib.seq_codeLoaded (mid := nestedBytePl5.base) hcl
  refine SepWP.bind_sepPost
    (nestedByte_finish_realloc_enter s0 out data oldCapacity capacity hold holdb hcap
      hpc hrun hsp hx0 hx1 hx2 hx3) (F := emp) (by sep_frame) ?_
  intro sm hpcm hrunm hm
  rcases hm with ⟨hspm, hfpm, hlrm, h0m, h1m, h2m, h3m, h19m, h20m, hstablem⟩
  apply SepWP.done hpcm hrunm
  intro hclm
  apply MultiPlacedLib.sepWP_of_other_block (j := 5) (by decide) hclm
  refine SepWP.done_sepPost
    (nestedByte_realloc_shim sm data oldCapacity capacity hpos (by omega) hpcm hrunm
      h0m h1m h2m h3m)
    (F := memRegion out 24 ∗ nestedByteFinishSaved (s0.sp - 32#64) s0)
    (by sep_frame) ?_ (by sep_entail)
  intro sf _ _ hf
  rcases hf with ⟨h0f, h1f, hlrf, hspf, hcsf, hprocf⟩
  have hstablef := nestedByteGrowStable_of_calleeSaved hcsf hprocf
  refine ⟨hspf.trans hspm, ?_, hlrf.trans hlrm, h0f, h1f, ?_, ?_,
    nestedByteGrowStable_trans hstablem hstablef⟩
  all_goals
    unfold CalleeSavedPreserved at hcsf
    simp_all

end CaseStudies.AlloyRlp.Proofs
