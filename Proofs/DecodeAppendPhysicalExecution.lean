module

public import CaseStudies.AlloyRlp.Proofs.DecodeAppendRestrictedRecheck
import all CaseStudies.AlloyRlp.Proofs.DecodeAppendRestrictedRecheck

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib ProofLib.StdStartup VerifiedLibraries.Mallocng
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- The restricted allocator's coarse OOM certificate implies the same
certificate for the real dispatcher; sanitization is proved for both. -/
theorem append_alloc_oom_to_standard {request peak : Nat} {s0 sf : State}
    (h : MallocngOomCond allocMallocng request peak s0 sf) :
    MallocngOomCond Syscall.standard request peak s0 sf := by
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1,
    fun _ => h.2.2.2.2 append_allocSvc_sanitized⟩

theorem append_restricted_loop_oom_to_standard {mpl : MultiPlacement}
    {bound peak : Nat} {s0 sf : State}
    (h : AppendRestrictedRechecked.CaseStudies.AlloyRlp.Proofs.AppendLoopOom mpl bound peak s0 sf) :
    AppendLoopOom mpl bound peak s0 sf := by
  unfold AppendRestrictedRechecked.CaseStudies.AlloyRlp.Proofs.AppendLoopOom at h
  rcases h with ⟨request, count, hr, hp, ho⟩
  unfold AppendRestrictedRechecked.CaseStudies.AlloyRlp.Proofs.AppendGrowthOom at ho
  rcases ho with ⟨sc, hs, hrun, hcall, ho⟩
  change Steps ((alloyRlpTierCHeapMultiLib.blockProgram mpl 0).withSvc allocMallocng) s0 sc at hs
  have hn : ∀ pc, (alloyRlpTierCHeapMultiLib.blockProgram mpl 0).externAt? pc = none :=
    fun _ => MultiPlacedLib.externAt?_blockProgram_none _ _ _ _
  exact ⟨request, count, hr, hp, sc,
    append_steps_alloc_to_standard hn rfl hs (Or.inl hrun), hrun, hcall,
    append_alloc_oom_to_standard ho⟩

theorem append_restricted_result_to_standard [RlpTierCHeapPlaced] (ctx : HeapContext)
    (bytes : List UInt8) (old : List (BitVec 64)) (data : BitVec 64) (capacity : Nat)
    (oldConsumed oldError : BitVec 64) (m : CallMemory) (R : SepProp) (s0 sf : State)
    (h : AppendRestrictedRechecked.CaseStudies.AlloyRlp.Proofs.AppendExecutionResult
      ctx bytes old data capacity oldConsumed oldError m R s0 sf) :
    AppendExecutionResult ctx bytes old data capacity oldConsumed oldError m R s0 sf := by
  unfold AppendRestrictedRechecked.CaseStudies.AlloyRlp.Proofs.AppendExecutionResult at h
  unfold AppendExecutionResult
  rcases h with h | h
  · exact Or.inl h
  · apply Or.inr
    refine ⟨h.1, ?_⟩
    rw [satisfies_pure_sepConj] at h ⊢
    exact ⟨append_restricted_loop_oom_to_standard h.2.1, h.2.2⟩

/-- All-input execution under the real standard dispatcher, together with
physical conservation even in the terminal-OOM alternative. Both actual
allocator entries and all non-allocator blocks are proved; no allocator axiom
or extra execution premise supplies this certificate. -/
theorem append_execution_physical [RlpTierCHeapPlaced] (ctx : HeapContext)
    (bytes : List UInt8) (old : List (BitVec 64)) (data : BitVec 64) (capacity : Nat)
    (oldConsumed oldError : BitVec 64)
    (m : CallMemory) (R : SepProp) (s0 : State)
    (hpc : s0.pc = tchPl11.base) (hrun : s0.status = .Running) (hsp : s0.spAligned = true)
    (hpre : s0.mem ⊨ (tierCAppendSpec tchMpl
      {ctx with iface := VerifiedLibraries.Mallocng.Proofs.mallocngIface}
      bytes old data capacity oldConsumed oldError).pre m s0 ∗ R)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded tchMpl s0.mem) :
    ∃ sf, Steps (tchPC11.rebase tchPl11.base (fun _ => none)) s0 sf ∧
      physPlusRw sf = physPlusRw s0 ∧
      AppendExecutionResult ctx bytes old data capacity oldConsumed oldError m R s0 sf := by
  obtain ⟨sf, hs, hout⟩ :=
    AppendRestrictedRechecked.CaseStudies.AlloyRlp.Proofs.append_execution_all ctx
      (fun _ _ => rfl) bytes old data capacity oldConsumed oldError m R s0 hpc hrun hsp hpre hcl
  change Steps ((tchPC11.rebase tchPl11.base (fun _ => none)).withSvc allocMallocng) s0 sf at hs
  have hn : ∀ pc, (tchPC11.rebase tchPl11.base (fun _ => none)).externAt? pc = none :=
    fun _ => PlacedLib.externAt?_program_rebase_none _ _ _ _
  have hp := physPlusRw_steps_withSvc_alloc hn hs
  have hr := append_restricted_result_to_standard ctx bytes old data capacity oldConsumed oldError m R s0 sf hout
  have hg : sf.status = .Running ∨ sf.status = .OutOfMemory := by
    rcases hr with h | h
    · exact Or.inl h.2.2.1
    · exact Or.inr h.1
  exact ⟨sf, append_steps_alloc_to_standard hn rfl hs hg, hp, hr⟩

end CaseStudies.AlloyRlp.Proofs
