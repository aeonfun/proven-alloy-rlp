module

public import CaseStudies.AlloyRlp.Proofs.DecodeAppendTightRecheck
import all CaseStudies.AlloyRlp.Proofs.DecodeAppendTightRecheck
public import CaseStudies.AlloyRlp.Proofs.DecodeAppendPhysicalExecution

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib ProofLib.StdStartup VerifiedLibraries.Mallocng
open VerifiedLibraries.Mallocng.Proofs
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Tight OOM evidence transfers without widening either the requested bytes
or the sum of newly mapped bytes and the refused request. -/
theorem append_tight_oom_to_standard {request peak : Nat} {s0 sf : State}
    (h : MallocngTightOomCond allocMallocng request peak s0 sf) :
    MallocngTightOomCond Syscall.standard request peak s0 sf := by
  rcases h with ⟨hfs, htr, hsig, ivs, hl, hs, hc, ho⟩
  exact ⟨hfs, htr, hsig, ivs, hl, hs, hc, fun _ => ho append_allocSvc_sanitized⟩

/-- The actual standard-dispatcher allocator failure, with a tight request for
each entry and its reachable real malloc/realloc call retained. -/
def AppendActualTightOom (mpl : MultiPlacement) (bound peakBound : Nat)
    (s0 sf : State) : Prop :=
  ∃ request peak sc, request ≤ bound ∧ peak ≤ peakBound ∧
    Steps (alloyRlpTierCHeapMultiLib.blockProgram mpl 0) s0 sc ∧
    sc.status = .Running ∧
    ((sc.pc = mpl.base 22 ∧ request = (sc.readReg64 .x0).toNat) ∨
      (sc.pc = mpl.base 30 ∧ request = (sc.readReg64 .x1).toNat + MaxAlignedAllocAlign)) ∧
    AppendFailureEnv mpl peak sc ∧
    ((sc.pc = mpl.base 22 ∧ MallocngTightOomCond Syscall.standard request peak sc sf) ∨
      (sc.pc = mpl.base 30 ∧ MallocngTightOomCond Syscall.standard
        (request - MaxAlignedAllocAlign) peak sc sf))

theorem append_tight_loop_to_standard {mpl : MultiPlacement}
    {bound peak : Nat} {s0 sf : State}
    (h : AppendTightRechecked.CaseStudies.AlloyRlp.Proofs.AppendLoopOom mpl bound peak s0 sf) :
    AppendActualTightOom mpl bound peak s0 sf := by
  rcases h with ⟨request, count, hr, hp, sc, hs, hrun, hcall, henv, ho⟩
  have hn : ∀ pc, (alloyRlpTierCHeapMultiLib.blockProgram mpl 0).externAt? pc = none :=
    fun _ => MultiPlacedLib.externAt?_blockProgram_none _ _ _ _
  refine ⟨request, count, sc, hr, hp,
    append_steps_alloc_to_standard hn rfl hs (Or.inl hrun), hrun, hcall, henv, ?_⟩
  exact ho.imp (fun h => ⟨h.1, append_tight_oom_to_standard h.2⟩)
    (fun h => ⟨h.1, append_tight_oom_to_standard h.2⟩)

/-- All-input actual append execution with exact normal reviewed postconditions,
physical conservation, and tight terminal-OOM evidence. In particular realloc's
refused request is its true new size, without the coarse alignment allowance.
This is an internal operational certificate: terminal OOM exclusion is still
required by the unchanged reviewed Tier C specification. -/
theorem append_execution_tight_physical [RlpTierCHeapPlaced] (ctx : HeapContext)
    (bytes : List UInt8) (old : List (BitVec 64)) (data : BitVec 64) (capacity : Nat)
    (oldConsumed oldError : BitVec 64) (m : CallMemory) (R : SepProp) (s0 : State)
    (hpc : s0.pc = tchPl11.base) (hrun : s0.status = .Running) (hsp : s0.spAligned = true)
    (hpre : s0.mem ⊨ (tierCAppendSpec tchMpl
      {ctx with iface := mallocngIface} bytes old data capacity oldConsumed oldError).pre m s0 ∗ R)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded tchMpl s0.mem) :
    ∃ sf, Steps (tchPC11.rebase tchPl11.base (fun _ => none)) s0 sf ∧
      physPlusRw sf = physPlusRw s0 ∧
      ((sf.pc = s0.readReg64 .lr ∧ sf.sp = s0.sp ∧ sf.status = .Running ∧
        CalleeSavedPreserved s0 sf ∧ sf.mem ⊨ (tierCAppendSpec tchMpl
          {ctx with iface := mallocngIface} bytes old data capacity oldConsumed oldError).post m s0 sf ∗ R) ∨
       (sf.status = .OutOfMemory ∧ sf.mem ⊨
         ⌜AppendActualTightOom tchMpl
           (8 * appendLoopCapacityBound capacity (tierCDecodeSize bytes) + MaxAlignedAllocAlign)
           (tierCPeakCount {ctx with iface := mallocngIface} (tierCDecodeSize bytes + 8 * capacity)) s0 sf⌝ ∗ R)) := by
  obtain ⟨sf, hs, hout⟩ :=
    AppendTightRechecked.CaseStudies.AlloyRlp.Proofs.append_execution_all ctx
      (fun _ _ => rfl) bytes old data capacity oldConsumed oldError m R s0 hpc hrun hsp hpre hcl
  change Steps ((tchPC11.rebase tchPl11.base (fun _ => none)).withSvc allocMallocng) s0 sf at hs
  have hn : ∀ pc, (tchPC11.rebase tchPl11.base (fun _ => none)).externAt? pc = none :=
    fun _ => PlacedLib.externAt?_program_rebase_none _ _ _ _
  have hp := physPlusRw_steps_withSvc_alloc hn hs
  have hout' : _ := hout
  unfold AppendTightRechecked.CaseStudies.AlloyRlp.Proofs.AppendExecutionResult at hout'
  have hg : sf.status = .Running ∨ sf.status = .OutOfMemory := by
    rcases hout' with h | h
    · exact Or.inl h.2.2.1
    · exact Or.inr h.1
  refine ⟨sf, append_steps_alloc_to_standard hn rfl hs hg, hp, ?_⟩
  rcases hout' with h | h
  · exact Or.inl h
  · apply Or.inr
    refine ⟨h.1, ?_⟩
    rw [satisfies_pure_sepConj] at h ⊢
    exact ⟨append_tight_loop_to_standard h.2.1, h.2.2⟩

end CaseStudies.AlloyRlp.Proofs
