module

public import CaseStudies.AlloyRlp.Proofs.DecodeAppendSharpRecheck
import all CaseStudies.AlloyRlp.Proofs.DecodeAppendSharpRecheck
public import CaseStudies.AlloyRlp.Proofs.DecodeAppendPhysicalExecution

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib ProofLib.StdStartup VerifiedLibraries.Mallocng
open VerifiedLibraries.Mallocng.Proofs
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Actual malloc/realloc failure at its true requested size. Alignment
slack no longer appears in the request bound of this execution certificate. -/
def AppendActualSharpOom (mpl : MultiPlacement) (bound peakBound : Nat)
    (s0 sf : State) : Prop :=
  ∃ request peak sc, request ≤ bound ∧ peak ≤ peakBound ∧
    Steps (alloyRlpTierCHeapMultiLib.blockProgram mpl 0) s0 sc ∧
    sc.status = .Running ∧
    ((sc.pc = mpl.base 22 ∧ request = (sc.readReg64 .x0).toNat ∧ request = 32) ∨
      (sc.pc = mpl.base 30 ∧ request = (sc.readReg64 .x1).toNat)) ∧
    AppendFailureEnv mpl peak sc ∧
    MallocngTightOomCond Syscall.standard request peak sc sf

theorem appendAllocator_malloc_realloc_ne [RlpTierCHeapPlaced] :
    tchMpl.base 22 ≠ tchMpl.base 30 := by
  intro he
  have hd := RlpTierCHeapPlaced.placeable.blocks_disjoint 22 30
    (by decide) (by decide) (by decide)
  change (tchMpl.base 22).toNat + 4 ≤ (tchMpl.base 30).toNat ∨
    (tchMpl.base 30).toNat + 4 ≤ (tchMpl.base 22).toNat at hd
  rw [he] at hd
  omega

theorem append_sharp_loop_to_standard [RlpTierCHeapPlaced]
    {bound peak : Nat} {s0 sf : State} (hb : 32 ≤ bound)
    (h : AppendSharpRechecked.CaseStudies.AlloyRlp.Proofs.AppendLoopOom
      tchMpl (bound + MaxAlignedAllocAlign) peak s0 sf) :
    AppendActualSharpOom tchMpl bound peak s0 sf := by
  rcases h with ⟨request, count, hr, hp, sc, hs, hrun, hcall, henv, ho⟩
  have hn : ∀ pc, (alloyRlpTierCHeapMultiLib.blockProgram tchMpl 0).externAt? pc = none :=
    fun _ => MultiPlacedLib.externAt?_blockProgram_none _ _ _ _
  have hs' := append_steps_alloc_to_standard hn rfl hs (Or.inl hrun)
  rcases ho with ⟨hpc, hreq, ho⟩ | ⟨hpc, ho⟩
  · subst request
    refine ⟨32, count, sc, hb, hp, hs', hrun, Or.inl ⟨hpc, ?_, rfl⟩,
      henv, append_tight_oom_to_standard ho⟩
    rcases hcall with ⟨_, he⟩ | ⟨_, he⟩
    · exact he
    · have hm : 32 < MaxAlignedAllocAlign := by decide
      omega
  · have hx : request - MaxAlignedAllocAlign = (sc.readReg64 .x1).toNat := by
      rcases hcall with ⟨hpc', _⟩ | ⟨_, he⟩
      · exact False.elim (appendAllocator_malloc_realloc_ne (hpc'.symm.trans hpc))
      · omega
    refine ⟨request - MaxAlignedAllocAlign, count, sc, by omega, hp,
      hs', hrun, Or.inr ⟨hpc, hx⟩, henv, append_tight_oom_to_standard ho⟩

/-- All-input actual append execution with exact normal reviewed postconditions,
physical conservation, and tight terminal-OOM evidence. In particular realloc's
refused request is its true new size, without the coarse alignment allowance.
This is an internal operational certificate: terminal OOM exclusion is still
required by the unchanged reviewed Tier C specification. -/
theorem append_execution_sharp_physical [RlpTierCHeapPlaced] (ctx : HeapContext)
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
         ⌜AppendActualSharpOom tchMpl
           (8 * appendLoopCapacityBound capacity (tierCDecodeSize bytes))
           (tierCPeakCount {ctx with iface := mallocngIface} (tierCDecodeSize bytes + 8 * capacity)) s0 sf⌝ ∗ R)) := by
  obtain ⟨sf, hs, hout⟩ :=
    AppendSharpRechecked.CaseStudies.AlloyRlp.Proofs.append_execution_all ctx
      (fun _ _ => rfl) bytes old data capacity oldConsumed oldError m R s0 hpc hrun hsp hpre hcl
  change Steps ((tchPC11.rebase tchPl11.base (fun _ => none)).withSvc allocMallocng) s0 sf at hs
  have hn : ∀ pc, (tchPC11.rebase tchPl11.base (fun _ => none)).externAt? pc = none :=
    fun _ => PlacedLib.externAt?_program_rebase_none _ _ _ _
  have hp := physPlusRw_steps_withSvc_alloc hn hs
  have hout' : _ := hout
  unfold AppendSharpRechecked.CaseStudies.AlloyRlp.Proofs.AppendExecutionResult at hout'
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
    exact ⟨append_sharp_loop_to_standard (by
      unfold appendLoopCapacityBound
      omega) h.2.1, h.2.2⟩

end CaseStudies.AlloyRlp.Proofs
