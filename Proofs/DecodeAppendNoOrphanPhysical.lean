module

public import CaseStudies.AlloyRlp.Proofs.DecodeAppendNoOrphanExecution
public import CaseStudies.AlloyRlp.Proofs.DecodeAppendSharpExecution
import all CaseStudies.AlloyRlp.Proofs.DecodeAppendRestrictedRecheck

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib ProofLib.StdStartup VerifiedLibraries.Mallocng
open VerifiedLibraries.Mallocng.Proofs
set_option maxHeartbeats 12000000
set_option Elab.async false

/-- Actual failing call with a current concrete heap whose historical peaks
fit the reviewed entry resource allowance. The exact preceding push count and
budget recurrence are retained, including errors after earlier appends. -/
def AppendActualNoOrphanOom (mpl : MultiPlacement) (ctx : HeapContext)
    (capacity length items : Nat) (s0 sf : State) : Prop :=
  ∃ count, count ≤ items ∧ ∃ request peak sc ivs,
    let b := appendBudgetAfter capacity length ctx.budget count
    b.peakCount ≤ tierCPeakCount ctx (items + 8 * capacity) ∧
    b.peakCost ≤ tierCPeakCost ctx (items + 8 * capacity) ∧
    request ≤ 8 * appendLoopCapacityBound capacity items ∧
    peak ≤ tierCPeakCount ctx (items + 8 * capacity) ∧
    Steps (alloyRlpTierCHeapMultiLib.blockProgram mpl 0) s0 sc ∧ sc.status = .Running ∧
    ((sc.pc = mpl.base 22 ∧ request = (sc.readReg64 .x0).toNat ∧ request = 32) ∨
      (sc.pc = mpl.base 30 ∧ request = (sc.readReg64 .x1).toNat)) ∧
    AppendFailureEnvIvsAt mpl b ivs sc ∧ b.peakCount = peak ∧
    MallocngNoOrphanMappings ctx.dynamicIvs ivs s0.mem sc.mem ∧
    MallocngTightOomCond Syscall.standard request peak sc sf

theorem append_noOrphan_oom_to_standard [RlpTierCHeapPlaced] (ctx : HeapContext)
    (capacity length items : Nat) (s0 sf : State)
    (hc : tierCBlockCount [8 * capacity] ≤ ctx.budget.liveCount)
    (hk : tierCBlockCost [8 * capacity] ≤ ctx.budget.liveCost) (hl : length ≤ capacity)
    (ho : AppendNoOrphanLoopOom tchMpl
      (8 * appendLoopCapacityBound capacity items + MaxAlignedAllocAlign)
      (tierCPeakCount ctx (items + 8 * capacity)) capacity length ctx.budget ctx.dynamicIvs items s0 sf) :
    AppendActualNoOrphanOom tchMpl ctx capacity length items s0 sf := by
  obtain ⟨count, hcount, hpn, hpc, request, peak, hr, hp, hg⟩ :=
    appendNoOrphanLoopOom_bounded ctx (items + 8 * capacity) capacity
      (appendLoopCapacityBound capacity items) capacity length items
      (8 * appendLoopCapacityBound capacity items + MaxAlignedAllocAlign)
      (tierCPeakCount ctx (items + 8 * capacity)) ctx.budget ctx.dynamicIvs s0 sf
      (appendBudgetInvariant_initial ctx _ capacity hc hk)
      (by unfold appendLoopCapacityBound; omega)
      (by unfold appendLoopCapacityBound; omega) hl
      (appendLoopCapacityBound_request capacity items) ho
  rcases hg with ⟨sc, ivs, hs, hrun, hcall, henv, heq, hno, hf⟩
  have hn : ∀ pc, (alloyRlpTierCHeapMultiLib.blockProgram tchMpl 0).externAt? pc = none :=
    fun _ => MultiPlacedLib.externAt?_blockProgram_none _ _ _ _
  have hs' := append_steps_alloc_to_standard hn rfl hs (Or.inl hrun)
  rcases hf with ⟨hpcCall, h32, ho⟩ | ⟨hpcCall, ho⟩
  · subst request
    refine ⟨count, hcount, 32, peak, sc, ivs, hpn, hpc, ?_, hp, hs', hrun,
      Or.inl ⟨hpcCall, ?_, rfl⟩, henv, heq, hno, append_tight_oom_to_standard ho⟩
    · unfold appendLoopCapacityBound
      omega
    · rcases hcall with ⟨_, he⟩ | ⟨_, he⟩
      · exact he
      · have hm : 32 < MaxAlignedAllocAlign := by decide
        omega
  · have hx : request - MaxAlignedAllocAlign = (sc.readReg64 .x1).toNat := by
      rcases hcall with ⟨hpc', _⟩ | ⟨_, he⟩
      · exact False.elim (appendAllocator_malloc_realloc_ne (hpc'.symm.trans hpcCall))
      · omega
    exact ⟨count, hcount, request - MaxAlignedAllocAlign, peak, sc, ivs, hpn, hpc,
      by omega, hp, hs', hrun, Or.inr ⟨hpcCall, hx⟩, henv, heq, hno,
      append_tight_oom_to_standard ho⟩

/-- All input bytes against exactly the reviewed precondition, now retaining
bounded historical peaks at the actual failed call as well as conservation.
No budget, growth, or input premise has been added to the decoder. -/
theorem append_execution_noOrphan_physical [RlpTierCHeapPlaced] (ctx : HeapContext)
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
         ⌜AppendActualNoOrphanOom tchMpl ctx capacity old.length (tierCDecodeSize bytes) s0 sf⌝ ∗ R)) := by
  have hp0 := hpre
  simp only [tierCAppendSpec, tierCHeapCallSpec, sepConj_assoc, satisfies_pure_sepConj] at hp0
  rcases hp0 with ⟨⟨_, hdom, _, _, _, _⟩, hmem⟩
  rcases hdom with ⟨_, hcount, hcost⟩
  have hshape := hmem
  simp only [tierCOwnedVec, List.length_map] at hshape
  have hsvec :
      (((old.map BitVec.toNat).map wordLE).flatten).length = 8 * old.length ∧
      old.length ≤ capacity ∧ data ≠ 0#64 ∧ data.toNat % 8 = 0 ∧
      8 * capacity < 2^63 ∧ data.toNat + 8 * capacity ≤ 2^64 := (extract_pure hshape).1
  have hroom : old.length ≤ capacity := hsvec.2.1
  obtain ⟨sf, hs, hout⟩ := append_noOrphan_execution_all ctx (fun _ _ => rfl)
    bytes old data capacity oldConsumed oldError m R s0 hpc hrun hsp hpre hcl
  have hn : ∀ pc, (tchPC11.rebase tchPl11.base (fun _ => none)).externAt? pc = none :=
    fun _ => PlacedLib.externAt?_program_rebase_none _ _ _ _
  have hp := physPlusRw_steps_withSvc_alloc hn hs
  unfold AppendNoOrphanExecutionResult at hout
  have hg : sf.status = .Running ∨ sf.status = .OutOfMemory := by
    rcases hout with h | h
    · exact Or.inl h.2.2.1
    · exact Or.inr h.1
  refine ⟨sf, append_steps_alloc_to_standard hn rfl hs hg, hp, ?_⟩
  rcases hout with h | h
  · exact Or.inl h
  · apply Or.inr
    refine ⟨h.1, ?_⟩
    rw [satisfies_pure_sepConj] at h ⊢
    exact ⟨append_noOrphan_oom_to_standard ctx capacity old.length (tierCDecodeSize bytes) s0 sf
      hcount hcost hroom h.2.1, h.2.2⟩

end CaseStudies.AlloyRlp.Proofs
