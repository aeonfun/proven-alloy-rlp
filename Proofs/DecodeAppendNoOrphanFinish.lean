module

public import CaseStudies.AlloyRlp.Proofs.DecodeAppendIvsResume
import all CaseStudies.AlloyRlp.Proofs.DecodeAppendRestrictedRecheck
public import CaseStudies.AlloyRlp.Proofs.DecodeAppendAllocatorFinish

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib ProofLib.StdStartup VerifiedLibraries.Mallocng
open VerifiedLibraries.Mallocng.Proofs
arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Actual failure with the exact call-local budget, including peak cost.
This prevents loop packaging from forgetting the ghost-budget relation. -/
def AppendNoOrphanGrowthOom (budget : MallocngBudget) (ivs0 : List (BitVec 64 × Nat))
    (mpl : MultiPlacement) (request peak : Nat) (s0 sf : State) : Prop :=
  ∃ sc : State, ∃ ivs : List (BitVec 64 × Nat),
    Steps ((alloyRlpTierCHeapMultiLib.blockProgram mpl 0).withSvc allocMallocng) s0 sc ∧
    sc.status = .Running ∧
    ((sc.pc = mpl.base 22 ∧ request = (sc.readReg64 .x0).toNat) ∨
      (sc.pc = mpl.base 30 ∧ request = (sc.readReg64 .x1).toNat + MaxAlignedAllocAlign)) ∧
    AppendFailureEnvIvsAt mpl budget ivs sc ∧ budget.peakCount = peak ∧
    MallocngNoOrphanMappings ivs0 ivs s0.mem sc.mem ∧
    ((sc.pc = mpl.base 22 ∧ MallocngTightOomCond allocMallocng request peak sc sf) ∨
      (sc.pc = mpl.base 30 ∧ MallocngTightOomCond allocMallocng
        (request - MaxAlignedAllocAlign) peak sc sf))

theorem appendNoOrphanGrowthOom_prefix_steps {mpl : MultiPlacement} {P : Program} {s0 sc : State}
    (hn : ∀ pc, P.externAt? pc = none) (hs : P.svc = allocMallocng) (he : Steps P s0 sc) :
    Steps ((alloyRlpTierCHeapMultiLib.blockProgram mpl 0).withSvc allocMallocng) s0 sc := by
  apply Steps.of_sameHooks (Q := P) _ hs he
  intro pc
  rw [hn pc, Program.withSvc_externAt?, MultiPlacedLib.externAt?_blockProgram_none]

theorem appendNoOrphanGrowthOom_prefix (budget : MallocngBudget) (ivs : List (BitVec 64 × Nat))
    {mpl : MultiPlacement} {request peak : Nat} {P : Program} {s0 sm sf : State}
    (hn : ∀ pc, P.externAt? pc = none) (hsvc : P.svc = allocMallocng)
    (hs : Steps P s0 sm) (hv : ProofLib.NonSyscallPreserved s0 sm)
    (ho : AppendNoOrphanGrowthOom budget ivs mpl request peak sm sf) :
    AppendNoOrphanGrowthOom budget ivs mpl request peak s0 sf := by
  rcases ho with ⟨sc, ivsc, hc, hr, hp, he, hpeak, hno, ho⟩
  refine ⟨sc, ivsc, (appendNoOrphanGrowthOom_prefix_steps hn hsvc hs).trans hc,
    hr, hp, he, hpeak, ?_, ho⟩
  intro a hm hi
  apply hno a hm
  rcases hi with hi | hi
  · exact Or.inl (by simpa only [hv.2.1] using hi)
  · exact Or.inr hi

def AppendNoOrphanChildOom (budget : MallocngBudget) (ivs : List (BitVec 64 × Nat))
    (mpl : MultiPlacement) (requestBound peakBound : Nat) (s0 sf : State) : Prop :=
  ∃ request peak, request ≤ requestBound ∧ peak ≤ peakBound ∧
    AppendNoOrphanGrowthOom budget ivs mpl request peak s0 sf

/-- Complete first-allocation finish_grow, preserving actual allocator
ownership, accounting and the reachable terminal-OOM call witness. -/
theorem appendNoOrphan_finish_malloc [RlpTierCHeapPlaced] {J : MallocngIface}
    (hAlloc : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl → appendProvedAllocator J (appendAllocatorHeapPlacement mpl)) (γ : GhostName)
    (s0 : State) (out oldData tp brkStart : BitVec 64) (capacity : Nat)
    (b : MallocngBudget) (ivs : List (BitVec 64 × Nat))
    (hmin : 4 ≤ capacity) (hcap : capacity < 2^60)
    (hreq : (8 * capacity) ≤ MallocngMaxAllocSize)
    (hpc : s0.pc = tchPl8.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx0 : s0.readReg64 .x0 = out)
    (hx1 : s0.readReg64 .x1 = 0#64)
    (hx2 : s0.readReg64 .x2 = oldData)
    (hx3 : s0.readReg64 .x3 = BitVec.ofNat 64 capacity)
    (hx4 : s0.readReg64 .x4 = 8#64) (hx5 : s0.readReg64 .x5 = 8#64)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded tchMpl s0.mem) :
    let A := mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (appendAllocatorHeapPlacement tchMpl))
    SepWP ((tchPC8.rebase tchPl8.base (fun _ => none)).withSvc allocMallocng) (s0.readReg64 .lr) s0
      ((memRegion out 24 ∗ memRegion (s0.sp - 48#64) 48) ∗
        MallocngEnv J γ A tp brkStart b ivs s0 ∗
        stackFrameAt (s0.sp - 48#64) mallocngStackBytes)
      (fun sf Q =>
        sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧
        sf.readReg64 .lr = s0.readReg64 .lr ∧ MallocngProcPreserved s0 sf ∧
        ∃ data : BitVec 64, data ≠ 0#64 ∧ 16 ∣ data.toNat ∧
          data.toNat + (8 * capacity) < 2^64 ∧
          MallocngCallAccounting 16 (MallocngStepBound (8 * capacity) b.peakCount) s0 sf ∧
          (Q ⊢
            ((out ↦₆₄ 0#64) ∗ ((out + 8#64) ↦₆₄ data) ∗
              ((out + 16#64) ↦₆₄ BitVec.ofNat 64 (8 * capacity)) ∗
              memRegion (s0.sp - 48#64) 48) ∗
            (J.Block γ data (8 * capacity) ∗ memRegion data (8 * capacity)) ∗
            MallocngPostEnv J γ A tp brkStart (mallocngAllocBudget true (8 * capacity) b) ivs s0 sf ∗
            stackFrameAt (s0.sp - 48#64) mallocngStackBytes))
      (fun sf => ⌜AppendNoOrphanGrowthOom b ivs tchMpl (8 * capacity) b.peakCount s0 sf⌝) := by
  dsimp only
  apply MultiPlacedLib.seq_codeLoaded (mid := tchMpl.base 22) hcl
  have hpref := AppendRestrictedRechecked.CaseStudies.AlloyRlp.Proofs.append_finish_to_malloc_preserved s0 out oldData capacity hmin hcap
    hpc hrun hsp hx0 hx1 hx2 hx3 hx4 hx5 hcl
  have hpref' : SepWP _ _ _ _
      (sepPost (fun sm => Steps ((tchPC8.rebase tchPl8.base (fun _ => none)).withSvc allocMallocng) s0 sm ∧
        ProofLib.NonSyscallPreserved s0 sm ∧
        sm.sp = s0.sp - 48#64 ∧ sm.readReg64 .fp = s0.sp - 48#64 ∧
        sm.readReg64 .lr = tchPl8.base + 200#64 ∧
        sm.readReg64 .x0 = BitVec.ofNat 64 (8 * capacity) ∧
        sm.readReg64 .x19 = out ∧ sm.readReg64 .x20 = BitVec.ofNat 64 (8 * capacity) ∧
        sm.readReg64 .x21 = 8#64 ∧
        appendFinishStable s0 sm)
        (memRegion out 24 ∗ appendFinishSaved (s0.sp - 48#64) s0))
      (fun sf => ⌜AppendNoOrphanGrowthOom b ivs tchMpl (8 * capacity) b.peakCount s0 sf⌝) :=
    SepWP.mono (heapVecU8_sepPost_with_steps hpref) (fun _ _ _ _ hp => hp)
      (by wp_close_oom_default)
  refine SepWP.bind_sepPost hpref'
    (F := MallocngEnv J γ
      (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (appendAllocatorHeapPlacement tchMpl))) tp brkStart b ivs s0 ∗
      stackFrameAt (s0.sp - 48#64) mallocngStackBytes) (by sep_entail) ?_
  intro sm hpcm hrunm hm
  rcases hm with ⟨hsteps, hvm, hspm, hfpm, hlrm, h0m, h19m, h20m, h21m, hstablem⟩
  apply SepWP.done hpcm hrunm
  intro hclm
  have hprocm : MallocngProcPreserved s0 sm := by
    rcases hstablem with ⟨_, _, _, _, _, _, _, _, hp⟩
    exact hp
  have hspal : sm.spAligned = true := by
    unfold State.spAligned at *
    rw [hspm]
    bv_bits
  have hbound : (BitVec.ofNat 64 (8 * capacity)).toNat = (8 * capacity) := by
    simp only [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  have hret := appendIvs_malloc_finish_return hAlloc γ s0 sm out
    (BitVec.ofNat 64 (8 * capacity)) tp brkStart b ivs (by simpa only [hbound] using hreq)
    hpcm hrunm hspal h0m h19m h20m hlrm hstablem hclm
  refine SepWP.mono (SepWP.weaken_pre ?_ hret) ?_ ?_
  · rw [hspm, ← heapVecU8_env_prefix J γ _ tp brkStart b ivs s0 sm hprocm hvm.2.2.1]
    sep_entail
  · intro sf Pf hpcf hrunf hpost
    rcases hpost with ⟨hspf, hcsf, hlrf, hprocf, data, hne, halign, hwrap, haccount, hQ⟩
    refine ⟨?_, hcsf, hlrf, hprocf, data, hne, halign, ?_, ?_, ?_⟩
    · rw [hspm] at hspf
      simpa only [BitVec.sub_add_cancel] using hspf
    · simpa only [hbound] using hwrap
    · exact heapVecU8_callAccounting_prefix hprocm hvm.2.1
        (by simpa only [hbound] using haccount)
    · simpa only [hspm, hbound,
        heapVecU8_postEnv_prefix J γ _ tp brkStart
          (mallocngAllocBudget true (8 * capacity) b) ivs s0 sm sf hvm.2.1] using hQ
  · intro sf R hs hm
    simp only [satisfies_pure_sepConj, hbound] at hm ⊢
    exact ⟨⟨sm, ivs, appendNoOrphanGrowthOom_prefix_steps
      (by intro pc; rw [Program.withSvc_externAt?]; exact PlacedLib.externAt?_program_rebase_none _ _ _ _)
      rfl hsteps, hrunm, Or.inl ⟨hpcm, by rw [h0m, hbound]⟩, hm.1.1, rfl, heap_noOrphan_of_perm ivs hvm.2.1, Or.inl ⟨hpcm, hm.1.2⟩⟩, hm.2⟩


/-- Complete repeated-growth finish_grow with exact old-token consumption,
initialized-prefix retention, replacement budget and reachable OOM witness. -/
theorem appendNoOrphan_finish_realloc [RlpTierCHeapPlaced] {J : MallocngIface}
    (hAlloc : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl → appendProvedAllocator J (appendAllocatorHeapPlacement mpl)) (γ : GhostName)
    (s0 : State) (out oldData tp brkStart : BitVec 64) (oldCapacity capacity : Nat)
    (oldBs : List (BitVec 8)) (b : MallocngBudget) (ivs : List (BitVec 64 × Nat))
    (hold : 0 < oldCapacity) (holdb : oldCapacity < 2^64)
    (hmin : 4 ≤ capacity) (hcap : capacity < 2^60)
    (hreq : (8 * capacity) ≤ MallocngMaxAllocSize)
    (hpc : s0.pc = tchPl8.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx0 : s0.readReg64 .x0 = out)
    (hx1 : s0.readReg64 .x1 = BitVec.ofNat 64 oldCapacity)
    (hx2 : s0.readReg64 .x2 = oldData)
    (hx3 : s0.readReg64 .x3 = BitVec.ofNat 64 capacity)
    (hx4 : s0.readReg64 .x4 = 8#64) (hx5 : s0.readReg64 .x5 = 8#64)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded tchMpl s0.mem) :
    let A := mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (appendAllocatorHeapPlacement tchMpl))
    let kept := oldBs.take (8 * capacity)
    SepWP ((tchPC8.rebase tchPl8.base (fun _ => none)).withSvc allocMallocng) (s0.readReg64 .lr) s0
      ((memRegion out 24 ∗ memRegion (s0.sp - 48#64) 48) ∗
        ⌜(MallocngInitBlock J γ).pureWf oldData ((8 * oldCapacity), oldBs)⌝ ∗
        (MallocngInitBlock J γ).interp oldData ((8 * oldCapacity), oldBs) ∗
        MallocngEnv J γ A tp brkStart b ivs s0 ∗
        stackFrameAt (s0.sp - 48#64) mallocngStackBytes)
      (fun sf Q =>
        sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧
        sf.readReg64 .lr = s0.readReg64 .lr ∧ MallocngProcPreserved s0 sf ∧
        ∃ data : BitVec 64, data ≠ 0#64 ∧ 16 ∣ data.toNat ∧
          data.toNat + (8 * capacity) < 2^64 ∧ kept.length ≤ (8 * capacity) ∧
          MallocngCallAccounting 16
            (MallocngStepBound ((8 * capacity) + MaxAlignedAllocAlign) b.peakCount) s0 sf ∧
          (Q ⊢
            ((out ↦₆₄ 0#64) ∗ ((out + 8#64) ↦₆₄ data) ∗
              ((out + 16#64) ↦₆₄ BitVec.ofNat 64 (8 * capacity)) ∗
              memRegion (s0.sp - 48#64) 48) ∗
            (MallocngInitBlock J γ).interp data ((8 * capacity), kept) ∗
            MallocngPostEnv J γ A tp brkStart
              (mallocngReallocBudget true (some ((8 * oldCapacity), oldBs)) (8 * capacity) b) ivs s0 sf ∗
            stackFrameAt (s0.sp - 48#64) mallocngStackBytes))
      (fun sf =>
        ⌜AppendNoOrphanGrowthOom b ivs tchMpl ((8 * capacity) + MaxAlignedAllocAlign) b.peakCount s0 sf⌝) := by
  dsimp only
  apply MultiPlacedLib.seq_codeLoaded (mid := tchMpl.base 30) hcl
  have hpref := AppendRestrictedRechecked.CaseStudies.AlloyRlp.Proofs.append_finish_realloc_enter_preserved s0 out oldData oldCapacity capacity
    hold holdb hmin hcap hpc hrun hsp hx0 hx1 hx2 hx3 hx4 hx5
  have hpref' : SepWP _ _ _ _
      (sepPost (fun sm => Steps ((tchPC8.rebase tchPl8.base (fun _ => none)).withSvc allocMallocng) s0 sm ∧
        ProofLib.NonSyscallPreserved s0 sm ∧
        sm.sp = s0.sp - 48#64 ∧ sm.readReg64 .fp = s0.sp - 48#64 ∧
        sm.readReg64 .lr = tchPl8.base + 176#64 ∧
        sm.readReg64 .x0 = oldData ∧ sm.readReg64 .x1 = BitVec.ofNat 64 (8 * capacity) ∧
        sm.readReg64 .x19 = out ∧ sm.readReg64 .x20 = BitVec.ofNat 64 (8 * capacity) ∧
        sm.readReg64 .x21 = 8#64 ∧
        appendFinishStable s0 sm)
        (memRegion out 24 ∗ appendFinishSaved (s0.sp - 48#64) s0))
      (fun sf => ⌜AppendNoOrphanGrowthOom b ivs tchMpl ((8 * capacity) + MaxAlignedAllocAlign)
        b.peakCount s0 sf⌝) :=
    SepWP.mono (heapVecU8_sepPost_with_steps hpref) (fun _ _ _ _ hp => hp)
      (by wp_close_oom_default)
  refine SepWP.bind_sepPost hpref'
    (F := ⌜(MallocngInitBlock J γ).pureWf oldData ((8 * oldCapacity), oldBs)⌝ ∗
      (MallocngInitBlock J γ).interp oldData ((8 * oldCapacity), oldBs) ∗
      MallocngEnv J γ
        (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (appendAllocatorHeapPlacement tchMpl))) tp brkStart b ivs s0 ∗
      stackFrameAt (s0.sp - 48#64) mallocngStackBytes)
    (by dsimp only [MallocngInitBlock]; sep_entail) ?_
  intro sm hpcm hrunm hm
  rcases hm with ⟨hsteps, hvm, hspm, hfpm, hlrm, h0m, h1m, h19m, h20m, h21m, hstablem⟩
  apply SepWP.done hpcm hrunm
  intro hclm
  have hprocm : MallocngProcPreserved s0 sm := by
    rcases hstablem with ⟨_, _, _, _, _, _, _, _, hp⟩
    exact hp
  have hspal : sm.spAligned = true := by
    unfold State.spAligned at *
    rw [hspm]
    bv_bits
  have hbound : (BitVec.ofNat 64 (8 * capacity)).toNat = (8 * capacity) := by
    simp only [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  have hret := appendIvs_realloc_finish_return hAlloc γ s0 sm out oldData
    (BitVec.ofNat 64 (8 * capacity)) tp brkStart (8 * oldCapacity) oldBs b ivs
    (by simpa only [hbound] using hreq)
    hpcm hrunm hspal h0m h1m h19m h20m hlrm hstablem hclm
  refine SepWP.mono (SepWP.weaken_pre ?_ hret) ?_ ?_
  · rw [hspm, ← heapVecU8_env_prefix J γ _ tp brkStart b ivs s0 sm hprocm hvm.2.2.1]
    dsimp only [MallocngInitBlock]
    sep_entail
  · intro sf Pf hpcf hrunf hpost
    rcases hpost with ⟨hspf, hcsf, hlrf, hprocf, data,
      hne, halign, hwrap, hkept, haccount, hQ⟩
    refine ⟨?_, hcsf, hlrf, hprocf, data, hne, halign, ?_, ?_, ?_, ?_⟩
    · rw [hspm] at hspf
      simpa only [BitVec.sub_add_cancel] using hspf
    · simpa only [hbound] using hwrap
    · simpa only [hbound] using hkept
    · exact heapVecU8_callAccounting_prefix hprocm hvm.2.1
        (by simpa only [hbound] using haccount)
    · simpa only [hspm, hbound,
        heapVecU8_postEnv_prefix J γ _ tp brkStart
          (mallocngReallocBudget true (some ((8 * oldCapacity), oldBs)) (8 * capacity) b)
          ivs s0 sm sf hvm.2.1] using hQ
  · intro sf R hs hm
    simp only [satisfies_pure_sepConj, hbound] at hm ⊢
    exact ⟨⟨sm, ivs, appendNoOrphanGrowthOom_prefix_steps
      (by intro pc; rw [Program.withSvc_externAt?]; exact PlacedLib.externAt?_program_rebase_none _ _ _ _)
      rfl hsteps, hrunm, Or.inr ⟨hpcm, by rw [h1m, hbound]⟩, hm.1.1, rfl, heap_noOrphan_of_perm ivs hvm.2.1, Or.inr ⟨hpcm, by simpa using hm.1.2⟩⟩, hm.2⟩


end CaseStudies.AlloyRlp.Proofs
