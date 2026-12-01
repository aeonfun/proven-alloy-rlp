module

public import CaseStudies.AlloyRlp.Proofs.HeapVecU8AllocatorPrefix
public import CaseStudies.AlloyRlp.Proofs.HeapOomSnapshot

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Exact no-orphan witnesses compose across repeated calls, including
unmapping and later remapping the same address. No monotone-mapping premise. -/
theorem heapVecU8_noOrphan_trans {ivs0 ivsm ivsf : List (BitVec 64 × Nat)}
    {s0 sm sf : State}
    (hfirst : MallocngNoOrphanMappings ivs0 ivsm s0.mem sm.mem)
    (hnext : MallocngNoOrphanMappings ivsm ivsf sm.mem sf.mem) :
    MallocngNoOrphanMappings ivs0 ivsf s0.mem sf.mem := by
  intro a hfinal horiginal
  cases hm : (sm.mem.perm a).mapped with
  | false => exact hnext a hfinal (Or.inl hm)
  | true => exact hnext a hfinal (Or.inr (hfirst a hm horiginal))

/-- After consuming a previous post-environment at the next allocator call,
retain its pure witness to compose the next post-environment. The old heap
resource is not duplicated. -/
theorem heapVecU8_postEnv_trans (J : MallocngIface) (γ : GhostName)
    (A : VerifiedLibraries.Mallocng.MallocngAddrs) (tp brkStart : BitVec 64)
    (b : MallocngBudget) (ivs0 ivsm : List (BitVec 64 × Nat)) (s0 sm sf : State)
    (hfirst : MallocngNoOrphanMappings ivs0 ivsm s0.mem sm.mem) :
    MallocngPostEnv J γ A tp brkStart b ivsm sm sf ⊢
      MallocngPostEnv J γ A tp brkStart b ivs0 s0 sf := by
  unfold MallocngPostEnv
  refine Entails.sepExists_mono fun ivsf => ?_
  exact Entails.pure_left fun hn =>
    Entails.pure_right (heapVecU8_noOrphan_trans hfirst hn) (Entails.refl _)

theorem heapVecU8_postEnv_prefix (J : MallocngIface) (γ : GhostName)
    (A : VerifiedLibraries.Mallocng.MallocngAddrs) (tp brkStart : BitVec 64)
    (b : MallocngBudget) (ivs : List (BitVec 64 × Nat)) (s0 sm sf : State)
    (hperm : sm.mem.perm = s0.mem.perm) :
    MallocngPostEnv J γ A tp brkStart b ivs sm sf =
      MallocngPostEnv J γ A tp brkStart b ivs s0 sf := by
  simp only [MallocngPostEnv, MallocngNoOrphanMappings, hperm]

theorem heapVecU8_callAccounting_prefix {s0 sm sf : State} {count bytes : Nat}
    (hproc : MallocngProcPreserved s0 sm) (hperm : sm.mem.perm = s0.mem.perm)
    (haccount : MallocngCallAccounting count bytes sm sf) :
    MallocngCallAccounting count bytes s0 sf := by
  constructor
  · have hp := haccount.1
    unfold MallocngProcPreserved at *
    simp_all
  · simpa only [MallocngMappedDelta, hperm] using haccount.2

/-- The whole first-allocation finish-grow routine, including the real
marker, System shim, malloc call, and saved-frame return. Its only allocator
premise is hAlloc; OOM remains the original exact allocator predicate. -/
theorem heapVecU8_finish_malloc [RlpHeapPlaced] {J : MallocngIface}
    (hAlloc : AllocatorContract J heapMpl) (γ : GhostName)
    (s0 : State) (out tp brkStart : BitVec 64) (capacity : Nat)
    (b : MallocngBudget) (ivs : List (BitVec 64 × Nat))
    (hpos : 0 < capacity) (hcap : capacity < 2^63)
    (hreq : capacity ≤ MallocngMaxAllocSize)
    (hpc : s0.pc = heapPl66.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx0 : s0.readReg64 .x0 = out)
    (hx1 : s0.readReg64 .x1 = 0#64)
    (hx3 : s0.readReg64 .x3 = BitVec.ofNat 64 capacity)
    (hcl : alloyRlpHeapMultiLib.CodeLoaded heapMpl s0.mem) :
    let A := mallocngAddrsOfPlacement (heapAllocatorSparsePlacement heapMpl)
    SepWP (heapPC66.rebase heapPl66.base (fun _ => none)) (s0.readReg64 .lr) s0
      ((memRegion out 24 ∗ memRegion (s0.sp - 32#64) 32) ∗
        MallocngEnv J γ A tp brkStart b ivs s0 ∗
        stackFrameAt (s0.sp - 32#64) mallocngStackBytes)
      (fun sf Q =>
        sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧
        sf.readReg64 .lr = s0.readReg64 .lr ∧ MallocngProcPreserved s0 sf ∧
        ∃ data : BitVec 64, data ≠ 0#64 ∧ 16 ∣ data.toNat ∧
          data.toNat + capacity < 2^64 ∧
          MallocngCallAccounting 16 (MallocngStepBound capacity b.peakCount) s0 sf ∧
          (Q ⊢
            ((out ↦₆₄ 0#64) ∗ ((out + 8#64) ↦₆₄ data) ∗
              ((out + 16#64) ↦₆₄ BitVec.ofNat 64 capacity) ∗
              memRegion (s0.sp - 32#64) 32) ∗
            (J.Block γ data capacity ∗ memRegion data capacity) ∗
            MallocngPostEnv J γ A tp brkStart (mallocngAllocBudget true capacity b) ivs s0 sf ∗
            stackFrameAt (s0.sp - 32#64) mallocngStackBytes))
      (fun sf => ⌜HeapU8GrowthOom heapMpl J γ tp brkStart capacity b ivs s0 sf⌝) := by
  dsimp only
  apply MultiPlacedLib.seq_codeLoaded (mid := heapMpl.base 44) hcl
  have hpref := heapVecU8_finish_to_malloc_preserved s0 out capacity hpos hcap
    hpc hrun hsp hcl hx0 hx1 hx3
  have hpref' : SepWP _ _ _ _
      (sepPost (fun sm => Steps (heapPC66.rebase heapPl66.base (fun _ => none)) s0 sm ∧
        ProofLib.NonSyscallPreserved s0 sm ∧
        sm.sp = s0.sp - 32#64 ∧ sm.readReg64 .fp = s0.sp - 32#64 ∧
        sm.readReg64 .lr = heapPl66.base + 100#64 ∧
        sm.readReg64 .x0 = BitVec.ofNat 64 capacity ∧
        sm.readReg64 .x19 = BitVec.ofNat 64 capacity ∧ sm.readReg64 .x20 = out ∧
        heapU8GrowStable s0 sm)
        (memRegion out 24 ∗ heapU8FinishSaved (s0.sp - 32#64) s0))
      (fun sf => ⌜HeapU8GrowthOom heapMpl J γ tp brkStart capacity b ivs s0 sf⌝) :=
    SepWP.mono (heapVecU8_with_steps hpref)
      (fun _ _ _ _ hp => ⟨⟨hp.1, hp.2.1, hp.2.2.1⟩, hp.2.2.2⟩)
  refine SepWP.bind_sepPost hpref'
    (F := MallocngEnv J γ
      (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement heapMpl)) tp brkStart b ivs s0 ∗
      stackFrameAt (s0.sp - 32#64) mallocngStackBytes) (by sep_entail) ?_
  intro sm hpcm hrunm hm
  rcases hm with ⟨hsteps, hvm, hspm, hfpm, hlrm, h0m, h19m, h20m, hstablem⟩
  apply SepWP.done hpcm hrunm
  intro hclm
  have hprocm : MallocngProcPreserved s0 sm := by
    rcases hstablem with ⟨_, _, _, _, _, _, _, _, _, hp⟩
    exact hp
  have hspal : sm.spAligned = true := by
    unfold State.spAligned at *
    rw [hspm]
    bv_bits
  have hbound : (BitVec.ofNat 64 capacity).toNat = capacity := by
    simp only [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  apply MultiPlacedLib.sepWP_of_other_block (j := 12) (by decide) hclm
  have hret := heapVecU8_malloc_finish_return hAlloc γ s0 sm out
    (BitVec.ofNat 64 capacity) tp brkStart b ivs (by simpa only [hbound] using hreq)
    hpcm hrunm hspal h0m h19m h20m hlrm hstablem hclm
  have hret := heap_sepWP_oom_fact hret
    (φ := sm.mem ⊨ MallocngEnv J γ (heapEntryMallocngAddrs heapMpl)
      tp brkStart b ivs sm) (by
      intro R hm
      exact heap_satisfies_left (heap_satisfies_left (heap_satisfies_left hm)))
  refine SepWP.mono (SepWP.weaken_pre ?_ (hret)) ?_ ?_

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
          (mallocngAllocBudget true capacity b) ivs s0 sm sf hvm.2.1] using hQ
  · intro sf R hs hm
    simp only [sepConj_assoc, satisfies_pure_sepConj, hbound] at hm ⊢
    exact ⟨⟨sm, heapAllocatorTerminalOom_prefix_steps
      (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _)
      rfl hsteps, hrunm, Or.inl ⟨hpcm, by rw [h0m, hbound]⟩, hm.2.1, ⟨ivs, hm.1, heapOom_noOrphan_of_perm ivs hvm.2.1⟩⟩, hm.2.2⟩

/-- Whole repeated-growth finish-grow routine. The old block is used exactly
once by realloc, with its initialized prefix retained on the new block and
the exact budget/no-orphan transition indexed by the original entry state. -/
theorem heapVecU8_finish_realloc [RlpHeapPlaced] {J : MallocngIface}
    (hAlloc : AllocatorContract J heapMpl) (γ : GhostName)
    (s0 : State) (out oldData tp brkStart : BitVec 64) (oldCapacity capacity : Nat)
    (oldBs : List (BitVec 8)) (b : MallocngBudget) (ivs : List (BitVec 64 × Nat))
    (hold : 0 < oldCapacity) (holdb : oldCapacity < 2^64)
    (hpos : 0 < capacity) (hcap : capacity < 2^63)
    (hreq : capacity ≤ MallocngMaxAllocSize)
    (hpc : s0.pc = heapPl66.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx0 : s0.readReg64 .x0 = out)
    (hx1 : s0.readReg64 .x1 = BitVec.ofNat 64 oldCapacity)
    (hx2 : s0.readReg64 .x2 = oldData)
    (hx3 : s0.readReg64 .x3 = BitVec.ofNat 64 capacity)
    (hcl : alloyRlpHeapMultiLib.CodeLoaded heapMpl s0.mem) :
    let A := mallocngAddrsOfPlacement (heapAllocatorSparsePlacement heapMpl)
    let kept := oldBs.take capacity
    SepWP (heapPC66.rebase heapPl66.base (fun _ => none)) (s0.readReg64 .lr) s0
      ((memRegion out 24 ∗ memRegion (s0.sp - 32#64) 32) ∗
        ⌜(MallocngInitBlock J γ).pureWf oldData (oldCapacity, oldBs)⌝ ∗
        (MallocngInitBlock J γ).interp oldData (oldCapacity, oldBs) ∗
        MallocngEnv J γ A tp brkStart b ivs s0 ∗
        stackFrameAt (s0.sp - 32#64) mallocngStackBytes)
      (fun sf Q =>
        sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧
        sf.readReg64 .lr = s0.readReg64 .lr ∧ MallocngProcPreserved s0 sf ∧
        ∃ data : BitVec 64, data ≠ 0#64 ∧ 16 ∣ data.toNat ∧
          data.toNat + capacity < 2^64 ∧ kept.length ≤ capacity ∧
          MallocngCallAccounting 16
            (MallocngStepBound (capacity + MaxAlignedAllocAlign) b.peakCount) s0 sf ∧
          (Q ⊢
            ((out ↦₆₄ 0#64) ∗ ((out + 8#64) ↦₆₄ data) ∗
              ((out + 16#64) ↦₆₄ BitVec.ofNat 64 capacity) ∗
              memRegion (s0.sp - 32#64) 32) ∗
            (MallocngInitBlock J γ).interp data (capacity, kept) ∗
            MallocngPostEnv J γ A tp brkStart
              (mallocngReallocBudget true (some (oldCapacity, oldBs)) capacity b) ivs s0 sf ∗
            stackFrameAt (s0.sp - 32#64) mallocngStackBytes))
      (fun sf =>
        ⌜HeapU8GrowthOom heapMpl J γ tp brkStart (capacity + MaxAlignedAllocAlign) b ivs s0 sf⌝) := by
  dsimp only
  apply MultiPlacedLib.seq_codeLoaded (mid := heapMpl.base 52) hcl
  have hpref := heapVecU8_finish_to_realloc_preserved s0 out oldData oldCapacity capacity
    hold holdb hpos hcap hpc hrun hsp hcl hx0 hx1 hx2 hx3
  have hpref' : SepWP _ _ _ _
      (sepPost (fun sm => Steps (heapPC66.rebase heapPl66.base (fun _ => none)) s0 sm ∧
        ProofLib.NonSyscallPreserved s0 sm ∧
        sm.sp = s0.sp - 32#64 ∧ sm.readReg64 .fp = s0.sp - 32#64 ∧
        sm.readReg64 .lr = heapPl66.base + 44#64 ∧
        sm.readReg64 .x0 = oldData ∧ sm.readReg64 .x1 = BitVec.ofNat 64 capacity ∧
        sm.readReg64 .x19 = BitVec.ofNat 64 capacity ∧ sm.readReg64 .x20 = out ∧
        heapU8GrowStable s0 sm)
        (memRegion out 24 ∗ heapU8FinishSaved (s0.sp - 32#64) s0))
      (fun sf => ⌜HeapU8GrowthOom heapMpl J γ tp brkStart (capacity + MaxAlignedAllocAlign) b ivs s0 sf⌝) :=
    SepWP.mono (heapVecU8_with_steps hpref)
      (fun _ _ _ _ hp => ⟨⟨hp.1, hp.2.1, hp.2.2.1⟩, hp.2.2.2⟩)
  refine SepWP.bind_sepPost hpref'
    (F := ⌜(MallocngInitBlock J γ).pureWf oldData (oldCapacity, oldBs)⌝ ∗
      (MallocngInitBlock J γ).interp oldData (oldCapacity, oldBs) ∗
      MallocngEnv J γ
        (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement heapMpl)) tp brkStart b ivs s0 ∗
      stackFrameAt (s0.sp - 32#64) mallocngStackBytes)
    (by dsimp only [MallocngInitBlock]; sep_entail) ?_
  intro sm hpcm hrunm hm
  rcases hm with ⟨hsteps, hvm, hspm, hfpm, hlrm, h0m, h1m, h19m, h20m, hstablem⟩
  apply SepWP.done hpcm hrunm
  intro hclm
  have hprocm : MallocngProcPreserved s0 sm := by
    rcases hstablem with ⟨_, _, _, _, _, _, _, _, _, hp⟩
    exact hp
  have hspal : sm.spAligned = true := by
    unfold State.spAligned at *
    rw [hspm]
    bv_bits
  have hbound : (BitVec.ofNat 64 capacity).toNat = capacity := by
    simp only [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  apply MultiPlacedLib.sepWP_of_other_block (j := 12) (by decide) hclm
  have hret := heapVecU8_realloc_finish_return hAlloc γ s0 sm out oldData
    (BitVec.ofNat 64 capacity) tp brkStart oldCapacity oldBs b ivs
    (by simpa only [hbound] using hreq)
    hpcm hrunm hspal h0m h1m h19m h20m hlrm hstablem hclm
  have hret := heap_sepWP_oom_fact hret
    (φ := sm.mem ⊨ MallocngEnv J γ (heapEntryMallocngAddrs heapMpl)
      tp brkStart b ivs sm) (by
      intro R hm
      exact heap_satisfies_left (Satisfies.drop_left (Satisfies.drop_left
        (heap_satisfies_left (heap_satisfies_left hm)))))
  refine SepWP.mono (SepWP.weaken_pre ?_ (hret)) ?_ ?_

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
          (mallocngReallocBudget true (some (oldCapacity, oldBs)) capacity b)
          ivs s0 sm sf hvm.2.1] using hQ
  · intro sf R hs hm
    simp only [sepConj_assoc, satisfies_pure_sepConj, hbound] at hm ⊢
    exact ⟨⟨sm, heapAllocatorTerminalOom_prefix_steps
      (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _)
      rfl hsteps, hrunm, Or.inr ⟨hpcm, by rw [h1m, hbound]⟩, hm.2.1, ⟨ivs, hm.1, heapOom_noOrphan_of_perm ivs hvm.2.1⟩⟩, hm.2.2⟩

end CaseStudies.AlloyRlp.Proofs
