module

public import CaseStudies.AlloyRlp.Proofs.NestedVecAllocatorFinish
public import CaseStudies.AlloyRlp.Proofs.HeapVecU8AllocatorGrow

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Whole first growth from grow-one's actual entry to its caller. The
allocator returns through both saved frames before the RawVec is rewritten;
the exact OOM condition remains indexed by the original grow-one entry. -/
theorem nestedOuter_grow_malloc_resources [RlpTierCHeapPlaced] {J : MallocngIface}
    (hAlloc : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl → AllocatorContract J (tierCAllocatorPlacement mpl)) (γ : GhostName)
    (s0 : State) (vec oldData tp brkStart : BitVec 64)
    (b : MallocngBudget) (ivs : List (BitVec 64 × Nat))
    (hpc : s0.pc = nestedPl45.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx0 : s0.readReg64 .x0 = vec)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem) :
    let A := mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
    SepWP (nestedPC45.rebase nestedPl45.base (fun _ => none)) (s0.readReg64 .lr) s0
      ((vec ↦₆₄ 0#64) ∗ ((vec + 8#64) ↦₆₄ oldData) ∗
        memRegion (s0.sp - 64#64) 64 ∗ memRegion (s0.sp - 112#64) 48 ∗
        MallocngEnv J γ A tp brkStart b ivs s0 ∗
        stackFrameAt (s0.sp - 112#64) mallocngStackBytes)
      (fun sf Q =>
        sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧
        sf.readReg64 .lr = s0.readReg64 .lr ∧ MallocngProcPreserved s0 sf ∧
        ∃ data : BitVec 64, data ≠ 0#64 ∧ 16 ∣ data.toNat ∧ data.toNat + 96 < 2^64 ∧
          MallocngCallAccounting 16 (MallocngStepBound 96 b.peakCount) s0 sf ∧
          (Q ⊢
            (vec ↦₆₄ 4#64) ∗ ((vec + 8#64) ↦₆₄ data) ∗
            memRegion (s0.sp - 64#64) 64 ∗ memRegion (s0.sp - 112#64) 48 ∗
            (J.Block γ data 96 ∗ memRegion data 96) ∗
            MallocngPostEnv J γ A tp brkStart (mallocngAllocBudget true 96 b) ivs s0 sf ∗
            stackFrameAt (s0.sp - 112#64) mallocngStackBytes))
      (fun sf => ⌜TierCAllocatorResourceOom J γ tp brkStart b ivs none 96 s0 sf⌝) := by
  dsimp only
  apply MultiPlacedLib.seq_codeLoaded (mid := nestedPl46.base) hcl
  have hp := nestedOuter_grow_enter_preserved s0 vec oldData 0 (by decide) hpc hrun hsp hx0
  have hp' : SepWP _ _ _ _
      (sepPost (fun sm => Steps (nestedPC45.rebase nestedPl45.base (fun _ => none)) s0 sm ∧
        ProofLib.NonSyscallPreserved s0 sm ∧
        sm.sp = s0.sp - 64#64 ∧ sm.readReg64 .fp = s0.sp - 32#64 ∧
        sm.readReg64 .lr = nestedPl45.base + 60#64 ∧ sm.readReg64 .x0 = s0.sp - 56#64 ∧
        sm.readReg64 .x1 = 0#64 ∧ sm.readReg64 .x2 = oldData ∧
        sm.readReg64 .x3 = 4#64 ∧ sm.readReg64 .x4 = 8#64 ∧ sm.readReg64 .x5 = 24#64 ∧
        sm.readReg64 .x19 = vec ∧
        sm.readReg64 .x20 = 4#64 ∧ heapU8GrowStable s0 sm)
        ((vec ↦₆₄ 0#64) ∗ ((vec + 8#64) ↦₆₄ oldData) ∗
          memRegion (s0.sp - 64#64) 32 ∗ heapU8GrowSaved (s0.sp - 64#64) s0))
      (fun sf => ⌜TierCAllocatorResourceOom J γ tp brkStart b ivs none 96 s0 sf⌝) :=
    SepWP.mono (heapVecU8_with_steps hp)
      (fun _ _ _ _ hp => ⟨⟨hp.1, hp.2.1, hp.2.2.1⟩, hp.2.2.2⟩)
  refine SepWP.bind_sepPost hp'
    (F := memRegion (s0.sp - 112#64) 48 ∗
      MallocngEnv J γ (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl)))
        tp brkStart b ivs s0 ∗ stackFrameAt (s0.sp - 112#64) mallocngStackBytes)
    (by sep_entail) ?_
  intro sm hpcm hrunm hm
  rcases hm with ⟨hsteps, hvm, hspm, hfpm, hlrm, h0m, h1m, h2m, h3m, h4m, h5m, h19m, h20m, hstablem⟩
  apply SepWP.done hpcm hrunm
  intro hclm
  have hprocm : MallocngProcPreserved s0 sm := by
    rcases hstablem with ⟨_, _, _, _, _, _, _, _, _, hp⟩
    exact hp
  have hspal : sm.spAligned = true := by
    unfold State.spAligned at *
    rw [hspm]
    bv_bits
  have hframe : sm.sp - 48#64 = s0.sp - 112#64 := by rw [hspm]; bv_arith
  have hsplit : memRegion (s0.sp - 64#64) 32 =
      memRegion (s0.sp - 64#64) 8 ∗ memRegion (s0.sp - 56#64) 24 := by
    rw [show (32 : Nat) = 8 + 24 by decide,
      memRegion_split (s0.sp - 64#64) 8 24 (by decide)]
    congr 2
    bv_arith
  apply MultiPlacedLib.sepWP_of_other_block (j := 46) (by decide) hclm
  apply MultiPlacedLib.seq_codeLoaded (mid := nestedPl45.base + 60#64) hclm
  have hf := nestedOuter_finish_malloc_resources hAlloc γ sm (s0.sp - 56#64) tp brkStart 4 b ivs
    (by decide) (by decide) (by decide) hpcm hrunm hspal h0m h1m h3m h4m h5m hclm
  rw [hlrm] at hf
  refine SepWP.weaken_pre ?_ (heapVecU8_seq_frame
    (F := (vec ↦₆₄ 0#64) ∗ ((vec + 8#64) ↦₆₄ oldData) ∗
      memRegion (s0.sp - 64#64) 8 ∗ heapU8GrowSaved (s0.sp - 64#64) s0)
    (SepWP.mono hf (fun _ _ _ _ hp => hp) ?_) ?_)
  · rw [hsplit, hframe, ← heapVecU8_env_prefix J γ _ tp brkStart b ivs s0 sm
      hprocm hvm.2.2.1]
    sep_entail
  · intro sf Q hs ho
    simp only [satisfies_pure_sepConj] at ho ⊢
    exact ⟨tierCAllocatorResourceOom_prefix
      (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _)
      rfl hsteps ho.1, ho.2⟩
  · intro sf Q hpcf hrunf hf
    rcases hf with ⟨hspf, hcsf, hlrf, hprocf, data, hne, halign, hwrap, haccount, hQ⟩
    apply SepWP.done hpcf hrunf
    intro hclf
    have hspaf : sf.spAligned = true := by simpa only [State.spAligned, hspf] using hspal
    have h19f : sf.readReg64 .x19 = vec := hcsf.1.trans h19m
    have h20f : sf.readReg64 .x20 = 4#64 := hcsf.2.1.trans h20m
    have hstablef := heapU8GrowStable_trans hstablem
      (heapU8GrowStable_of_calleeSaved hcsf hprocf)
    have hcell : s0.sp - 56#64 = sf.sp + 8#64 := by rw [hspf, hspm]; bv_arith
    apply MultiPlacedLib.sepWP_of_other_block (j := 45) (by decide) hclf
    have ht := nestedOuter_grow_return_preserved s0 sf vec oldData data 0 4
      hpcf hrunf hspaf h19f h20f hstablef
    have ht' : SepWP _ _ _ _
        (sepPost (fun sg => ProofLib.NonSyscallPreserved sf sg ∧
          sg.sp = sf.sp + 64#64 ∧ CalleeSavedPreserved s0 sg ∧
          sg.readReg64 .lr = s0.readReg64 .lr ∧ MallocngProcPreserved s0 sg)
          ((vec ↦₆₄ 4#64) ∗ ((vec + 8#64) ↦₆₄ data) ∗ memRegion sf.sp 64)) :=
      SepWP.mono ht (fun _ _ _ _ hp => ⟨⟨hp.1, hp.2.1⟩, hp.2.2⟩)
    refine SepWP.mono (SepWP.weaken_pre ?_ (SepWP.frame_sepPost ht'
      (F := memRegion (sm.sp - 48#64) 48 ∗
        (J.Block γ data 96 ∗ memRegion data 96) ∗
        MallocngPostEnv J γ
          (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl)))
          tp brkStart (mallocngAllocBudget true 96 b) ivs sm sf ∗
        stackFrameAt (sm.sp - 48#64) mallocngStackBytes))) ?_ (by wp_close_oom_default)
    · apply Entails.trans (sepConj_mono_left hQ)
      rw [hcell, hspf, hspm]
      sep_entail
    · intro sg Pg hpcg hrung hg
      rcases hg with ⟨⟨hvmt, hspg, hcsg, hlrg, hprocg⟩, hQg⟩
      have htail : MallocngProcPreserved sf sg := by
        have hfproc : MallocngProcPreserved s0 sf := by
          rcases hstablef with ⟨_, _, _, _, _, _, _, _, _, hp⟩
          exact hp
        unfold MallocngProcPreserved at *
        simp_all
      refine ⟨?_, hcsg, hlrg, hprocg, data, hne, halign, hwrap, ?_, ?_⟩
      · rw [hspg, hspf, hspm]
        bv_arith
      · exact heapVecU8_callAccounting_prefix hprocm hvm.2.1
          (heapVecU8_callAccounting_resume haccount htail hvmt.2.1)
      · have he := heapVecU8_postEnv_resume J γ
          (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl)))
          tp brkStart (mallocngAllocBudget true 96 b) ivs sm sf sg
          htail hvmt.2.2.1 hvmt.2.1
        rw [heapVecU8_postEnv_prefix J γ _ tp brkStart
          (mallocngAllocBudget true 96 b) ivs s0 sm sg hvm.2.1] at he
        have he' := sepConj_mono_right
          (P := (vec ↦₆₄ 4#64) ∗ ((vec + 8#64) ↦₆₄ data) ∗ memRegion sf.sp 64)
          (sepConj_mono_right (P := memRegion (sm.sp - 48#64) 48)
            (sepConj_mono_right (P := J.Block γ data 96 ∗ memRegion data 96)
              (sepConj_mono_left
                (Q := stackFrameAt (sm.sp - 48#64) mallocngStackBytes) he)))
        apply Entails.trans hQg
        apply Entails.trans he'
        rw [hframe, hspf, hspm]
        sep_entail

/-- Whole nonempty growth, with the old initialized block consumed once and
its exact retained prefix returned after both frames have been restored. -/
theorem nestedOuter_grow_realloc_resources [RlpTierCHeapPlaced] {J : MallocngIface}
    (hAlloc : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl → AllocatorContract J (tierCAllocatorPlacement mpl)) (γ : GhostName)
    (s0 : State) (vec oldData tp brkStart : BitVec 64) (capacity : Nat)
    (oldBs : List (BitVec 8)) (b : MallocngBudget) (ivs : List (BitVec 64 × Nat))
    (hpos : 0 < capacity) (hcap : capacity < 2^57)
    (hreq : 24 * max (2 * capacity) 4 ≤ MallocngMaxAllocSize)
    (hpc : s0.pc = nestedPl45.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx0 : s0.readReg64 .x0 = vec)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem) :
    let A := mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
    let newCapacity := max (2 * capacity) 4
    let kept := oldBs.take (24 * newCapacity)
    SepWP (nestedPC45.rebase nestedPl45.base (fun _ => none)) (s0.readReg64 .lr) s0
      ((vec ↦₆₄ BitVec.ofNat 64 capacity) ∗ ((vec + 8#64) ↦₆₄ oldData) ∗
        memRegion (s0.sp - 64#64) 64 ∗ memRegion (s0.sp - 112#64) 48 ∗
        ⌜(MallocngInitBlock J γ).pureWf oldData (24 * capacity, oldBs)⌝ ∗
        (MallocngInitBlock J γ).interp oldData (24 * capacity, oldBs) ∗
        MallocngEnv J γ A tp brkStart b ivs s0 ∗
        stackFrameAt (s0.sp - 112#64) mallocngStackBytes)
      (fun sf Q =>
        sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧
        sf.readReg64 .lr = s0.readReg64 .lr ∧ MallocngProcPreserved s0 sf ∧
        ∃ data : BitVec 64, data ≠ 0#64 ∧ 16 ∣ data.toNat ∧
          data.toNat + 24 * newCapacity < 2^64 ∧ kept.length ≤ 24 * newCapacity ∧
          MallocngCallAccounting 16
            (MallocngStepBound (24 * newCapacity + MaxAlignedAllocAlign) b.peakCount) s0 sf ∧
          (Q ⊢
            (vec ↦₆₄ BitVec.ofNat 64 newCapacity) ∗ ((vec + 8#64) ↦₆₄ data) ∗
            memRegion (s0.sp - 64#64) 64 ∗ memRegion (s0.sp - 112#64) 48 ∗
            (MallocngInitBlock J γ).interp data (24 * newCapacity, kept) ∗
            MallocngPostEnv J γ A tp brkStart
              (mallocngReallocBudget true (some (24 * capacity, oldBs)) (24 * newCapacity) b) ivs s0 sf ∗
            stackFrameAt (s0.sp - 112#64) mallocngStackBytes))
      (fun sf => ⌜TierCAllocatorResourceOom J γ tp brkStart b ivs
        (some (oldData, 24 * capacity, oldBs))
        (24 * newCapacity + MaxAlignedAllocAlign) s0 sf⌝) := by
  dsimp only
  apply MultiPlacedLib.seq_codeLoaded (mid := nestedPl46.base) hcl
  have hp := nestedOuter_grow_enter_preserved s0 vec oldData capacity (by omega) hpc hrun hsp hx0
  have hp' : SepWP _ _ _ _
      (sepPost (fun sm => Steps (nestedPC45.rebase nestedPl45.base (fun _ => none)) s0 sm ∧
        ProofLib.NonSyscallPreserved s0 sm ∧
        sm.sp = s0.sp - 64#64 ∧ sm.readReg64 .fp = s0.sp - 32#64 ∧
        sm.readReg64 .lr = nestedPl45.base + 60#64 ∧ sm.readReg64 .x0 = s0.sp - 56#64 ∧
        sm.readReg64 .x1 = BitVec.ofNat 64 capacity ∧ sm.readReg64 .x2 = oldData ∧
        sm.readReg64 .x3 = BitVec.ofNat 64 (max (2 * capacity) 4) ∧
        sm.readReg64 .x4 = 8#64 ∧ sm.readReg64 .x5 = 24#64 ∧
        sm.readReg64 .x19 = vec ∧ sm.readReg64 .x20 = BitVec.ofNat 64 (max (2 * capacity) 4) ∧
        heapU8GrowStable s0 sm)
        ((vec ↦₆₄ BitVec.ofNat 64 capacity) ∗ ((vec + 8#64) ↦₆₄ oldData) ∗
          memRegion (s0.sp - 64#64) 32 ∗ heapU8GrowSaved (s0.sp - 64#64) s0))
      (fun sf => ⌜TierCAllocatorResourceOom J γ tp brkStart b ivs
        (some (oldData, 24 * capacity, oldBs))
        (24 * max (2 * capacity) 4 + MaxAlignedAllocAlign) s0 sf⌝) :=
    SepWP.mono (heapVecU8_with_steps hp)
      (fun _ _ _ _ hp => ⟨⟨hp.1, hp.2.1, hp.2.2.1⟩, hp.2.2.2⟩)
  refine SepWP.bind_sepPost hp'
    (F := memRegion (s0.sp - 112#64) 48 ∗
      ⌜(MallocngInitBlock J γ).pureWf oldData (24 * capacity, oldBs)⌝ ∗
      (MallocngInitBlock J γ).interp oldData (24 * capacity, oldBs) ∗
      MallocngEnv J γ (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl)))
        tp brkStart b ivs s0 ∗ stackFrameAt (s0.sp - 112#64) mallocngStackBytes)
    (by dsimp only [MallocngInitBlock]; sep_entail) ?_
  intro sm hpcm hrunm hm
  rcases hm with ⟨hsteps, hvm, hspm, hfpm, hlrm, h0m, h1m, h2m, h3m, h4m, h5m, h19m, h20m, hstablem⟩
  apply SepWP.done hpcm hrunm
  intro hclm
  have hprocm : MallocngProcPreserved s0 sm := by
    rcases hstablem with ⟨_, _, _, _, _, _, _, _, _, hp⟩
    exact hp
  have hspal : sm.spAligned = true := by
    unfold State.spAligned at *
    rw [hspm]
    bv_bits
  have hframe : sm.sp - 48#64 = s0.sp - 112#64 := by rw [hspm]; bv_arith
  have hsplit : memRegion (s0.sp - 64#64) 32 =
      memRegion (s0.sp - 64#64) 8 ∗ memRegion (s0.sp - 56#64) 24 := by
    rw [show (32 : Nat) = 8 + 24 by decide,
      memRegion_split (s0.sp - 64#64) 8 24 (by decide)]
    congr 2
    bv_arith
  apply MultiPlacedLib.sepWP_of_other_block (j := 46) (by decide) hclm
  apply MultiPlacedLib.seq_codeLoaded (mid := nestedPl45.base + 60#64) hclm
  have hf := nestedOuter_finish_realloc_resources hAlloc γ sm (s0.sp - 56#64) oldData tp brkStart
    capacity (max (2 * capacity) 4) oldBs b ivs hpos (by omega) (by omega) (by omega) hreq
    hpcm hrunm hspal h0m h1m h2m h3m h4m h5m hclm
  rw [hlrm] at hf
  refine SepWP.weaken_pre ?_ (heapVecU8_seq_frame
    (F := (vec ↦₆₄ BitVec.ofNat 64 capacity) ∗ ((vec + 8#64) ↦₆₄ oldData) ∗
      memRegion (s0.sp - 64#64) 8 ∗ heapU8GrowSaved (s0.sp - 64#64) s0)
    (SepWP.mono hf (fun _ _ _ _ hp => hp) ?_) ?_)
  · rw [hsplit, hframe, ← heapVecU8_env_prefix J γ _ tp brkStart b ivs s0 sm
      hprocm hvm.2.2.1]
    dsimp only [MallocngInitBlock]
    sep_entail
  · intro sf Q hs ho
    simp only [satisfies_pure_sepConj] at ho ⊢
    exact ⟨tierCAllocatorResourceOom_prefix
      (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _)
      rfl hsteps ho.1, ho.2⟩
  · intro sf Q hpcf hrunf hf
    rcases hf with ⟨hspf, hcsf, hlrf, hprocf, data,
      hne, halign, hwrap, hkept, haccount, hQ⟩
    apply SepWP.done hpcf hrunf
    intro hclf
    have hspaf : sf.spAligned = true := by simpa only [State.spAligned, hspf] using hspal
    have h19f : sf.readReg64 .x19 = vec := hcsf.1.trans h19m
    have h20f : sf.readReg64 .x20 = BitVec.ofNat 64 (max (2 * capacity) 4) :=
      hcsf.2.1.trans h20m
    have hstablef := heapU8GrowStable_trans hstablem
      (heapU8GrowStable_of_calleeSaved hcsf hprocf)
    have hcell : s0.sp - 56#64 = sf.sp + 8#64 := by rw [hspf, hspm]; bv_arith
    apply MultiPlacedLib.sepWP_of_other_block (j := 45) (by decide) hclf
    have ht := nestedOuter_grow_return_preserved s0 sf vec oldData data capacity
      (max (2 * capacity) 4) hpcf hrunf hspaf h19f h20f hstablef
    have ht' : SepWP _ _ _ _
        (sepPost (fun sg => ProofLib.NonSyscallPreserved sf sg ∧
          sg.sp = sf.sp + 64#64 ∧ CalleeSavedPreserved s0 sg ∧
          sg.readReg64 .lr = s0.readReg64 .lr ∧ MallocngProcPreserved s0 sg)
          ((vec ↦₆₄ BitVec.ofNat 64 (max (2 * capacity) 4)) ∗
            ((vec + 8#64) ↦₆₄ data) ∗ memRegion sf.sp 64)) :=
      SepWP.mono ht (fun _ _ _ _ hp => ⟨⟨hp.1, hp.2.1⟩, hp.2.2⟩)
    refine SepWP.mono (SepWP.weaken_pre ?_ (SepWP.frame_sepPost ht'
      (F := memRegion (sm.sp - 48#64) 48 ∗
        (MallocngInitBlock J γ).interp data
          (24 * max (2 * capacity) 4, oldBs.take (24 * max (2 * capacity) 4)) ∗
        MallocngPostEnv J γ
          (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl)))
          tp brkStart (mallocngReallocBudget true (some (24 * capacity, oldBs))
            (24 * max (2 * capacity) 4) b) ivs sm sf ∗
        stackFrameAt (sm.sp - 48#64) mallocngStackBytes))) ?_ (by wp_close_oom_default)
    · apply Entails.trans (sepConj_mono_left hQ)
      rw [hcell, hspf, hspm]
      dsimp only [MallocngInitBlock]
      sep_entail
    · intro sg Pg hpcg hrung hg
      rcases hg with ⟨⟨hvmt, hspg, hcsg, hlrg, hprocg⟩, hQg⟩
      have htail : MallocngProcPreserved sf sg := by
        have hfproc : MallocngProcPreserved s0 sf := by
          rcases hstablef with ⟨_, _, _, _, _, _, _, _, _, hp⟩
          exact hp
        unfold MallocngProcPreserved at *
        simp_all
      refine ⟨?_, hcsg, hlrg, hprocg, data, hne, halign, hwrap, hkept, ?_, ?_⟩
      · rw [hspg, hspf, hspm]
        bv_arith
      · exact heapVecU8_callAccounting_prefix hprocm hvm.2.1
          (heapVecU8_callAccounting_resume haccount htail hvmt.2.1)
      · have he := heapVecU8_postEnv_resume J γ
          (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl)))
          tp brkStart (mallocngReallocBudget true (some (24 * capacity, oldBs))
            (24 * max (2 * capacity) 4) b) ivs sm sf sg htail hvmt.2.2.1 hvmt.2.1
        rw [heapVecU8_postEnv_prefix J γ _ tp brkStart
          (mallocngReallocBudget true (some (24 * capacity, oldBs)) (24 * max (2 * capacity) 4) b)
          ivs s0 sm sg hvm.2.1] at he
        have he' := sepConj_mono_right
          (P := (vec ↦₆₄ BitVec.ofNat 64 (max (2 * capacity) 4)) ∗
            ((vec + 8#64) ↦₆₄ data) ∗ memRegion sf.sp 64)
          (sepConj_mono_right (P := memRegion (sm.sp - 48#64) 48)
            (sepConj_mono_right (P := (MallocngInitBlock J γ).interp data
              (24 * max (2 * capacity) 4, oldBs.take (24 * max (2 * capacity) 4)))
              (sepConj_mono_left
                (Q := stackFrameAt (sm.sp - 48#64) mallocngStackBytes) he)))
        apply Entails.trans hQg
        apply Entails.trans he'
        rw [hframe, hspf, hspm]
        dsimp only [MallocngInitBlock]
        sep_entail

/-- Existing internal outcome follows by forgetting the current entry resources. -/
theorem nestedOuter_grow_malloc [RlpTierCHeapPlaced] {J : MallocngIface}
    (hAlloc : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl → AllocatorContract J (tierCAllocatorPlacement mpl)) (γ : GhostName)
    (s0 : State) (vec oldData tp brkStart : BitVec 64)
    (b : MallocngBudget) (ivs : List (BitVec 64 × Nat))
    (hpc : s0.pc = nestedPl45.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx0 : s0.readReg64 .x0 = vec)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem) :
    let A := mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
    SepWP (nestedPC45.rebase nestedPl45.base (fun _ => none)) (s0.readReg64 .lr) s0
      ((vec ↦₆₄ 0#64) ∗ ((vec + 8#64) ↦₆₄ oldData) ∗
        memRegion (s0.sp - 64#64) 64 ∗ memRegion (s0.sp - 112#64) 48 ∗
        MallocngEnv J γ A tp brkStart b ivs s0 ∗
        stackFrameAt (s0.sp - 112#64) mallocngStackBytes)
      (fun sf Q =>
        sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧
        sf.readReg64 .lr = s0.readReg64 .lr ∧ MallocngProcPreserved s0 sf ∧
        ∃ data : BitVec 64, data ≠ 0#64 ∧ 16 ∣ data.toNat ∧ data.toNat + 96 < 2^64 ∧
          MallocngCallAccounting 16 (MallocngStepBound 96 b.peakCount) s0 sf ∧
          (Q ⊢
            (vec ↦₆₄ 4#64) ∗ ((vec + 8#64) ↦₆₄ data) ∗
            memRegion (s0.sp - 64#64) 64 ∗ memRegion (s0.sp - 112#64) 48 ∗
            (J.Block γ data 96 ∗ memRegion data 96) ∗
            MallocngPostEnv J γ A tp brkStart (mallocngAllocBudget true 96 b) ivs s0 sf ∗
            stackFrameAt (s0.sp - 112#64) mallocngStackBytes))
      (fun sf => ⌜NestedOuterGrowthOom 96 b.peakCount s0 sf⌝) := by
  dsimp only
  refine SepWP.mono (nestedOuter_grow_malloc_resources hAlloc γ s0 vec oldData tp brkStart b ivs hpc hrun hsp hx0 hcl)
    (fun _ _ _ _ hp => hp) ?_
  intro sf R hs hm
  simp only [satisfies_pure_sepConj] at hm ⊢
  exact ⟨tierCAllocatorResourceOom_growth hm.1, hm.2⟩

/-- Existing internal outcome follows by forgetting the current entry resources. -/
theorem nestedOuter_grow_realloc [RlpTierCHeapPlaced] {J : MallocngIface}
    (hAlloc : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl → AllocatorContract J (tierCAllocatorPlacement mpl)) (γ : GhostName)
    (s0 : State) (vec oldData tp brkStart : BitVec 64) (capacity : Nat)
    (oldBs : List (BitVec 8)) (b : MallocngBudget) (ivs : List (BitVec 64 × Nat))
    (hpos : 0 < capacity) (hcap : capacity < 2^57)
    (hreq : 24 * max (2 * capacity) 4 ≤ MallocngMaxAllocSize)
    (hpc : s0.pc = nestedPl45.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx0 : s0.readReg64 .x0 = vec)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem) :
    let A := mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
    let newCapacity := max (2 * capacity) 4
    let kept := oldBs.take (24 * newCapacity)
    SepWP (nestedPC45.rebase nestedPl45.base (fun _ => none)) (s0.readReg64 .lr) s0
      ((vec ↦₆₄ BitVec.ofNat 64 capacity) ∗ ((vec + 8#64) ↦₆₄ oldData) ∗
        memRegion (s0.sp - 64#64) 64 ∗ memRegion (s0.sp - 112#64) 48 ∗
        ⌜(MallocngInitBlock J γ).pureWf oldData (24 * capacity, oldBs)⌝ ∗
        (MallocngInitBlock J γ).interp oldData (24 * capacity, oldBs) ∗
        MallocngEnv J γ A tp brkStart b ivs s0 ∗
        stackFrameAt (s0.sp - 112#64) mallocngStackBytes)
      (fun sf Q =>
        sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧
        sf.readReg64 .lr = s0.readReg64 .lr ∧ MallocngProcPreserved s0 sf ∧
        ∃ data : BitVec 64, data ≠ 0#64 ∧ 16 ∣ data.toNat ∧
          data.toNat + 24 * newCapacity < 2^64 ∧ kept.length ≤ 24 * newCapacity ∧
          MallocngCallAccounting 16
            (MallocngStepBound (24 * newCapacity + MaxAlignedAllocAlign) b.peakCount) s0 sf ∧
          (Q ⊢
            (vec ↦₆₄ BitVec.ofNat 64 newCapacity) ∗ ((vec + 8#64) ↦₆₄ data) ∗
            memRegion (s0.sp - 64#64) 64 ∗ memRegion (s0.sp - 112#64) 48 ∗
            (MallocngInitBlock J γ).interp data (24 * newCapacity, kept) ∗
            MallocngPostEnv J γ A tp brkStart
              (mallocngReallocBudget true (some (24 * capacity, oldBs)) (24 * newCapacity) b) ivs s0 sf ∗
            stackFrameAt (s0.sp - 112#64) mallocngStackBytes))
      (fun sf => ⌜NestedOuterGrowthOom
        (24 * newCapacity + MaxAlignedAllocAlign) b.peakCount s0 sf⌝) := by
  dsimp only
  refine SepWP.mono (nestedOuter_grow_realloc_resources hAlloc γ s0 vec oldData tp brkStart capacity oldBs b ivs hpos hcap hreq hpc hrun hsp hx0 hcl)
    (fun _ _ _ _ hp => hp) ?_
  intro sf R hs hm
  simp only [satisfies_pure_sepConj] at hm ⊢
  exact ⟨tierCAllocatorResourceOom_growth hm.1, hm.2⟩

end CaseStudies.AlloyRlp.Proofs
