module

public import CaseStudies.AlloyRlp.Proofs.HeapVecU64PendingPush

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Loop state needed after either a growing or non-growing item. The
current item and vector data registers are accounted for separately. -/
def heapU64LoopStable (s0 sf : State) : Prop :=
  sf.sp = s0.sp ∧ sf.readReg64 .x19 = s0.readReg64 .x19 ∧
    sf.readReg64 .x20 = s0.readReg64 .x20 ∧ sf.readReg64 .x21 = s0.readReg64 .x21 ∧
    sf.readReg64 .x23 = s0.readReg64 .x23 ∧
    sf.readReg64 .x26 = s0.readReg64 .x26 ∧ sf.readReg64 .x27 = s0.readReg64 .x27 ∧
    sf.readReg64 .x28 = s0.readReg64 .x28 ∧ sf.readReg64 .fp = s0.readReg64 .fp ∧
    calleeSavedVRegs sf = calleeSavedVRegs s0 ∧ MallocngProcPreserved s0 sf

theorem heapU64LoopStable_trans {s0 sm sf : State}
    (hm : heapU64LoopStable s0 sm) (hf : heapU64LoopStable sm sf) :
    heapU64LoopStable s0 sf := by
  unfold heapU64LoopStable MallocngProcPreserved at *
  simp_all

theorem heapU64LoopStable_of_item {s0 sf : State} (h : heapU64ItemStable s0 sf) :
    heapU64LoopStable s0 sf := by
  unfold heapU64LoopStable heapU64ItemStable MallocngProcPreserved at *
  simp_all

theorem heapU64LoopStable_after_push {s0 sm sf : State} {data : BitVec 64}
    (hsp : sm.sp = s0.sp) (hcs : CalleeSavedPreserved s0 sm)
    (hp : MallocngProcPreserved s0 sm)
    (h : heapU64ItemStable ((sm.writeReg64 .x24 data).writeReg64 .x1
      (sm.readReg64 .x23)) sf) :
    sf.readReg64 .x1 = s0.readReg64 .x23 ∧ sf.readReg64 .x24 = data ∧
      heapU64LoopStable s0 sf := by
  unfold heapU64LoopStable heapU64ItemStable CalleeSavedPreserved MallocngProcPreserved at *
  simp_all

/-- Actual malloc, both growth-frame returns, pending u64 store and loop
branch, with exact initialized bytes, budget, ownership and terminal OOM. -/
theorem heapVecU64_growCall_malloc_push [RlpHeapPlaced] {J : MallocngIface}
    (hAlloc : AllocatorContract J heapMpl) (γ : GhostName)
    (s0 : State) (value cursor oldData p tp brkStart : BitVec 64)
    (remaining : Nat)
    (rest : List UInt8) (b : MallocngBudget) (ivs : List (BitVec 64 × Nat))
    (hb : remaining < 2^64)
    (hpc : s0.pc = heapPl11.base + 656#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hx22 : s0.readReg64 .x22 = BitVec.ofNat 64 0)
    (hx25 : s0.readReg64 .x25 = value)
    (hcl : alloyRlpHeapMultiLib.CodeLoaded heapMpl s0.mem) :
    let A := mallocngAddrsOfPlacement (heapAllocatorSparsePlacement heapMpl)
    SepWP (heapPC11.rebase heapPl11.base (fun _ => none))
      (heapPl11.base + (if remaining = 0 then 692#64 else 420#64)) s0
      (heapU64LoopLocals s0.sp cursor oldData 0 0 remaining ∗
        inputBytes p rest ∗
        memRegion (s0.sp - 64#64) 64 ∗ memRegion (s0.sp - 112#64) 48 ∗
        MallocngEnv J γ A tp brkStart b ivs s0 ∗
        stackFrameAt (s0.sp - 112#64) mallocngStackBytes)
      (fun sf Q =>
        sf.readReg64 .x8 = BitVec.ofNat 64 remaining ∧
        sf.readReg64 .x22 = BitVec.ofNat 64 (0 + 1) ∧
        sf.readReg64 .x1 = s0.readReg64 .x23 ∧ heapU64LoopStable s0 sf ∧
        ∃ data : BitVec 64, sf.readReg64 .x24 = data ∧ data ≠ 0#64 ∧
          16 ∣ data.toNat ∧ data.toNat + 32 < 2^64 ∧
          MallocngCallAccounting 16 (MallocngStepBound 32 b.peakCount) s0 sf ∧
          (Q ⊢ heapU64LoopLocals s0.sp cursor data 4 (0 + 1) remaining ∗
            inputBytes p rest ∗
            memRegion (s0.sp - 64#64) 64 ∗ memRegion (s0.sp - 112#64) 48 ∗
            (MallocngInitBlock J γ).interp data (32, unpack64 value) ∗
            MallocngPostEnv J γ A tp brkStart (mallocngAllocBudget true 32 b) ivs s0 sf ∗
            stackFrameAt (s0.sp - 112#64) mallocngStackBytes))
      (fun sf => ⌜HeapU8GrowthOom heapMpl J γ tp brkStart 32 b ivs s0 sf⌝) := by
  dsimp only
  apply MultiPlacedLib.seq_codeLoaded (mid := heapPl11.base + 664#64) hcl
  have hg := heapVecU64_growCall_malloc hAlloc γ s0 cursor oldData p tp brkStart
    0 remaining rest b ivs hpc hrun hsp hcl
  refine SepWP.weaken_pre (by rw [sepConj_emp]; exact Entails.refl _)
    (heapVecU8_seq_frame (F := emp) hg ?_)
  intro sm Q hpcm hrunm hm
  rcases hm with ⟨hspm, hcsm, hlrm, hprocm, data, hne, halign, hwrap, haccount, hQ⟩
  apply SepWP.done hpcm hrunm
  intro hclm
  have hspal : sm.spAligned = true := by simpa only [State.spAligned, hspm] using hsp
  have h22m : sm.readReg64 .x22 = BitVec.ofNat 64 0 := hcsm.2.2.2.1.trans hx22
  have h25m : sm.readReg64 .x25 = value := hcsm.2.2.2.2.2.2.1.trans hx25
  have hpush := heapVecU64_pending_push J γ
    (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement heapMpl)) s0 sm value cursor
    data tp brkStart 4 0 remaining [] (mallocngAllocBudget true 32 b) ivs
    (by simp) (by decide) (by decide) hb hpcm hrunm hspal h22m h25m
  refine SepWP.weaken_pre ?_ (heapVecU8_seq_frame
    (F := inputBytes p rest ∗
      memRegion (s0.sp - 64#64) 64 ∗ memRegion (s0.sp - 112#64) 48 ∗
      stackFrameAt (s0.sp - 112#64) mallocngStackBytes)
    (SepWP.mono hpush (fun _ _ _ _ h => h)) ?_)
  · apply Entails.trans (sepConj_mono_left hQ)
    rw [hspm]
    dsimp only [MallocngInitBlock, inputBytes]
    simp only [List.length_nil, pointsToBytes_nil, emp_sepConj, BitVec.add_zero, Nat.sub_zero]
    sep_entail
  · intro sf R hpcf hrunf hf
    apply SepWP.done hpcf hrunf
    rcases hf with ⟨h8f, h22f, hstablef, hvm, hR⟩
    have hregs := heapU64LoopStable_after_push hspm hcsm hprocm hstablef
    have htail : MallocngProcPreserved sm sf := by
      rcases hstablef with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hp⟩
      simpa [MallocngProcPreserved] using hp
    refine ⟨h8f, by simpa using h22f, hregs.1, hregs.2.2, data, hregs.2.1,
      hne, halign, hwrap, heapVecU8_callAccounting_resume haccount htail hvm.2.1, ?_⟩
    apply Entails.trans (sepConj_mono_left hR)
    simp only [hspm, List.nil_append]
    sep_entail

/-- Actual realloc, both growth-frame returns, pending u64 store and loop
branch, with exact initialized bytes, budget, ownership and terminal OOM. -/
theorem heapVecU64_growCall_realloc_push [RlpHeapPlaced] {J : MallocngIface}
    (hAlloc : AllocatorContract J heapMpl) (γ : GhostName)
    (s0 : State) (value cursor oldData p tp brkStart : BitVec 64)
    (capacity remaining : Nat) (oldBs : List (BitVec 8))
    (rest : List UInt8) (b : MallocngBudget) (ivs : List (BitVec 64 × Nat))
    (hpos : 0 < capacity) (hcap : capacity < 2^62)
    (hreq : 8 * max (2 * capacity) 4 ≤ MallocngMaxAllocSize)
    (hlen : oldBs.length = 8 * capacity)
    (hb : remaining < 2^64)
    (hpc : s0.pc = heapPl11.base + 656#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hx22 : s0.readReg64 .x22 = BitVec.ofNat 64 capacity)
    (hx25 : s0.readReg64 .x25 = value)
    (hcl : alloyRlpHeapMultiLib.CodeLoaded heapMpl s0.mem) :
    let A := mallocngAddrsOfPlacement (heapAllocatorSparsePlacement heapMpl)
    SepWP (heapPC11.rebase heapPl11.base (fun _ => none))
      (heapPl11.base + (if remaining = 0 then 692#64 else 420#64)) s0
      (heapU64LoopLocals s0.sp cursor oldData capacity capacity remaining ∗
        inputBytes p rest ∗
        memRegion (s0.sp - 64#64) 64 ∗ memRegion (s0.sp - 112#64) 48 ∗
        ⌜(MallocngInitBlock J γ).pureWf oldData (8 * capacity, oldBs)⌝ ∗
        (MallocngInitBlock J γ).interp oldData (8 * capacity, oldBs) ∗
        MallocngEnv J γ A tp brkStart b ivs s0 ∗
        stackFrameAt (s0.sp - 112#64) mallocngStackBytes)
      (fun sf Q =>
        sf.readReg64 .x8 = BitVec.ofNat 64 remaining ∧
        sf.readReg64 .x22 = BitVec.ofNat 64 (capacity + 1) ∧
        sf.readReg64 .x1 = s0.readReg64 .x23 ∧ heapU64LoopStable s0 sf ∧
        ∃ data : BitVec 64, sf.readReg64 .x24 = data ∧ data ≠ 0#64 ∧
          16 ∣ data.toNat ∧ data.toNat + (8 * max (2 * capacity) 4) < 2^64 ∧
          MallocngCallAccounting 16 (MallocngStepBound (8 * max (2 * capacity) 4 + MaxAlignedAllocAlign) b.peakCount) s0 sf ∧
          (Q ⊢ heapU64LoopLocals s0.sp cursor data (max (2 * capacity) 4) (capacity + 1) remaining ∗
            inputBytes p rest ∗
            memRegion (s0.sp - 64#64) 64 ∗ memRegion (s0.sp - 112#64) 48 ∗
            (MallocngInitBlock J γ).interp data ((8 * max (2 * capacity) 4), oldBs ++ unpack64 value) ∗
            MallocngPostEnv J γ A tp brkStart (mallocngReallocBudget true (some (8 * capacity, oldBs)) (8 * max (2 * capacity) 4) b) ivs s0 sf ∗
            stackFrameAt (s0.sp - 112#64) mallocngStackBytes))
      (fun sf => ⌜HeapU8GrowthOom heapMpl J γ tp brkStart (8 * max (2 * capacity) 4 + MaxAlignedAllocAlign) b ivs s0 sf⌝) := by
  dsimp only
  apply MultiPlacedLib.seq_codeLoaded (mid := heapPl11.base + 664#64) hcl
  have hnew : 8 * max (2 * capacity) 4 < 2^64 := by
    unfold MallocngMaxAllocSize at hreq; omega
  have hroom : capacity < max (2 * capacity) 4 := by omega
  have htake : oldBs.take (8 * max (2 * capacity) 4) = oldBs :=
    List.take_of_length_le (by omega)
  have hg := heapVecU64_growCall_realloc hAlloc γ s0 cursor oldData p tp brkStart
    capacity capacity remaining oldBs rest b ivs hpos hcap hreq hpc hrun hsp hcl
  dsimp only at hg
  rw [htake] at hg
  refine SepWP.weaken_pre (by rw [sepConj_emp]; exact Entails.refl _)
    (heapVecU8_seq_frame (F := emp) hg ?_)
  intro sm Q hpcm hrunm hm
  rcases hm with ⟨hspm, hcsm, hlrm, hprocm, data, hne, halign, hwrap, hkept, haccount, hQ⟩
  apply SepWP.done hpcm hrunm
  intro hclm
  have hspal : sm.spAligned = true := by simpa only [State.spAligned, hspm] using hsp
  have h22m : sm.readReg64 .x22 = BitVec.ofNat 64 capacity := hcsm.2.2.2.1.trans hx22
  have h25m : sm.readReg64 .x25 = value := hcsm.2.2.2.2.2.2.1.trans hx25
  have hpush := heapVecU64_pending_push J γ
    (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement heapMpl)) s0 sm value cursor
    data tp brkStart (max (2 * capacity) 4) capacity remaining oldBs (mallocngReallocBudget true (some (8 * capacity, oldBs)) (8 * max (2 * capacity) 4) b) ivs
    hlen hroom hnew hb hpcm hrunm hspal h22m h25m
  refine SepWP.weaken_pre ?_ (heapVecU8_seq_frame
    (F := inputBytes p rest ∗
      memRegion (s0.sp - 64#64) 64 ∗ memRegion (s0.sp - 112#64) 48 ∗
      stackFrameAt (s0.sp - 112#64) mallocngStackBytes)
    (SepWP.mono hpush (fun _ _ _ _ h => h)) ?_)
  · apply Entails.trans (sepConj_mono_left hQ)
    rw [hspm]
    dsimp only [MallocngInitBlock, inputBytes]
    
    sep_entail
  · intro sf R hpcf hrunf hf
    apply SepWP.done hpcf hrunf
    rcases hf with ⟨h8f, h22f, hstablef, hvm, hR⟩
    have hregs := heapU64LoopStable_after_push hspm hcsm hprocm hstablef
    have htail : MallocngProcPreserved sm sf := by
      rcases hstablef with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hp⟩
      simpa [MallocngProcPreserved] using hp
    refine ⟨h8f, h22f, hregs.1, hregs.2.2, data, hregs.2.1,
      hne, halign, hwrap, heapVecU8_callAccounting_resume haccount htail hvm.2.1, ?_⟩
    apply Entails.trans (sepConj_mono_left hR)
    simp only [hspm, List.nil_append]
    sep_entail

end CaseStudies.AlloyRlp.Proofs
