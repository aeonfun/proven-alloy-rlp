module

public import CaseStudies.AlloyRlp.Proofs.HeapVecU8PendingPush

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj Arm64.CType ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- First actual allocation followed by the pending item store and next loop
branch. Every initialized/spare byte, the original input, both growth frames
and the allocator stack return with the exact budget and OOM predicate. -/
theorem heapVecU8_growCall_malloc_push [RlpHeapPlaced] {J : MallocngIface}
    (hAlloc : AllocatorContract J heapMpl) (γ : GhostName)
    (s0 : State) (value : UInt8) (cursor oldData p tp brkStart : BitVec 64)
    (remaining : Nat) (rest : List UInt8) (b : MallocngBudget)
    (ivs : List (BitVec 64 × Nat)) (hb : remaining < 2^64)
    (hpc : s0.pc = heapPl12.base + 340#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hx21 : s0.readReg64 .x21 = 0#64)
    (hx24 : s0.readReg64 .x24 = BitVec.ofNat 64 value.toNat)
    (hcl : alloyRlpHeapMultiLib.CodeLoaded heapMpl s0.mem) :
    let A := mallocngAddrsOfPlacement (heapAllocatorSparsePlacement heapMpl)
    SepWP (heapPC12.rebase heapPl12.base (fun _ => none))
      (heapPl12.base + (if remaining = 0 then 576#64 else 380#64)) s0
      (heapU8LoopLocals s0.sp cursor oldData 0 0 remaining ∗
        pointsToBytesRO p (rest.map UInt8.toBitVec) ∗
        memRegion (s0.sp - 64#64) 64 ∗ memRegion (s0.sp - 96#64) 32 ∗
        MallocngEnv J γ A tp brkStart b ivs s0 ∗
        stackFrameAt (s0.sp - 96#64) mallocngStackBytes)
      (fun sf Q =>
        sf.readReg64 .x8 = BitVec.ofNat 64 remaining ∧ sf.readReg64 .x21 = 1#64 ∧
        sf.readReg64 .x19 = s0.readReg64 .x19 ∧
        sf.readReg64 .x23 = s0.readReg64 .x23 ∧ sf.readReg64 .fp = s0.readReg64 .fp ∧
        heapU8CleanupStable s0 sf ∧ HeapU8PushRegs s0 sf ∧
        ∃ data : BitVec 64, data ≠ 0#64 ∧ 16 ∣ data.toNat ∧ data.toNat + 8 < 2^64 ∧
          MallocngCallAccounting 16 (MallocngStepBound 8 b.peakCount) s0 sf ∧
          (Q ⊢ heapU8LoopLocals s0.sp cursor data 8 1 remaining ∗
            pointsToBytesRO p (rest.map UInt8.toBitVec) ∗
            memRegion (s0.sp - 64#64) 64 ∗ memRegion (s0.sp - 96#64) 32 ∗
            (MallocngInitBlock J γ).interp data (8, [value.toBitVec]) ∗
            MallocngPostEnv J γ A tp brkStart (mallocngAllocBudget true 8 b) ivs s0 sf ∗
            stackFrameAt (s0.sp - 96#64) mallocngStackBytes))
      (fun sf => ⌜HeapU8GrowthOom heapMpl J γ tp brkStart 8 b ivs s0 sf⌝) := by
  dsimp only
  apply MultiPlacedLib.seq_codeLoaded (mid := heapPl12.base + 348#64) hcl
  have hg := heapVecU8_growCall_malloc hAlloc γ s0 cursor oldData p tp brkStart 0 remaining
    rest b ivs hpc hrun hsp hcl
  refine SepWP.weaken_pre (by rw [sepConj_emp]; exact Entails.refl _)
    (heapVecU8_seq_frame (F := emp) hg ?_)
  intro sm Q hpcm hrunm hm
  rcases hm with ⟨hspm, hcsm, hlrm, hprocm, data, hne, halign, hwrap, haccount, hQ⟩
  apply SepWP.done hpcm hrunm
  intro hclm
  have hspal : sm.spAligned = true := by simpa only [State.spAligned, hspm] using hsp
  have hpush := heapVecU8_pending_push J γ
    (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement heapMpl)) s0 sm value cursor
    data tp brkStart 8 remaining [] (mallocngAllocBudget true 8 b) ivs
    (by decide) (by decide) hb hpcm hrunm hspal
    (by simpa using hcsm.2.2.1.trans hx21) (hcsm.2.2.2.2.2.1.trans hx24)
  refine SepWP.weaken_pre ?_ (heapVecU8_seq_frame
    (F := pointsToBytesRO p (rest.map UInt8.toBitVec) ∗
      memRegion (s0.sp - 64#64) 64 ∗ memRegion (s0.sp - 96#64) 32 ∗
      stackFrameAt (s0.sp - 96#64) mallocngStackBytes)
    (SepWP.mono hpush (fun _ _ _ _ h => h)) ?_)
  · apply Entails.trans (sepConj_mono_left hQ)
    rw [hspm]
    dsimp only [MallocngInitBlock]
    simp only [List.length_nil, pointsToBytes_nil, emp_sepConj,
      BitVec.add_zero, Nat.sub_zero]
    sep_entail
  · intro sf R hpcf hrunf hf
    apply SepWP.done hpcf hrunf
    rcases hf with ⟨h8f, h21f, h19f, h23f, hfpf, hstablef, hvm, hpushregs, hR⟩
    have hstablem : heapU8CleanupStable s0 sm := by
      rcases hcsm with ⟨_, _, _, h22, _, _, h25, h26, h27, h28, _, hvec⟩
      exact ⟨hspm, h22, h25, h26, h27, h28, hvec, hprocm⟩
    have hstable := heapU8CleanupStable_trans hstablem hstablef
    have htail : MallocngProcPreserved sm sf := hstablef.2.2.2.2.2.2.2
    refine ⟨h8f, by simpa using h21f, h19f.trans hcsm.1,
      h23f.trans hcsm.2.2.2.2.1, hfpf.trans hcsm.2.2.2.2.2.2.2.2.2.2.1,
      hstable, heapU8PushRegs_prefix hpushregs hcsm.2.1 hcsm.2.2.2.2.1 hcsm.2.2.2.1,
      data, hne, halign, hwrap,
      heapVecU8_callAccounting_resume haccount htail hvm.2.1, ?_⟩
    apply Entails.trans (sepConj_mono_left hR)
    simp only [hspm, List.length_nil, List.nil_append]
    sep_entail

/-- Every repeated realloc followed by its pending item store and next loop
branch. The full initialized prefix survives geometric growth and the next
byte is written exactly once; spare bytes, budget, scratch and OOM are exact. -/
theorem heapVecU8_growCall_realloc_push [RlpHeapPlaced] {J : MallocngIface}
    (hAlloc : AllocatorContract J heapMpl) (γ : GhostName)
    (s0 : State) (value : UInt8) (cursor oldData p tp brkStart : BitVec 64)
    (capacity remaining : Nat) (oldBs : List (BitVec 8)) (rest : List UInt8) (b : MallocngBudget)
    (ivs : List (BitVec 64 × Nat))
    (hpos : 0 < capacity) (hcap : capacity < 2^62)
    (hreq : max (2 * capacity) 8 ≤ MallocngMaxAllocSize)
    (hlen : oldBs.length = capacity) (hb : remaining < 2^64)
    (hpc : s0.pc = heapPl12.base + 340#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hx21 : s0.readReg64 .x21 = BitVec.ofNat 64 capacity)
    (hx24 : s0.readReg64 .x24 = BitVec.ofNat 64 value.toNat)
    (hcl : alloyRlpHeapMultiLib.CodeLoaded heapMpl s0.mem) :
    let A := mallocngAddrsOfPlacement (heapAllocatorSparsePlacement heapMpl)
    SepWP (heapPC12.rebase heapPl12.base (fun _ => none))
      (heapPl12.base + (if remaining = 0 then 576#64 else 380#64)) s0
      (heapU8LoopLocals s0.sp cursor oldData capacity capacity remaining ∗
        pointsToBytesRO p (rest.map UInt8.toBitVec) ∗
        memRegion (s0.sp - 64#64) 64 ∗ memRegion (s0.sp - 96#64) 32 ∗
        ⌜(MallocngInitBlock J γ).pureWf oldData (capacity, oldBs)⌝ ∗
        (MallocngInitBlock J γ).interp oldData (capacity, oldBs) ∗
        MallocngEnv J γ A tp brkStart b ivs s0 ∗
        stackFrameAt (s0.sp - 96#64) mallocngStackBytes)
      (fun sf Q =>
        sf.readReg64 .x8 = BitVec.ofNat 64 remaining ∧ sf.readReg64 .x21 = BitVec.ofNat 64 (capacity + 1) ∧
        sf.readReg64 .x19 = s0.readReg64 .x19 ∧
        sf.readReg64 .x23 = s0.readReg64 .x23 ∧ sf.readReg64 .fp = s0.readReg64 .fp ∧
        heapU8CleanupStable s0 sf ∧ HeapU8PushRegs s0 sf ∧
        ∃ data : BitVec 64, data ≠ 0#64 ∧ 16 ∣ data.toNat ∧ data.toNat + max (2 * capacity) 8 < 2^64 ∧
          MallocngCallAccounting 16 (MallocngStepBound (max (2 * capacity) 8 + MaxAlignedAllocAlign) b.peakCount) s0 sf ∧
          (Q ⊢ heapU8LoopLocals s0.sp cursor data (max (2 * capacity) 8) (capacity + 1) remaining ∗
            pointsToBytesRO p (rest.map UInt8.toBitVec) ∗
            memRegion (s0.sp - 64#64) 64 ∗ memRegion (s0.sp - 96#64) 32 ∗
            (MallocngInitBlock J γ).interp data (max (2 * capacity) 8, oldBs ++ [value.toBitVec]) ∗
            MallocngPostEnv J γ A tp brkStart (mallocngReallocBudget true (some (capacity, oldBs)) (max (2 * capacity) 8) b) ivs s0 sf ∗
            stackFrameAt (s0.sp - 96#64) mallocngStackBytes))
      (fun sf => ⌜HeapU8GrowthOom heapMpl J γ tp brkStart (max (2 * capacity) 8 + MaxAlignedAllocAlign) b ivs s0 sf⌝) := by
  dsimp only
  apply MultiPlacedLib.seq_codeLoaded (mid := heapPl12.base + 348#64) hcl
  have hnew : max (2 * capacity) 8 < 2^64 := by omega
  have hroom : oldBs.length < max (2 * capacity) 8 := by omega
  have htake : oldBs.take (max (2 * capacity) 8) = oldBs :=
    List.take_of_length_le (by omega)
  have hg := heapVecU8_growCall_realloc hAlloc γ s0 cursor oldData p tp brkStart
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
  have hpush := heapVecU8_pending_push J γ
    (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement heapMpl)) s0 sm value cursor
    data tp brkStart (max (2 * capacity) 8) remaining oldBs (mallocngReallocBudget true (some (capacity, oldBs)) (max (2 * capacity) 8) b) ivs
    hroom hnew hb hpcm hrunm hspal
    (by simpa only [hlen] using hcsm.2.2.1.trans hx21) (hcsm.2.2.2.2.2.1.trans hx24)
  refine SepWP.weaken_pre ?_ (heapVecU8_seq_frame
    (F := pointsToBytesRO p (rest.map UInt8.toBitVec) ∗
      memRegion (s0.sp - 64#64) 64 ∗ memRegion (s0.sp - 96#64) 32 ∗
      stackFrameAt (s0.sp - 96#64) mallocngStackBytes)
    (SepWP.mono hpush (fun _ _ _ _ h => h)) ?_)
  · apply Entails.trans (sepConj_mono_left hQ)
    rw [hspm]
    dsimp only [MallocngInitBlock]
    simp only [hlen]
    sep_entail
  · intro sf R hpcf hrunf hf
    apply SepWP.done hpcf hrunf
    rcases hf with ⟨h8f, h21f, h19f, h23f, hfpf, hstablef, hvm, hpushregs, hR⟩
    have hstablem : heapU8CleanupStable s0 sm := by
      rcases hcsm with ⟨_, _, _, h22, _, _, h25, h26, h27, h28, _, hvec⟩
      exact ⟨hspm, h22, h25, h26, h27, h28, hvec, hprocm⟩
    have hstable := heapU8CleanupStable_trans hstablem hstablef
    have htail : MallocngProcPreserved sm sf := hstablef.2.2.2.2.2.2.2
    refine ⟨h8f, by simpa only [hlen] using h21f, h19f.trans hcsm.1,
      h23f.trans hcsm.2.2.2.2.1, hfpf.trans hcsm.2.2.2.2.2.2.2.2.2.2.1,
      hstable, heapU8PushRegs_prefix hpushregs hcsm.2.1 hcsm.2.2.2.2.1 hcsm.2.2.2.1,
      data, hne, halign, hwrap,
      heapVecU8_callAccounting_resume haccount htail hvm.2.1, ?_⟩
    apply Entails.trans (sepConj_mono_left hR)
    simp only [hspm, hlen]
    sep_entail

end CaseStudies.AlloyRlp.Proofs
