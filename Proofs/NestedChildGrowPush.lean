module

public import CaseStudies.AlloyRlp.Proofs.NestedChildGrowAll

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

theorem nestedChildLoopStable_of_calleeSaved {s0 sf : State}
    (hsp : sf.sp = s0.sp) (hcs : CalleeSavedPreserved s0 sf)
    (hp : MallocngProcPreserved s0 sf) : nestedChildLoopStable s0 sf := by
  unfold nestedChildLoopStable CalleeSavedPreserved MallocngProcPreserved at *
  simp_all

/-- Every real first/repeated growth call followed by the pending byte store.
The initialized prefix is retained, the input cursor does not move again, and
all resources needed by the next iteration are returned with exact accounting. -/
theorem nestedChild_grow_push_all [RlpTierCHeapPlaced] {J : MallocngIface}
    (hAlloc : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl → AllocatorContract J (tierCAllocatorPlacement mpl)) (γ : GhostName)
    (s0 : State) (value : UInt8) (cursor oldData p tp brkStart : BitVec 64)
    (capacity remaining : Nat) (bs : List (BitVec 8)) (rest : List UInt8)
    (b : MallocngBudget) (ivs : List (BitVec 64 × Nat))
    (hcap : capacity < 2^62) (hlen : bs.length = capacity)
    (hreq : max (2 * capacity) 8 ≤ MallocngMaxAllocSize) (hb : remaining < 2^64)
    (hpc : s0.pc = nestedChildPl10.base + 364#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hx22 : s0.readReg64 .x22 = BitVec.ofNat 64 bs.length)
    (hx20 : s0.readReg64 .x20 = BitVec.ofNat 64 value.toNat)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem) :
    let A := mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
    let newCapacity := max (2 * capacity) 8
    SepWP (nestedChildPC10.rebase nestedChildPl10.base (fun _ => none))
      (nestedChildPl10.base + (if remaining = 0 then 596#64 else 400#64)) s0
      (heapU8LoopLocals s0.sp cursor oldData capacity bs.length remaining ∗
        pointsToBytesRO p (rest.map UInt8.toBitVec) ∗
        memRegion (s0.sp - 64#64) 64 ∗ memRegion (s0.sp - 96#64) 32 ∗
        nestedChildGrowOld J γ oldData capacity bs ∗
        MallocngEnv J γ A tp brkStart b ivs s0 ∗
        stackFrameAt (s0.sp - 96#64) mallocngStackBytes)
      (fun sf Q => sf.readReg64 .x8 = BitVec.ofNat 64 remaining ∧
        sf.readReg64 .x22 = BitVec.ofNat 64 (bs.length + 1) ∧
        sf.readReg64 .x0 = s0.readReg64 .x21 ∧ nestedChildLoopStable s0 sf ∧
        ∃ data : BitVec 64, data ≠ 0#64 ∧ 16 ∣ data.toNat ∧ data.toNat + newCapacity < 2^64 ∧
          MallocngCallAccounting 16 (MallocngStepBound (nestedChildGrowRequest capacity) b.peakCount) s0 sf ∧
          (Q ⊢ heapU8LoopLocals s0.sp cursor data newCapacity (bs.length + 1) remaining ∗
            pointsToBytesRO p (rest.map UInt8.toBitVec) ∗
            memRegion (s0.sp - 64#64) 64 ∗ memRegion (s0.sp - 96#64) 32 ∗
            (MallocngInitBlock J γ).interp data (newCapacity, bs ++ [value.toBitVec]) ∗
            MallocngPostEnv J γ A tp brkStart (nestedChildGrowBudget capacity bs b) ivs s0 sf ∗
            stackFrameAt (s0.sp - 96#64) mallocngStackBytes))
      (fun sf => ⌜NestedOuterGrowthOom (nestedChildGrowRequest capacity) b.peakCount s0 sf⌝) := by
  dsimp only
  have hroom : bs.length < max (2 * capacity) 8 := by omega
  have hnew : max (2 * capacity) 8 < 2^64 := by omega
  have hg := nestedChild_growCall_all hAlloc γ s0 cursor oldData p tp brkStart capacity bs.length
    remaining bs rest b ivs hcap (by omega) hreq hpc hrun hsp hcl
  apply MultiPlacedLib.seq_codeLoaded (mid := nestedChildPl10.base + 372#64) hcl
  refine SepWP.weaken_pre (by rw [sepConj_emp]; exact Entails.refl _)
    (heapVecU8_seq_frame (F := emp) hg ?_)
  intro sm Q hpcm hrunm hm
  rcases hm with ⟨hspm, hcsm, hlrm, hprocm, data, hne, halign, hwrap, haccount, hQ⟩
  apply SepWP.done hpcm hrunm
  intro _
  have h20m : sm.readReg64 .x20 = BitVec.ofNat 64 value.toNat := by
    unfold CalleeSavedPreserved at hcsm; simp_all
  have h22m : sm.readReg64 .x22 = BitVec.ofNat 64 bs.length := by
    unfold CalleeSavedPreserved at hcsm; simp_all
  have h21m : sm.readReg64 .x21 = s0.readReg64 .x21 := by
    unfold CalleeSavedPreserved at hcsm; simp_all
  have hmstable := nestedChildLoopStable_of_calleeSaved hspm hcsm hprocm
  have hp := nestedChild_pending_push J γ
    (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl)))
    s0 sm value cursor data tp brkStart (max (2 * capacity) 8) remaining bs
    (nestedChildGrowBudget capacity bs b) ivs hroom hnew hb hpcm hrunm
    (by simpa only [State.spAligned, hspm] using hsp) h22m h20m
  refine SepWP.weaken_pre ?_ (heapVecU8_seq_frame
    (F := pointsToBytesRO p (rest.map UInt8.toBitVec) ∗
      memRegion (s0.sp - 64#64) 64 ∗ memRegion (s0.sp - 96#64) 32 ∗
      stackFrameAt (s0.sp - 96#64) mallocngStackBytes)
    (SepWP.mono hp (fun _ _ _ _ hp => hp)) ?_)
  · apply Entails.trans (sepConj_mono_left hQ)
    rw [hspm]
    dsimp only [MallocngInitBlock]
    sep_entail
  · intro sf R hpcf hrunf hf
    rcases hf with ⟨h8f, h22f, h0f, hstablef, hvm, hR⟩
    have htail : MallocngProcPreserved sm sf := hstablef.2.2.2.2.2.2.2.2.2.2.2
    refine SepWP.done hpcf hrunf ⟨h8f, h22f, h0f.trans h21m,
      nestedChildLoopStable_trans hmstable hstablef, data, hne, halign, hwrap,
      heapVecU8_callAccounting_resume haccount htail hvm.2.1, ?_⟩
    apply Entails.trans (sepConj_mono_left hR)
    rw [hspm]
    dsimp only [MallocngInitBlock]
    sep_entail

end CaseStudies.AlloyRlp.Proofs
