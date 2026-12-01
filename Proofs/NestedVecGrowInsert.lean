module

public import CaseStudies.AlloyRlp.Proofs.NestedVecGrowCall
public import CaseStudies.AlloyRlp.Proofs.NestedVecAfterGrowPush

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Complete actual full-capacity outer insertion: the real grow-one BL,
first malloc/repeated realloc, both saved frames, RawVec rewrite, growth
backedge and pending Rust descriptor store. All prior descriptor bytes survive;
child allocations may be framed. No allocator success is assumed. -/
theorem nestedVec_grow_insert [RlpTierCHeapPlaced] {J : MallocngIface}
    (hAlloc : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl → AllocatorContract J (tierCAllocatorPlacement mpl)) (γ : GhostName)
    (h : HeapContext) (n : Nat) (sInit s0 : State)
    (values : List UInt8) (a : TierCAllocation) (p oldData tp brkStart : BitVec 64)
    (capacity remaining : Nat) (bytes : List (BitVec 8))
    (b : MallocngBudget) (ivs : List (BitVec 64 × Nat))
    (hfit : TierCHeapResourcesFit h n sInit) (hcount : capacity ≤ n)
    (hlen : bytes.length = 24 * capacity) (hb : remaining < 2^64)
    (hpc : s0.pc = nestedPl13.base + 440#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hx20 : s0.readReg64 .x20 = 24#64)
    (hx23 : s0.readReg64 .x23 = BitVec.ofNat 64 a.capacity)
    (hx24 : s0.readReg64 .x24 = BitVec.ofNat 64 capacity)
    (hx25 : s0.readReg64 .x25 = BitVec.ofNat 64 values.length)
    (hx26 : s0.readReg64 .x26 = a.data)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem) :
    let A := mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
    let newCapacity := max (2 * capacity) 4
    let stored := bytes ++ nestedDecodedRustBytes [(values, a)]
    SepWP (nestedPC13.rebase nestedPl13.base (fun _ => none))
      (nestedPl13.base + (if remaining = 0 then 528#64 else 396#64)) s0
      ((nestedVecLoopLocals s0.sp p oldData capacity capacity remaining ∗
        memRegion (s0.sp - 64#64) 64 ∗ memRegion (s0.sp - 112#64) 48 ∗
        nestedOuterGrowOld J γ oldData capacity bytes ∗
        MallocngEnv J γ A tp brkStart b ivs s0 ∗
        stackFrameAt (s0.sp - 112#64) mallocngStackBytes))
      (fun sf Q => sf.readReg64 .x24 = BitVec.ofNat 64 (capacity + 1) ∧
        nestedVecLoopStable s0 sf ∧ ∃ data : BitVec 64,
          (MallocngInitBlock J γ).pureWf data (24 * newCapacity, stored) ∧
          MallocngCallAccounting 16 (MallocngStepBound (nestedOuterGrowRequest capacity) b.peakCount) s0 sf ∧
          (Q ⊢ nestedVecLoopLocals s0.sp p data newCapacity (capacity + 1) remaining ∗
            memRegion (s0.sp - 64#64) 64 ∗ memRegion (s0.sp - 112#64) 48 ∗
            (MallocngInitBlock J γ).interp data (24 * newCapacity, stored) ∗
            MallocngPostEnv J γ A tp brkStart (nestedOuterGrowBudget capacity bytes b) ivs s0 sf ∗
            stackFrameAt (s0.sp - 112#64) mallocngStackBytes))
      (fun sf => ⌜NestedOuterGrowthOom (nestedOuterGrowRequest capacity) b.peakCount s0 sf⌝) := by
  dsimp only
  have hcall := nestedVec_grow_call_all hAlloc γ h n sInit s0 oldData tp brkStart capacity bytes b ivs
    hfit hcount (by omega) hpc hrun hsp hcl
  dsimp only at hcall
  apply MultiPlacedLib.seq_codeLoaded (mid := nestedPl13.base + 448#64) hcl
  refine SepWP.weaken_pre (by unfold nestedVecLoopLocals; sep_entail)
    (heapVecU8_seq_frame (F := ((s0.sp + 24#64) ↦₆₄ BitVec.ofNat 64 capacity) ∗
      ((s0.sp + 32#64) ↦₆₄ p) ∗ ((s0.sp + 40#64) ↦₆₄ BitVec.ofNat 64 remaining)) hcall ?_)
  intro sm Q hpcm hrunm hm
  rcases hm with ⟨hspm, hcsm, hlrm, hprocm, data, hdata, halign, hwrap, haccount, hQ⟩
  apply SepWP.weaken_pre (sepConj_mono_left hQ)
  apply SepWP.done hpcm hrunm
  intro _
  have h20m : sm.readReg64 .x20 = 24#64 := by unfold CalleeSavedPreserved at hcsm; simp_all
  have h23m : sm.readReg64 .x23 = BitVec.ofNat 64 a.capacity := by unfold CalleeSavedPreserved at hcsm; simp_all
  have h24m : sm.readReg64 .x24 = BitVec.ofNat 64 capacity := by unfold CalleeSavedPreserved at hcsm; simp_all
  have h25m : sm.readReg64 .x25 = BitVec.ofNat 64 values.length := by unfold CalleeSavedPreserved at hcsm; simp_all
  have h26m : sm.readReg64 .x26 = a.data := by unfold CalleeSavedPreserved at hcsm; simp_all
  have hn := nestedOuter_grow_resources h n capacity sInit hfit hcount
  have hsize : 24 * max (2 * capacity) 4 < 2^64 := by
    have hq := hn.2.2.2
    unfold MallocngMaxAllocSize at hq
    omega
  have hroom : capacity < max (2 * capacity) 4 := by omega
  have ht := nestedVec_after_grow_push J γ
    (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))) s0 sm
    values a p data tp brkStart (max (2 * capacity) 4) capacity remaining bytes
    (nestedOuterGrowBudget capacity bytes b) ivs hlen hroom hsize hb hpcm hrunm
    (by simpa only [State.spAligned, hspm] using hsp) h20m h23m h24m h25m h26m
  refine SepWP.mono (SepWP.weaken_pre ?_ (heapVecU8_frame ht
    (F := memRegion (s0.sp - 64#64) 64 ∗ memRegion (s0.sp - 112#64) 48 ∗
      stackFrameAt (s0.sp - 112#64) mallocngStackBytes))) ?_ (by wp_close_oom_default)
  · rw [hspm]
    unfold nestedVecLoopLocals
    dsimp only [MallocngInitBlock]
    sep_entail
  · intro sf R hpcf hrunf hf
    rcases hf with ⟨_, ⟨h24f, hstablef, hvmf, hR⟩, hframe⟩
    have hprocf : MallocngProcPreserved sm sf := hstablef.2.2.2.2.2.2.2.2.2.2.2.2.2
    have hstable : nestedVecLoopStable s0 sf := by
      unfold nestedVecLoopStable nestedVecPushStable CalleeSavedPreserved MallocngProcPreserved at *
      simp_all
    have hwf : (MallocngInitBlock J γ).pureWf data
        (24 * max (2 * capacity) 4, bytes ++ nestedDecodedRustBytes [(values, a)]) :=
      ⟨hdata, halign, hwrap, by simp only [List.length_append, nestedDecodedRustBytes_length,
        List.length_cons, List.length_nil, Nat.reduceAdd, Nat.mul_one]; omega⟩
    refine ⟨h24f, hstable, data, hwf, heapVecU8_callAccounting_resume haccount hprocf hvmf.2.1,
      Entails.trans hframe ?_⟩
    apply Entails.trans (sepConj_mono_left hR)
    rw [hspm]
    dsimp only [MallocngInitBlock]
    sep_entail

end CaseStudies.AlloyRlp.Proofs
