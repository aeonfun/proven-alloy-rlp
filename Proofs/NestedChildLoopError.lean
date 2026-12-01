module

public import CaseStudies.AlloyRlp.Proofs.NestedChildItemErrorFree
public import CaseStudies.AlloyRlp.Proofs.NestedChildStep
public import CaseStudies.AlloyRlp.Proofs.HeapVecU8LoopCleanup

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Cleanup accepts exactly the initialized vector and scratch returned by
any actual growing child prefix. Both initialized and spare bytes are freed;
all frame and allocator scratch bytes return, with the precise released budget. -/
theorem nestedChild_loop_error_return [RlpTierCHeapPlaced] {J : MallocngIface}
    (hAlloc : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl → AllocatorContract J (tierCAllocatorPlacement mpl)) (γ : GhostName)
    (entry s0 : State) (first : UInt8) (tail : List UInt8)
    (p data out tp brkStart : BitVec 64) (capacity : Nat) (bs : List (BitVec 8))
    (b : MallocngBudget) (ivs : List (BitVec 64 × Nat))
    (e : DecodeError) (he : decodeUInt 1 (first :: tail) = .error e)
    (hc : 0 < capacity) (hcap : capacity < 2^64)
    (hwf : (MallocngInitBlock J γ).pureWf data (capacity, bs))
    (hb : (first :: tail).length < 2^64) (hfit : p.toNat + (first :: tail).length ≤ 2^64)
    (hpc : s0.pc = nestedChildPl10.base + 400#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hfp : s0.readReg64 .fp = s0.sp + 80#64)
    (hx8 : s0.readReg64 .x8 = BitVec.ofNat 64 (first :: tail).length)
    (hx19 : s0.readReg64 .x19 = 1#64) (hx0 : s0.readReg64 .x0 = out)
    (hx21 : s0.readReg64 .x21 = out)
    (hx23 : s0.readReg64 .x23 = entry.readReg64 .x23)
    (hx24 : s0.readReg64 .x24 = entry.readReg64 .x24)
    (hx25 : s0.readReg64 .x25 = entry.readReg64 .x25)
    (hx26 : s0.readReg64 .x26 = entry.readReg64 .x26)
    (hx27 : s0.readReg64 .x27 = entry.readReg64 .x27)
    (hx28 : s0.readReg64 .x28 = entry.readReg64 .x28)
    (hv : calleeSavedVRegs s0 = calleeSavedVRegs entry)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem) :
    let A := mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
    SepWP (nestedChildPC10.rebase nestedChildPl10.base (fun _ => none)) (entry.readReg64 .lr) s0
      ((nestedChildLoopMemory J γ s0.sp p data capacity bs (first :: tail) ∗
        MallocngEnv J γ A tp brkStart b ivs s0) ∗
        memRegion (s0.sp + 40#64) 40 ∗ nestedChildSaved s0.sp entry ∗ memRegion out 32)
      (fun sf Q => sf.sp = s0.sp + 128#64 ∧ CalleeSavedPreserved entry sf ∧
        MallocngProcPreserved s0 sf ∧ MallocngCallAccounting 0 0 s0 sf ∧
        ∃ index : Nat, index < 10 ∧ heapU8ErrorCode index = e.code ∧
          (Q ⊢ inputBytes p (first :: tail) ∗ memRegion s0.sp 128 ∗
            nestedChildErr out (BitVec.ofNat 64 index) ∗
            MallocngPostEnv J γ A tp brkStart (mallocngFreeBudget false capacity b) ivs s0 sf ∗
            stackFrameAt s0.sp 1120)) := by
  dsimp only
  have hfreewf : (MallocngFreeableBlock J γ).pureWf data capacity := by
    dsimp only [MallocngFreeableBlock]
    rw [ite_eq_right hwf.1]
    exact ⟨hwf.2.1, hwf.2.2.1⟩
  have hf := nestedChild_item_error_free hAlloc γ entry s0 first tail p data out tp brkStart
    capacity bs.length b ivs e he hc hcap hb hfit hpc hrun hsp hfp hx8 hx19 hx0 hx21
    hx23 hx24 hx25 hx26 hx27 hx28 hv hcl
  dsimp only at hf
  have hne : (data == 0#64) = false := by simp [hwf.1]
  rw [hne] at hf
  refine SepWP.mono (SepWP.weaken_pre ?_ (heapVecU8_frame
    (F := stackFrameAt (s0.sp - 1024#64) 96) hf)) ?_
  · unfold nestedChildLoopMemory nestedChildGrowOld
    simp only [Nat.ne_of_gt hc, ↓reduceIte]
    rw [pure_sepConj_of_true hwf]
    have hfree := heapU8_init_freeable J γ data capacity bs hwf
    apply Entails.trans (Entails.pure_right hfreewf (Entails.refl _))
    refine Entails.trans ?_ (Entails.trans
      (sepConj_mono_left (Q := heapU8LoopLocals s0.sp p data capacity bs.length (first :: tail).length ∗
        pointsToBytesRO p ((first :: tail).map UInt8.toBitVec) ∗
        (memRegion (s0.sp - 64#64) 64 ∗ memRegion (s0.sp - 96#64) 32 ∗
          stackFrameAt (s0.sp - 96#64) mallocngStackBytes) ∗
        MallocngEnv J γ
          (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl)))
          tp brkStart b ivs s0 ∗ memRegion (s0.sp + 40#64) 40 ∗
        nestedChildSaved s0.sp entry ∗ memRegion out 32 ∗
        ⌜(MallocngFreeableBlock J γ).pureWf data capacity⌝) hfree) ?_)
    · dsimp only [MallocngInitBlock]; sep_entail
    · rw [heapU8_growth_scratch s0.sp, show (1120 : Nat) = 1024 + 96 by decide,
        stackFrameAt_split s0.sp 1024 96 (by decide)]
      unfold inputBytes
      dsimp only [MallocngFreeableBlock, MallocngInitBlock]
      rw [ite_eq_right hwf.1]
      sep_entail
  · intro sf R hpcf hrunf hret
    rcases hret with ⟨R', ⟨hspf, hcsf, hprocf, haccount, index, hi, hcode, hR'⟩, hR⟩
    refine ⟨hspf, hcsf, hprocf, haccount, index, hi, hcode, ?_⟩
    apply Entails.trans hR
    apply Entails.trans (sepConj_mono_left hR')
    rw [show (1120 : Nat) = 1024 + 96 by decide, stackFrameAt_split s0.sp 1024 96 (by decide)]
    sep_entail

end CaseStudies.AlloyRlp.Proofs
