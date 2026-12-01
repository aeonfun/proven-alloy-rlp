module

public import CaseStudies.AlloyRlp.Proofs.HeapVecU64AllocatorError
public import CaseStudies.AlloyRlp.Proofs.HeapVecU64GrowingReturn
public import CaseStudies.AlloyRlp.Proofs.HeapVecU8LoopCleanup

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj Arm64.CType ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- A malformed child at any allocated iteration runs through actual free
and RET. This accepts the exact vector and scratch returned by the growing
loop, and retains the reviewed budget envelope after releasing its capacity. -/
theorem heapVecU64_loop_error_return [RlpHeapPlaced] (h : HeapContext)
    (hAlloc : AllocatorContract h.iface heapMpl) (n : Nat)
    (entry s0 : State) (first : UInt8) (tail : List UInt8)
    (p data out : BitVec 64) (capacity length : Nat) (bs : List (BitVec 8))
    (b : MallocngBudget) (ivs : List (BitVec 64 × Nat))
    (e : DecodeError) (he : decodeUInt 8 (first :: tail) = .error e)
    (hp : 0 < capacity) (hc : capacity < 2^64)
    (hbudget : HeapBudgetPost h n (8 * capacity) b)
    (hwf : (MallocngInitBlock h.iface h.γ).pureWf data (8 * capacity, bs))
    (hb : (first :: tail).length < 2^64)
    (hfit : p.toNat + (first :: tail).length ≤ 2^64)
    (hsps : 32 ≤ s0.sp.toNat)
    (hpc : s0.pc = heapPl11.base + 420#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hcl : alloyRlpHeapMultiLib.CodeLoaded heapMpl s0.mem)
    (hfp : s0.readReg64 .fp = s0.sp + 64#64)
    (hx8 : s0.readReg64 .x8 = BitVec.ofNat 64 (first :: tail).length)
    (hx20 : s0.readReg64 .x20 = 1#64) (hx19 : s0.readReg64 .x19 = out)
    (hx26 : s0.readReg64 .x26 = entry.readReg64 .x26)
    (hx27 : s0.readReg64 .x27 = entry.readReg64 .x27)
    (hx28 : s0.readReg64 .x28 = entry.readReg64 .x28)
    (hv : calleeSavedVRegs s0 = calleeSavedVRegs entry) :
    let A := mallocngAddrsOfPlacement (heapAllocatorSparsePlacement heapMpl)
    let b' := mallocngFreeBudget false (8 * capacity) b
    SepWP (heapPC11.rebase heapPl11.base (fun _ => none)) (entry.readReg64 .lr) s0
      ((heapU64LoopMemory h s0.sp p data capacity length bs (first :: tail) ∗
        MallocngEnv h.iface h.γ A h.tp h.brkStart b ivs s0) ∗
        memRegion (s0.sp + 40#64) 24 ∗ heapU64SavedRegs s0.sp entry ∗ memRegion out 40 ∗
        pointsToBytesRO (heapMpl.ρ heapErrorTableSym) alloyRlpHeapPlacedData1)
      (fun sf Q => sf.readReg64 .x0 = BitVec.ofNat 64 e.code ∧
        sf.sp = s0.sp + 144#64 ∧ CalleeSavedPreserved entry sf ∧
        MallocngProcPreserved s0 sf ∧ HeapBudgetPost h n 0 b' ∧
        (Q ⊢ inputBytes p (first :: tail) ∗ memRegion s0.sp 144 ∗
          pointsToBytes out ((heapRecord 0 0 { error := e.code }).map UInt8.toBitVec) ∗
          pointsToBytesRO (heapMpl.ρ heapErrorTableSym) alloyRlpHeapPlacedData1 ∗
          stackFrameAt s0.sp 1136 ∗
          MallocngPostEnv h.iface h.γ A h.tp h.brkStart b' ivs s0 sf)) := by
  dsimp only
  have hfreewf : (MallocngFreeableBlock h.iface h.γ).pureWf data (8 * capacity) := by
    dsimp only [MallocngFreeableBlock]
    rw [ite_eq_right hwf.1]
    exact ⟨hwf.2.1, hwf.2.2.1⟩
  have hfree := heapVecU64_item_error_free_return hAlloc h.γ entry s0 first tail p data out
    h.tp h.brkStart capacity length b ivs e he hp hc hb hfit hsps hpc hrun hsp hcl
    hfp hx8 hx20 hx19 hx26 hx27 hx28 hv
  dsimp only at hfree
  have hne : (data == 0#64) = false := by simp [hwf.1]
  rw [hne] at hfree
  refine SepWP.mono (SepWP.weaken_pre ?_ (heapVecU8_frame
    (F := stackFrameAt (s0.sp - 1024#64) 112) hfree)) ?_
  · unfold heapU64LoopMemory inputBytes
    have hf := heapU8_init_freeable h.iface h.γ data (8 * capacity) bs hwf
    apply Entails.trans (Entails.pure_right hfreewf (Entails.refl _))
    have hs := heapU64_growth_scratch s0.sp
    have hs' : memRegion (s0.sp + 40#64) 24 =
        memRegion (s0.sp + 40#64) 16 ∗ memRegion (s0.sp + 56#64) 8 := by
      rw [show (24 : Nat) = 16 + 8 by decide, memRegion_split _ 16 8 (by decide)]
      congr 2
      bv_arith
    rw [hs']
    refine Entails.trans ?_ (Entails.trans
      (sepConj_mono_left (Q :=
        heapU64LoopLocals s0.sp p data capacity length (first :: tail).length ∗
        pointsToBytesRO p ((first :: tail).map UInt8.toBitVec) ∗
        (memRegion (s0.sp - 64#64) 64 ∗ memRegion (s0.sp - 112#64) 48 ∗
          stackFrameAt (s0.sp - 112#64) mallocngStackBytes) ∗
        MallocngEnv h.iface h.γ
          (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement heapMpl)) h.tp h.brkStart b ivs s0 ∗
        memRegion (s0.sp + 40#64) 16 ∗ memRegion (s0.sp + 56#64) 8 ∗
        heapU64SavedRegs s0.sp entry ∗ memRegion out 40 ∗
        pointsToBytesRO (heapMpl.ρ heapErrorTableSym) alloyRlpHeapPlacedData1 ∗
        ⌜(MallocngFreeableBlock h.iface h.γ).pureWf data (8 * capacity)⌝) hf) ?_)
    · sep_entail
    · rw [hs, show (1136 : Nat) = 1024 + 112 by decide, stackFrameAt_split s0.sp 1024 112 (by decide)]
      try unfold inputBytes
      dsimp only [MallocngFreeableBlock]
      rw [ite_eq_right hwf.1]
      sep_entail
  · intro sf R hpcf hrunf hf
    rcases hf with ⟨R', ⟨h0f, hspf, hcsf, hprocf, haccount, hR'⟩, hR⟩
    refine ⟨h0f, hspf, hcsf, hprocf, heapBudgetPost_free h n (8 * capacity) b (by omega) hbudget, ?_⟩
    apply Entails.trans hR
    apply Entails.trans (sepConj_mono_left hR')
    rw [show (1136 : Nat) = 1024 + 112 by decide, stackFrameAt_split s0.sp 1024 112 (by decide)]
    sep_entail

end CaseStudies.AlloyRlp.Proofs
