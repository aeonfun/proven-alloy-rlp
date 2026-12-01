module

public import CaseStudies.AlloyRlp.Proofs.HeapVecU8InitialLoop
public import CaseStudies.AlloyRlp.Proofs.HeapVecU8ErrorPrefix

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj Arm64.CType ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- The two real growth frames and mallocng scratch form one owned region. -/
theorem heapU8_growth_scratch (sp : BitVec 64) :
    memRegion (sp - 64#64) 64 ∗ memRegion (sp - 96#64) 32 ∗
      stackFrameAt (sp - 96#64) mallocngStackBytes = stackFrameAt sp 1120 := by
  rw [show (1120 : Nat) = 96 + 1024 by decide, stackFrameAt_split sp 96 1024,
    show (96 : Nat) = 64 + 32 by decide, stackFrameAt_split sp 64 32]
  rw [stackFrameAt_eq_memRegion sp 64,
    stackFrameAt_eq_memRegion (sp - 64#64) 32]
  have ha : sp - 64#64 - 32#64 = sp - 96#64 := by bv_arith
  rw [ha]
  simp only [sepConj_assoc]

/-- Free consumes the initialized prefix and every spare byte, not only its
length or token. No value of uninitialized storage is assumed. -/
theorem heapU8_init_freeable (J : MallocngIface) (γ : GhostName)
    (data : BitVec 64) (capacity : Nat) (bs : List (BitVec 8))
    (hwf : (MallocngInitBlock J γ).pureWf data (capacity, bs)) :
    (MallocngInitBlock J γ).interp data (capacity, bs) ⊢
      (MallocngFreeableBlock J γ).interp data capacity := by
  dsimp only [MallocngInitBlock, MallocngFreeableBlock]
  rw [ite_eq_right hwf.1]
  apply sepConj_mono_right
  apply Entails.trans (sepConj_mono_left (pointsToBytes_entails_memRegion data bs))
  rw [← memRegion_split data bs.length (capacity - bs.length)
    (by have hb := data.isLt; have hf := hwf.2.2.1; omega)]
  rw [Nat.add_sub_of_le hwf.2.2.2]
  exact Entails.refl _

/-- A malformed child at any allocated iteration runs through actual free
and RET. This accepts the exact vector and scratch returned by the growing
loop, and retains the reviewed budget envelope after releasing its capacity. -/
theorem heapVecU8_loop_error_return [RlpHeapPlaced] (h : HeapContext)
    (hAlloc : AllocatorContract h.iface heapMpl) (n : Nat)
    (entry s0 : State) (first : UInt8) (tail : List UInt8)
    (p data out : BitVec 64) (capacity : Nat) (bs : List (BitVec 8))
    (b : MallocngBudget) (ivs : List (BitVec 64 × Nat))
    (e : DecodeError) (he : decodeUInt 1 (first :: tail) = .error e)
    (hp : 0 < capacity) (hc : capacity < 2^64)
    (hbudget : HeapBudgetPost h n capacity b)
    (hwf : (MallocngInitBlock h.iface h.γ).pureWf data (capacity, bs))
    (hb : (first :: tail).length < 2^64)
    (hfit : p.toNat + (first :: tail).length ≤ 2^64)
    (hpc : s0.pc = heapPl12.base + 380#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hcl : alloyRlpHeapMultiLib.CodeLoaded heapMpl s0.mem)
    (hfp : s0.readReg64 .fp = s0.sp + 64#64)
    (hx8 : s0.readReg64 .x8 = BitVec.ofNat 64 (first :: tail).length)
    (hx19 : s0.readReg64 .x19 = 1#64) (hx22 : s0.readReg64 .x22 = out)
    (hx25 : s0.readReg64 .x25 = entry.readReg64 .x25)
    (hx26 : s0.readReg64 .x26 = entry.readReg64 .x26)
    (hx27 : s0.readReg64 .x27 = entry.readReg64 .x27)
    (hx28 : s0.readReg64 .x28 = entry.readReg64 .x28)
    (hv : calleeSavedVRegs s0 = calleeSavedVRegs entry) :
    let A := mallocngAddrsOfPlacement (heapAllocatorSparsePlacement heapMpl)
    let b' := mallocngFreeBudget false capacity b
    SepWP (heapPC12.rebase heapPl12.base (fun _ => none)) (entry.readReg64 .lr) s0
      ((heapU8LoopMemory h s0.sp p data capacity bs (first :: tail) ∗
        MallocngEnv h.iface h.γ A h.tp h.brkStart b ivs s0) ∗
        memRegion (s0.sp + 40#64) 24 ∗ heapU8SavedRegs s0.sp entry ∗ memRegion out 40 ∗
        pointsToBytesRO (heapMpl.ρ heapErrorTableSym) alloyRlpHeapPlacedData1)
      (fun sf Q => sf.readReg64 .x0 = BitVec.ofNat 64 e.code ∧
        sf.sp = s0.sp + 128#64 ∧ CalleeSavedPreserved entry sf ∧
        MallocngProcPreserved s0 sf ∧ HeapBudgetPost h n 0 b' ∧
        (Q ⊢ inputBytes p (first :: tail) ∗ memRegion s0.sp 128 ∗
          pointsToBytes out ((heapRecord 0 0 { error := e.code }).map UInt8.toBitVec) ∗
          pointsToBytesRO (heapMpl.ρ heapErrorTableSym) alloyRlpHeapPlacedData1 ∗
          stackFrameAt s0.sp 1120 ∗
          MallocngPostEnv h.iface h.γ A h.tp h.brkStart b' ivs s0 sf)) := by
  dsimp only
  have hfreewf : (MallocngFreeableBlock h.iface h.γ).pureWf data capacity := by
    dsimp only [MallocngFreeableBlock]
    rw [ite_eq_right hwf.1]
    exact ⟨hwf.2.1, hwf.2.2.1⟩
  have hfree := heapVecU8_item_error_free_return hAlloc h.γ entry s0 first tail p data out
    h.tp h.brkStart capacity bs.length b ivs e he hp hc hb hfit hpc hrun hsp hcl
    hfp hx8 hx19 hx22 hx25 hx26 hx27 hx28 hv
  dsimp only at hfree
  have hne : (data == 0#64) = false := by simp [hwf.1]
  rw [hne] at hfree
  refine SepWP.mono (SepWP.weaken_pre ?_ (heapVecU8_frame
    (F := stackFrameAt (s0.sp - 1024#64) 96) hfree)) ?_
  · unfold heapU8LoopMemory
    have hf := heapU8_init_freeable h.iface h.γ data capacity bs hwf
    apply Entails.trans (Entails.pure_right hfreewf (Entails.refl _))
    have hs := heapU8_growth_scratch s0.sp
    have hs' : memRegion (s0.sp + 40#64) 24 =
        memRegion (s0.sp + 40#64) 16 ∗ memRegion (s0.sp + 56#64) 8 := by
      rw [show (24 : Nat) = 16 + 8 by decide, memRegion_split _ 16 8 (by decide)]
      congr 2
      bv_arith
    rw [hs']
    refine Entails.trans ?_ (Entails.trans
      (sepConj_mono_left (Q :=
        heapU8LoopLocals s0.sp p data capacity bs.length (first :: tail).length ∗
        pointsToBytesRO p ((first :: tail).map UInt8.toBitVec) ∗
        (memRegion (s0.sp - 64#64) 64 ∗ memRegion (s0.sp - 96#64) 32 ∗
          stackFrameAt (s0.sp - 96#64) mallocngStackBytes) ∗
        MallocngEnv h.iface h.γ
          (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement heapMpl)) h.tp h.brkStart b ivs s0 ∗
        memRegion (s0.sp + 40#64) 16 ∗ memRegion (s0.sp + 56#64) 8 ∗
        heapU8SavedRegs s0.sp entry ∗ memRegion out 40 ∗
        pointsToBytesRO (heapMpl.ρ heapErrorTableSym) alloyRlpHeapPlacedData1 ∗
        ⌜(MallocngFreeableBlock h.iface h.γ).pureWf data capacity⌝) hf) ?_)
    · sep_entail
    · rw [hs, show (1120 : Nat) = 1024 + 96 by decide, stackFrameAt_split s0.sp 1024 96 (by decide)]
      unfold inputBytes
      dsimp only [MallocngFreeableBlock]
      rw [ite_eq_right hwf.1]
      sep_entail
  · intro sf R hpcf hrunf hf
    rcases hf with ⟨R', ⟨h0f, hspf, hcsf, hprocf, haccount, hR'⟩, hR⟩
    refine ⟨h0f, hspf, hcsf, hprocf, heapBudgetPost_free h n capacity b hp hbudget, ?_⟩
    apply Entails.trans hR
    apply Entails.trans (sepConj_mono_left hR')
    rw [show (1120 : Nat) = 1024 + 96 by decide, stackFrameAt_split s0.sp 1024 96 (by decide)]
    sep_entail

end CaseStudies.AlloyRlp.Proofs
