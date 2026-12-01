module

public import CaseStudies.AlloyRlp.Proofs.HeapVecU64GrowingLoop

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- The first accepted u64 item performs the actual 32-byte allocation,
initializes one word and establishes the loop's owned-vector invariant. -/
theorem heapVecU64_initial_step [RlpHeapPlaced] (h : HeapContext)
    (hAlloc : AllocatorContract h.iface heapMpl) (n : Nat)
    (s0 : State) (first : UInt8) (tail : List UInt8) (value consumed : Nat)
    (p oldData : BitVec 64)
    (ho : decodeUInt 8 (first :: tail) = .ok (value, consumed))
    (hb : (first :: tail).length < 2^64)
    (hpc : s0.pc = heapPl11.base + 420#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hx8 : s0.readReg64 .x8 = BitVec.ofNat 64 (first :: tail).length)
    (hx22 : s0.readReg64 .x22 = 0#64)
    (hx1 : s0.readReg64 .x1 = s0.readReg64 .x23)
    (hcl : alloyRlpHeapMultiLib.CodeLoaded heapMpl s0.mem) :
    let A := mallocngAddrsOfPlacement (heapAllocatorSparsePlacement heapMpl)
    let remaining := ((first :: tail).drop consumed).length
    SepWP (heapPC11.rebase heapPl11.base (fun _ => none))
      (heapPl11.base + (if remaining = 0 then 692#64 else 420#64)) s0
      (heapU64LoopLocals s0.sp p oldData 0 0 (first :: tail).length ∗ inputBytes p (first :: tail) ∗
        memRegion (s0.sp - 64#64) 64 ∗ memRegion (s0.sp - 112#64) 48 ∗
        MallocngEnv h.iface h.γ A h.tp h.brkStart h.budget h.dynamicIvs s0 ∗
        stackFrameAt (s0.sp - 112#64) mallocngStackBytes)
      (fun sf Q =>
        sf.readReg64 .x8 = BitVec.ofNat 64 remaining ∧ sf.readReg64 .x22 = 1#64 ∧
        sf.readReg64 .x1 = s0.readReg64 .x1 ∧ heapU64LoopStable s0 sf ∧
        ∃ data : BitVec 64, sf.readReg64 .x24 = data ∧
          (MallocngInitBlock h.iface h.γ).pureWf data (32, unpack64 (BitVec.ofNat 64 value)) ∧
          (Q ⊢ heapU64LoopMemory h s0.sp (p + BitVec.ofNat 64 consumed) data 4 1
              (unpack64 (BitVec.ofNat 64 value)) ((first :: tail).drop consumed) ∗
            inputBytes p ((first :: tail).take consumed) ∗
            MallocngPostEnv h.iface h.γ A h.tp h.brkStart
              (mallocngAllocBudget true 32 h.budget) h.dynamicIvs s0 sf))
      (fun sf => ⌜HeapAllocatorTerminalOom heapMpl h n s0 sf⌝) := by
  dsimp only
  have hg := heapVecU64_full_item hAlloc h.γ s0 first tail value consumed p oldData h.tp h.brkStart
    0 [] h.budget h.dynamicIvs ho (by decide) (by decide) rfl hb hpc hrun hsp hx8 hx22 hcl
  refine SepWP.mono (SepWP.weaken_pre ?_ hg) ?_ ?_
  · simp only [heapU64GrowOld, ↓reduceIte, sepConj_emp, emp_sepConj]
    sep_entail
  · intro sf Q hpcf hrunf hf
    rcases hf with ⟨h8f, h22f, h1f, hstable, data, h24f, hne, halign, hwrap, haccount, hQ⟩
    refine ⟨h8f, by simpa using h22f, h1f.trans hx1.symm, hstable, data,
      h24f, ⟨hne, halign, by simpa using hwrap, by simp [unpack64_length]⟩, ?_⟩
    apply Entails.trans hQ
    unfold heapU64LoopMemory
    have hp := heap_uint_progress 8 (first :: tail) value consumed ho
    rw [heapU64_input_split (first :: tail) p consumed hp.2.1]
    simp only [heapU64GrowBudget, ↓reduceIte, Nat.mul_zero, Nat.zero_add, Nat.max_eq_right
      (show 0 ≤ 4 by decide), Nat.reduceMul, List.nil_append]
    sep_entail
  · intro sf R hs hoom
    simp only [satisfies_pure_sepConj] at hoom ⊢
    have hr : 32 ≤ heapMaxRequest n := by
      unfold heapMaxRequest; omega
    exact ⟨heapU8GrowthOom_export_exact hr (Nat.le_max_left _ _) (Nat.le_max_left _ _) (by simpa only [HeapU64GrowthOom, ↓reduceIte] using hoom.1), hoom.2⟩

end CaseStudies.AlloyRlp.Proofs
