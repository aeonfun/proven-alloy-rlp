module

public import CaseStudies.AlloyRlp.Proofs.HeapVecU8HeaderModel
public import CaseStudies.AlloyRlp.Proofs.HeapVecU8HeaderOnly
public import CaseStudies.AlloyRlp.Proofs.HeapVecU8SuccessPost

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj Arm64.CType ProofLib VerifiedLibraries.Mallocng

/-- The reviewed allocation ceiling already implies the loop's arithmetic bound. -/
theorem heap_request_length_bound (n : Nat)
    (hmax : heapMaxRequest n ≤ MallocngMaxAllocSize) : n < 2^59 := by
  unfold heapMaxRequest MallocngMaxAllocSize at hmax
  omega

/-- Error return after actual allocation and cleanup. Historical budget peaks
may have increased, so the post-call budget is retained rather than reset. -/
theorem heap_error_post_budget (h : HeapContext) (mpl : MultiPlacement) (m : CallMemory)
    (bytes initial : List UInt8) (e : Nat) (he : e ≠ 0) (b : MallocngBudget)
    (hb : HeapBudgetPost h bytes.length 0 b) {s0 sf : State}
    (hret : sf.readReg64 .x0 = BitVec.ofNat 64 e) (hproc : MallocngProcPreserved s0 sf) :
    inputBytes m.input bytes ∗
      pointsToBytes m.output ((heapRecord 0 0 { error := e }).map UInt8.toBitVec) ∗
      memRegion (m.sp - 8192#64) 8192 ∗ heapLibraryData mpl ∗
      MallocngPostEnv h.iface h.γ (heapMallocngAddrs mpl) h.tp h.brkStart b h.dynamicIvs s0 sf ⊢
    (heapCallSpec mpl h (decoderArgs bytes) bytes initial 1 { error := e }).post m s0 sf := by
  dsimp only [heapCallSpec]
  refine Entails.sepExists_right (0#64) (Entails.sepExists_right 0
    (Entails.sepExists_right b ?_))
  apply Entails.pure_right ⟨hret, by simp [heapMaxRequest], hb, hproc⟩
  dsimp only [heapOutput, heapScratchBytes]
  rw [ite_eq_left he]
  simp only [BitVec.reduceToNat, and_self, pure_true, sepConj_emp]
  sep_entail


end CaseStudies.AlloyRlp.Proofs
