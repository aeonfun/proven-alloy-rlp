module

public import CaseStudies.AlloyRlp.Proofs.DecodeAppendGrowthResources
public import CaseStudies.AlloyRlp.Proofs.DecodeAppendChildErrors

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

def appendGrowingMemory [RlpTierCHeapPlaced] (h : HeapContext) (entry : State)
    (p vec data : BitVec 64) (capacity length : Nat) (payload bytes : List UInt8)
    (budget : MallocngBudget) (ivs : List (BitVec 64 × Nat)) :=
  appendStepMemory h entry p vec data capacity length payload bytes budget ivs ∗
    memRegion (entry.sp + 24#64) 24

def appendGrowingResult [RlpTierCHeapPlaced] (h : HeapContext) (entry sf : State)
    (p vec data : BitVec 64) (capacity length : Nat) (payload bytes : List UInt8)
    (budget : MallocngBudget) (ivs : List (BitVec 64 × Nat)) (r : AppendResult) :=
  appendRawVec vec data (appendCapacityAfter capacity length r.values.length) (length + r.values.length) ∗
    tierCOwnedVec h data 8 8 (length + r.values.length) (appendCapacityAfter capacity length r.values.length)
      (payload ++ (r.values.map wordLE).flatten) ∗ inputBytes p bytes ∗
    memRegion (entry.sp + 8#64) 16 ∗ memRegion (entry.sp + 24#64) 24 ∗
    memRegion (entry.sp - 64#64) 64 ∗ memRegion (entry.sp - 112#64) 48 ∗
    MallocngPostEnv h.iface h.γ
      (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (appendAllocatorHeapPlacement tchMpl)))
      h.tp h.brkStart (appendBudgetAfter capacity length budget r.values.length) ivs entry sf ∗
    stackFrameAt (entry.sp - 112#64) mallocngStackBytes

def appendGrowingPost [RlpTierCHeapPlaced] (h : HeapContext) (entry : State)
    (p vec data : BitVec 64) (capacity length : Nat) (payload bytes : List UInt8)
    (budget : MallocngBudget) (ivs : List (BitVec 64 × Nat)) (r : AppendResult) :=
  fun sf Q => appendChildReturnStable entry sf ∧
    (if r.error = 0 then sf.readReg64 .x8 = 0#64 else
      ∃ tag, tag < 8 ∧ sf.readReg64 .x19 = BitVec.ofNat 64 tag ∧ appendWrapperErrorCode tag = r.error) ∧
    ∃ data' : BitVec 64, (length + r.values.length ≤ capacity → data' = data) ∧
      (Q ⊢ appendGrowingResult h entry sf p vec data' capacity length payload bytes budget ivs r)

/-- A malformed child returns every growing-loop resource, including the
allocator environment at the same budget and the entire growth/allocator stack. -/
theorem appendCore_growing_error [RlpTierCHeapPlaced] (h : HeapContext) (s0 : State)
    (bytes payload : List UInt8) (e : DecodeError) (p vec data : BitVec 64)
    (capacity length : Nat) (budget : MallocngBudget) (ivs : List (BitVec 64 × Nat))
    (hn : bytes ≠ []) (hd : decodeU64 bytes = .error e)
    (hb : bytes.length < 2^64) (hptr : p.toNat + bytes.length ≤ 2^64)
    (hfloor : 32 ≤ s0.sp.toNat) (hpc : s0.pc = tchPl0.base + 340#64)
    (hrun : s0.status = .Running) (hsp : s0.spAligned = true)
    (hx8 : s0.readReg64 .x8 = BitVec.ofNat 64 bytes.length) (hx19 : s0.readReg64 .x19 = 1#64)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded tchMpl s0.mem) :
    SepWP (tchPC0.rebase tchPl0.base (fun _ => none)) (tchPl0.base + 756#64) s0
      (appendGrowingMemory h s0 p vec data capacity length payload bytes budget ivs)
      (appendGrowingPost h s0 p vec data capacity length payload bytes budget ivs ⟨[], 0, e.code⟩) := by
  have he : e.code ≠ 0 := by cases e <;> simp [DecodeError.code, RlpError.code] <;> split <;> decide
  have hp := append_segment_preserved appendCore0_noHooks rfl
    (appendCore_child_error_pure s0 bytes p e hn hd hb hptr hfloor hpc hrun hsp hx8 hx19)
  have hsplit : memRegion (s0.sp - 64#64) 64 =
      memRegion (s0.sp - 64#64) 32 ∗ memRegion (s0.sp - 32#64) 32 := by
    change memRegion (s0.sp - 64#64) (32 + 32) = _
    rw [memRegion_split _ 32 32 (by decide)]
    congr 2
    bv_arith
  refine SepWP.mono (SepWP.weaken_pre ?_ (SepWP.frame_sepPost hp
    (F := tierCOwnedVec h data 8 8 length capacity payload ∗ appendRawVec vec data capacity length ∗
      memRegion (s0.sp - 64#64) 32 ∗ memRegion (s0.sp - 112#64) 48 ∗
      MallocngEnv h.iface h.γ
        (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (appendAllocatorHeapPlacement tchMpl)))
        h.tp h.brkStart budget ivs s0 ∗ stackFrameAt (s0.sp - 112#64) mallocngStackBytes))) ?_
    (by wp_close_oom_default)
  · unfold appendGrowingMemory appendStepMemory
    rw [hsplit]
    conv =>
      rhs
      rw [sepConj_assoc]
    apply Entails.pure_right hcl
    sep_entail
  · intro sf Q hpcf hrunf hf
    rcases hf with ⟨⟨hnsp, tag, ht, h19, hcode, hstable⟩, hQ⟩
    refine ⟨hstable, by simpa only [he, ↓reduceIte] using ⟨tag, ht, h19, hcode⟩,
      data, (by intro; rfl), ?_⟩
    have hproc : MallocngProcPreserved s0 sf := hstable.2.2.2.2.2.2.2.2
    have he := append_env_to_post h.iface h.γ
      (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (appendAllocatorHeapPlacement tchMpl)))
      h.tp h.brkStart budget ivs s0 sf hproc hnsp.2.2.1 hnsp.2.1
    apply Entails.trans hQ
    unfold appendGrowingResult
    simp only [List.length_nil, appendCapacityAfter, appendBudgetAfter, Nat.add_zero,
      List.map_nil, List.flatten_nil, List.append_nil, hsplit]
    apply Entails.trans (Q := MallocngEnv h.iface h.γ
      (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (appendAllocatorHeapPlacement tchMpl)))
      h.tp h.brkStart budget ivs s0 ∗
      (appendRawVec vec data capacity length ∗ tierCOwnedVec h data 8 8 length capacity payload ∗
        inputBytes p bytes ∗ memRegion (s0.sp + 8#64) 16 ∗ memRegion (s0.sp + 24#64) 24 ∗
        memRegion (s0.sp - 64#64) 32 ∗ memRegion (s0.sp - 32#64) 32 ∗ memRegion (s0.sp - 112#64) 48 ∗
        stackFrameAt (s0.sp - 112#64) mallocngStackBytes)) (by sep_entail)
    apply Entails.trans (sepConj_mono_left he)
    sep_entail

end CaseStudies.AlloyRlp.Proofs
