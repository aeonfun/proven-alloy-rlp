module

public import CaseStudies.AlloyRlp.Proofs.DecodeAppendGrowCall
public import CaseStudies.AlloyRlp.Proofs.DecodeAppendAllocatorOwnership

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- First growth returns the whole reviewed empty-vector ownership, ready for
its pending value. The old zero-capacity pointer can be arbitrary. -/
theorem append_grow_malloc_typed [RlpTierCHeapPlaced] (h : HeapContext)
    (hAlloc : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl → AllocatorContract h.iface (appendAllocatorHeapPlacement mpl)) (s0 : State) (vec oldData : BitVec 64)
    (b : MallocngBudget) (ivs : List (BitVec 64 × Nat))
    (hpc : s0.pc = tchPl7.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx0 : s0.readReg64 .x0 = vec)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded tchMpl s0.mem) :
    let A := mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (appendAllocatorHeapPlacement tchMpl))
    SepWP (tchPC7.rebase tchPl7.base (fun _ => none)) (s0.readReg64 .lr) s0
      (appendRawVec vec oldData 0 0 ∗
        memRegion (s0.sp - 64#64) 64 ∗ memRegion (s0.sp - 112#64) 48 ∗
        MallocngEnv h.iface h.γ A h.tp h.brkStart b ivs s0 ∗
        stackFrameAt (s0.sp - 112#64) mallocngStackBytes)
      (fun sf Q =>
        sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧
        sf.readReg64 .lr = s0.readReg64 .lr ∧ MallocngProcPreserved s0 sf ∧
        ∃ data : BitVec 64,
          MallocngCallAccounting 16 (MallocngStepBound 32 b.peakCount) s0 sf ∧
          (Q ⊢ appendRawVec vec data 4 0 ∗ tierCOwnedVec h data 8 8 0 4 [] ∗
            memRegion (s0.sp - 64#64) 64 ∗ memRegion (s0.sp - 112#64) 48 ∗
            MallocngPostEnv h.iface h.γ A h.tp h.brkStart (mallocngAllocBudget true 32 b) ivs s0 sf ∗
            stackFrameAt (s0.sp - 112#64) mallocngStackBytes))
      (fun sf => ⌜AppendGrowthOom tchMpl 32 b.peakCount s0 sf⌝) := by
  dsimp only
  refine SepWP.weaken_pre ?_ (heapVecU8_seq_frame
    (F := ((vec + 16#64) ↦₆₄ 0#64))
    (append_grow_malloc hAlloc h.γ s0 vec oldData h.tp h.brkStart b ivs hpc hrun hsp hx0 hcl) ?_)
  · unfold appendRawVec
    sep_entail
  · intro sf Q hpcf hrunf hf
    apply SepWP.done hpcf hrunf
    rcases hf with ⟨hspf, hcs, hlr, hp, data, hne, ha, hb, hac, he⟩
    refine ⟨hspf, hcs, hlr, hp, data, hac, ?_⟩
    have hi := append_init_to_owned h data 4 0 [] (by decide) rfl (by decide) (by decide)
      ⟨hne, ha, by simpa using hb, by simp⟩
    apply Entails.trans (sepConj_mono_left he)
    unfold appendRawVec
    simp only [MallocngInitBlock, List.map_nil, List.length_nil,
      pointsToBytes_nil, sepConj_emp, emp_sepConj, Nat.sub_zero, BitVec.add_zero] at hi
    apply Entails.trans (Q := (h.iface.Block h.γ data 32 ∗ memRegion data 32) ∗
      (memRegion (s0.sp - 64#64) 64 ∗ memRegion (s0.sp - 112#64) 48 ∗
      MallocngPostEnv h.iface h.γ (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (appendAllocatorHeapPlacement tchMpl))) h.tp h.brkStart (mallocngAllocBudget true 32 b) ivs s0 sf ∗
      stackFrameAt (s0.sp - 112#64) mallocngStackBytes) ∗
      ((vec ↦₆₄ 4#64) ∗ ((vec + 8#64) ↦₆₄ data) ∗ ((vec + 16#64) ↦₆₄ 0#64))) (by sep_entail)
    apply Entails.trans (sepConj_mono_left hi)
    sep_entail

/-- Reallocation preserves the complete initialized prefix and reissues every
reviewed ownership clause at the doubled/minimum capacity. -/
theorem append_grow_realloc_typed [RlpTierCHeapPlaced] (h : HeapContext)
    (hAlloc : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl → AllocatorContract h.iface (appendAllocatorHeapPlacement mpl)) (s0 : State) (vec oldData : BitVec 64)
    (capacity length : Nat) (payload : List UInt8)
    (b : MallocngBudget) (ivs : List (BitVec 64 × Nat))
    (hpos : 0 < capacity) (hcap : capacity < 2^59) (hlen : payload.length = 8 * length)
    (hroom : length ≤ capacity) (hreq : 8 * max (2 * capacity) 4 ≤ MallocngMaxAllocSize)
    (hpc : s0.pc = tchPl7.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx0 : s0.readReg64 .x0 = vec)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded tchMpl s0.mem) :
    let A := mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (appendAllocatorHeapPlacement tchMpl))
    let newCapacity := max (2 * capacity) 4
    SepWP (tchPC7.rebase tchPl7.base (fun _ => none)) (s0.readReg64 .lr) s0
      (appendRawVec vec oldData capacity length ∗
        memRegion (s0.sp - 64#64) 64 ∗ memRegion (s0.sp - 112#64) 48 ∗
        ⌜(MallocngInitBlock h.iface h.γ).pureWf oldData (8 * capacity, payload.map UInt8.toBitVec)⌝ ∗
        (MallocngInitBlock h.iface h.γ).interp oldData (8 * capacity, payload.map UInt8.toBitVec) ∗
        MallocngEnv h.iface h.γ A h.tp h.brkStart b ivs s0 ∗
        stackFrameAt (s0.sp - 112#64) mallocngStackBytes)
      (fun sf Q =>
        sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧
        sf.readReg64 .lr = s0.readReg64 .lr ∧ MallocngProcPreserved s0 sf ∧
        ∃ data : BitVec 64,
          MallocngCallAccounting 16
            (MallocngStepBound (8 * newCapacity + MaxAlignedAllocAlign) b.peakCount) s0 sf ∧
          (Q ⊢ appendRawVec vec data newCapacity length ∗
            tierCOwnedVec h data 8 8 length newCapacity payload ∗
            memRegion (s0.sp - 64#64) 64 ∗ memRegion (s0.sp - 112#64) 48 ∗
            MallocngPostEnv h.iface h.γ A h.tp h.brkStart
              (mallocngReallocBudget true (some (8 * capacity, payload.map UInt8.toBitVec))
                (8 * newCapacity) b) ivs s0 sf ∗
            stackFrameAt (s0.sp - 112#64) mallocngStackBytes))
      (fun sf => ⌜AppendGrowthOom tchMpl
        (8 * newCapacity + MaxAlignedAllocAlign) b.peakCount s0 sf⌝) := by
  dsimp only
  have hnew : capacity < max (2 * capacity) 4 := by omega
  have hsize : 8 * max (2 * capacity) 4 < 2^63 := by omega
  have hkeep : (payload.map UInt8.toBitVec).take (8 * max (2 * capacity) 4) =
      payload.map UInt8.toBitVec := by
    apply List.take_of_length_le
    simp only [List.length_map]
    omega
  have hg := append_grow_realloc hAlloc h.γ s0 vec oldData h.tp h.brkStart capacity
    (payload.map UInt8.toBitVec) b ivs hpos hcap hreq hpc hrun hsp hx0 hcl
  dsimp only at hg
  rw [hkeep] at hg
  refine SepWP.weaken_pre ?_ (heapVecU8_seq_frame
    (F := ((vec + 16#64) ↦₆₄ BitVec.ofNat 64 length)) hg ?_)
  · unfold appendRawVec
    sep_entail
  · intro sf Q hpcf hrunf hf
    apply SepWP.done hpcf hrunf
    rcases hf with ⟨hspf, hcs, hlr, hp, data, hne, ha, hb, hbs, hac, he⟩
    refine ⟨hspf, hcs, hlr, hp, data, hac, ?_⟩
    have hi := append_init_to_owned h data (max (2 * capacity) 4) length payload
      (by omega) hlen (by omega) hsize ⟨hne, ha, hb, hbs⟩
    apply Entails.trans (sepConj_mono_left he)
    let G := (vec ↦₆₄ BitVec.ofNat 64 (max (2 * capacity) 4)) ∗
      ((vec + 8#64) ↦₆₄ data) ∗ ((vec + 16#64) ↦₆₄ BitVec.ofNat 64 length) ∗
      memRegion (s0.sp - 64#64) 64 ∗ memRegion (s0.sp - 112#64) 48 ∗
      MallocngPostEnv h.iface h.γ
        (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (appendAllocatorHeapPlacement tchMpl)))
        h.tp h.brkStart
        (mallocngReallocBudget true (some (8 * capacity, payload.map UInt8.toBitVec))
          (8 * max (2 * capacity) 4) b) ivs s0 sf ∗
      stackFrameAt (s0.sp - 112#64) mallocngStackBytes
    apply Entails.trans (Q :=
      (MallocngInitBlock h.iface h.γ).interp data
        (8 * max (2 * capacity) 4, payload.map UInt8.toBitVec) ∗ G)
      (by dsimp only [G]; sep_entail)
    apply Entails.trans (sepConj_mono_left hi)
    unfold appendRawVec
    dsimp only [G]
    sep_entail

end CaseStudies.AlloyRlp.Proofs
