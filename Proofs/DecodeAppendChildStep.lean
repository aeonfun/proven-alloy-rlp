module

public import CaseStudies.AlloyRlp.Proofs.DecodeAppendGrowingChild
public import CaseStudies.AlloyRlp.Proofs.DecodeAppendGrowthModel
public import CaseStudies.AlloyRlp.Proofs.HeapModel

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

def AppendLoopOom (mpl : MultiPlacement) (requestBound peakBound : Nat) (s0 sf : State) : Prop :=
  ∃ request peak, request ≤ requestBound ∧ peak ≤ peakBound ∧ AppendGrowthOom mpl request peak s0 sf

theorem appendLoopOom_prefix [RlpTierCHeapPlaced] {mpl : MultiPlacement} {request peak : Nat} {s0 sm sf : State}
    (hs : Steps (tchPC0.rebase tchPl0.base (fun _ => none)) s0 sm)
    (ho : AppendLoopOom mpl request peak sm sf) : AppendLoopOom mpl request peak s0 sf := by
  rcases ho with ⟨r, p, hr, hp, ho⟩
  exact ⟨r, p, hr, hp, appendGrowthOom_prefix appendCore0_noHooks rfl hs ho⟩

def appendStepMemory [RlpTierCHeapPlaced] (h : HeapContext) (entry : State)
    (p vec data : BitVec 64) (capacity length : Nat) (payload bytes : List UInt8)
    (budget : MallocngBudget) (ivs : List (BitVec 64 × Nat)) :=
  tierCOwnedVec h data 8 8 length capacity payload ∗ appendRawVec vec data capacity length ∗
    ((entry.sp + 8#64) ↦₆₄ p) ∗ ((entry.sp + 16#64) ↦₆₄ BitVec.ofNat 64 bytes.length) ∗ inputBytes p bytes ∗
    memRegion (entry.sp - 64#64) 64 ∗ memRegion (entry.sp - 112#64) 48 ∗
    MallocngEnv h.iface h.γ
      (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (appendAllocatorHeapPlacement tchMpl)))
      h.tp h.brkStart budget ivs entry ∗ stackFrameAt (entry.sp - 112#64) mallocngStackBytes

def appendStepPost [RlpTierCHeapPlaced] (h : HeapContext) (entry : State)
    (p vec data : BitVec 64) (capacity length : Nat) (payload bytes : List UInt8)
    (value consumed : Nat) (budget : MallocngBudget) (ivs : List (BitVec 64 × Nat)) :=
  fun sf Q => sf.readReg64 .x8 = BitVec.ofNat 64 (bytes.drop consumed).length ∧
    appendChildReturnStable entry sf ∧ sf.readReg64 .x2 = vec ∧
    sf.readReg64 .x19 = entry.readReg64 .x19 ∧ sf.readReg64 .x21 = vec ∧
    ∃ data' : BitVec 64, (length < capacity → data' = data) ∧
      (Q ⊢ appendRawVec vec data' (appendPushCapacity capacity length) (length + 1) ∗
        tierCOwnedVec h data' 8 8 (length + 1) (appendPushCapacity capacity length) (payload ++ wordLE value) ∗
        ((entry.sp + 8#64) ↦₆₄ (p + BitVec.ofNat 64 consumed)) ∗
        ((entry.sp + 16#64) ↦₆₄ BitVec.ofNat 64 (bytes.drop consumed).length) ∗ inputBytes p bytes ∗
        memRegion (entry.sp - 64#64) 64 ∗ memRegion (entry.sp - 112#64) 48 ∗
        MallocngPostEnv h.iface h.γ
          (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (appendAllocatorHeapPlacement tchMpl)))
          h.tp h.brkStart (appendPushBudget capacity length budget) ivs entry sf ∗
        stackFrameAt (entry.sp - 112#64) mallocngStackBytes)

theorem append_env_to_post (J : MallocngIface) (γ : GhostName) (A : VerifiedLibraries.Mallocng.MallocngAddrs)
    (tp brkStart : BitVec 64) (b : MallocngBudget) (ivs : List (BitVec 64 × Nat))
    (s0 sf : State) (hp : MallocngProcPreserved s0 sf)
    (hb : sf.brk = s0.brk) (hm : sf.mem.perm = s0.mem.perm) :
    MallocngEnv J γ A tp brkStart b ivs s0 ⊢ MallocngPostEnv J γ A tp brkStart b ivs s0 sf := by
  unfold MallocngPostEnv
  apply Entails.sepExists_right ivs
  apply Entails.pure_right (heap_noOrphan_of_perm ivs hm)
  rw [heapVecU8_env_prefix J γ A tp brkStart b ivs s0 sf hp hb]
  exact Entails.refl _

/-- One successful child, with either spare capacity or actual first/repeated
growth. Uniform bounds are loop invariants, discharged from resources later. -/
theorem appendCore_child_step [RlpTierCHeapPlaced] (ctx : HeapContext)
    (hAlloc : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl → AllocatorContract VerifiedLibraries.Mallocng.Proofs.mallocngIface (appendAllocatorHeapPlacement mpl))
    (s0 : State) (bytes payload : List UInt8) (value consumed : Nat)
    (p vec data : BitVec 64) (capacity length bound peakBound : Nat) (b : MallocngBudget)
    (ivs : List (BitVec 64 × Nat)) (hd : decodeU64 bytes = .ok (value, consumed))
    (hroom : length ≤ capacity) (hc : capacity ≤ bound) (ht : 2 * (length + bytes.length) + 4 ≤ bound)
    (hbound : bound < 2^59) (hmax : 8 * bound ≤ MallocngMaxAllocSize)
    (hpeak : b.peakCount ≤ peakBound)
    (hb : bytes.length < 2^64) (hpc : s0.pc = tchPl0.base + 340#64)
    (hrun : s0.status = .Running) (hsp : s0.spAligned = true)
    (hx2 : s0.readReg64 .x2 = vec) (hx21 : s0.readReg64 .x21 = vec)
    (hx8 : s0.readReg64 .x8 = BitVec.ofNat 64 bytes.length)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded tchMpl s0.mem) :
    let h := {ctx with iface := VerifiedLibraries.Mallocng.Proofs.mallocngIface}
    SepWP (tchPC0.rebase tchPl0.base (fun _ => none))
      (tchPl0.base + (if (bytes.drop consumed).length = 0 then 708#64 else 340#64)) s0
      (appendStepMemory h s0 p vec data capacity length payload bytes b ivs)
      (appendStepPost h s0 p vec data capacity length payload bytes value consumed b ivs)
      (fun sf => ⌜AppendLoopOom tchMpl (8 * bound + MaxAlignedAllocAlign) peakBound s0 sf⌝) := by
  dsimp only
  let h := {ctx with iface := VerifiedLibraries.Mallocng.Proofs.mallocngIface}
  by_cases hr : length < capacity
  · have hp := append_segment_preserved appendCore0_noHooks rfl
      (appendCore_owned_child_success_pure h s0 bytes payload value consumed p vec data capacity length
        hd hr hb hpc hrun hsp hx2 hx8)
    refine SepWP.mono (SepWP.weaken_pre ?_ (SepWP.frame_sepPost hp
      (F := memRegion (s0.sp - 64#64) 64 ∗ memRegion (s0.sp - 112#64) 48 ∗
        MallocngEnv h.iface h.γ
          (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (appendAllocatorHeapPlacement tchMpl)))
          h.tp h.brkStart b ivs s0 ∗ stackFrameAt (s0.sp - 112#64) mallocngStackBytes))) ?_
      (by wp_close_oom_default)
    · unfold appendStepMemory
      sep_entail
    · intro sf Q hpcf hrunf hf
      rcases hf with ⟨⟨hnsp, h8, hs⟩, hQ⟩
      have hproc : MallocngProcPreserved s0 sf := (appendItemStable_to_return hs).2.2.2.2.2.2.2.2
      refine ⟨h8, appendItemStable_to_return hs, hs.2.2.2.1.trans hx2,
        hs.2.2.2.2.1, hs.2.2.2.2.2.1.trans hx21, data, (by intro; rfl), ?_⟩
      have he := append_env_to_post h.iface h.γ
        (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (appendAllocatorHeapPlacement tchMpl)))
        h.tp h.brkStart b ivs s0 sf hproc hnsp.2.2.1 hnsp.2.1
      apply Entails.trans hQ
      simp only [appendPushCapacity, appendPushBudget, hr, ↓reduceIte]
      apply Entails.trans (Q := MallocngEnv h.iface h.γ
        (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (appendAllocatorHeapPlacement tchMpl)))
        h.tp h.brkStart b ivs s0 ∗
        (appendRawVec vec data capacity (length + 1) ∗
          tierCOwnedVec h data 8 8 (length + 1) capacity (payload ++ wordLE value) ∗
          ((s0.sp + 8#64) ↦₆₄ (p + BitVec.ofNat 64 consumed)) ∗
          ((s0.sp + 16#64) ↦₆₄ BitVec.ofNat 64 (bytes.drop consumed).length) ∗ inputBytes p bytes ∗
          memRegion (s0.sp - 64#64) 64 ∗ memRegion (s0.sp - 112#64) 48 ∗
          stackFrameAt (s0.sp - 112#64) mallocngStackBytes)) (by sep_entail)
      apply Entails.trans (sepConj_mono_left he)
      sep_entail
  · have hl : length = capacity := by omega
    subst length
    have hprog := heap_uint_progress 8 bytes value consumed hd
    have hn : 0 < bytes.length := by omega
    have hnew : max (2 * capacity) 4 ≤ bound := by omega
    have hp := appendCore_full_child ctx hAlloc s0 bytes payload value consumed p vec data capacity b ivs hd
      (by omega) (by omega) hb hpc hrun hsp hx2 hx21 hx8 hcl
    dsimp only at hp
    refine SepWP.mono hp ?_ ?_
    · intro sf Q hpcf hrunf hf
      rcases hf with ⟨h8, hs, h2, h19, h21, data', hac, hQ⟩
      refine ⟨h8, hs, h2, h19, h21, data', (by intro hh; omega), ?_⟩
      simpa only [appendPushCapacity, appendPushBudget, Nat.lt_irrefl, ↓reduceIte,
        appendGrowthBudget_payload] using hQ
    · intro sf Q hs ho
      simp only [satisfies_pure_sepConj] at ho ⊢
      refine ⟨⟨appendGrowthRequest capacity, b.peakCount, ?_, hpeak, ho.1⟩, ho.2⟩
      unfold appendGrowthRequest
      split <;> omega

end CaseStudies.AlloyRlp.Proofs
