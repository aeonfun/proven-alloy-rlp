module

public import CaseStudies.AlloyRlp.Proofs.DecodeAppendGrowChild

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

def appendGrowthRequest (capacity : Nat) : Nat :=
  if capacity = 0 then 32 else 8 * max (2 * capacity) 4 + MaxAlignedAllocAlign

def appendGrowthBudget (capacity : Nat) (payload : List UInt8) (b : MallocngBudget) : MallocngBudget :=
  if capacity = 0 then mallocngAllocBudget true 32 b else
    mallocngReallocBudget true (some (8 * capacity, payload.map UInt8.toBitVec))
      (8 * max (2 * capacity) 4) b

def appendCoreGrowthPost [RlpTierCHeapPlaced] (h : HeapContext) (entry : State)
    (vec : BitVec 64) (capacity length : Nat) (payload : List UInt8)
    (budget : MallocngBudget) (request peak : Nat) (ivs : List (BitVec 64 × Nat)) :=
  fun sf Q => appendChildReturnStable entry sf ∧ sf.readReg64 .x2 = vec ∧
    sf.readReg64 .x19 = entry.readReg64 .x19 ∧ sf.readReg64 .x20 = entry.readReg64 .x20 ∧
    sf.readReg64 .x21 = vec ∧ sf.readReg64 .x22 = entry.readReg64 .x22 ∧
    ∃ data : BitVec 64, MallocngCallAccounting 16 (MallocngStepBound request peak) entry sf ∧
      (Q ⊢ appendRawVec vec data capacity length ∗ tierCOwnedVec h data 8 8 length capacity payload ∗
        memRegion (entry.sp - 64#64) 64 ∗ memRegion (entry.sp - 112#64) 48 ∗
        MallocngPostEnv h.iface h.γ
          (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (appendAllocatorHeapPlacement tchMpl)))
          h.tp h.brkStart budget ivs entry sf ∗
        stackFrameAt (entry.sp - 112#64) mallocngStackBytes)

/-- Full reviewed vector ownership alone supplies the existing allocation
input. Zero-capacity and reserved vectors use their actual distinct calls. -/
theorem appendCore_owned_grow [RlpTierCHeapPlaced] (ctx : HeapContext)
    (hAlloc : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl → AllocatorContract VerifiedLibraries.Mallocng.Proofs.mallocngIface (appendAllocatorHeapPlacement mpl))
    (s0 : State) (vec oldData : BitVec 64) (capacity : Nat) (payload : List UInt8)
    (b : MallocngBudget) (ivs : List (BitVec 64 × Nat))
    (hcap : capacity < 2^59) (hreq : 8 * max (2 * capacity) 4 ≤ MallocngMaxAllocSize)
    (hpc : s0.pc = tchPl0.base + 504#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx2 : s0.readReg64 .x2 = vec)
    (hx21 : s0.readReg64 .x21 = vec)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded tchMpl s0.mem) :
    let h := {ctx with iface := VerifiedLibraries.Mallocng.Proofs.mallocngIface}
    let A := mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (appendAllocatorHeapPlacement tchMpl))
    SepWP (tchPC0.rebase tchPl0.base (fun _ => none)) (tchPl0.base + 524#64) s0
      (tierCOwnedVec h oldData 8 8 capacity capacity payload ∗
        appendRawVec vec oldData capacity capacity ∗
        memRegion (s0.sp - 64#64) 64 ∗ memRegion (s0.sp - 112#64) 48 ∗
        MallocngEnv h.iface h.γ A h.tp h.brkStart b ivs s0 ∗
        stackFrameAt (s0.sp - 112#64) mallocngStackBytes)
      (appendCoreGrowthPost h s0 vec (max (2 * capacity) 4) capacity payload
        (appendGrowthBudget capacity payload b) (appendGrowthRequest capacity) b.peakCount ivs)
      (fun sf => ⌜AppendGrowthOom tchMpl (appendGrowthRequest capacity) b.peakCount s0 sf⌝) := by
  dsimp only
  let h := {ctx with iface := VerifiedLibraries.Mallocng.Proofs.mallocngIface}
  change SepWP _ _ _ (tierCOwnedVec h oldData 8 8 capacity capacity payload ∗ _) _ _
  wp_conv_pre => unfold tierCOwnedVec
  wp_conv_pre => rw [sepConj_assoc]
  apply SepWP.pure_elim
  intro hshape
  by_cases hz : capacity = 0
  · subst capacity
    have hp : payload = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst payload
    simp only [tierCVecStorage, ↓reduceIte, emp_sepConj, appendCoreGrowthPost,
      appendGrowthRequest, appendGrowthBudget, Nat.mul_zero, Nat.zero_add,
      show max 0 4 = 4 from rfl]
    exact appendCore_grow_malloc h hAlloc s0 vec oldData b ivs hpc hrun hsp hx2 hx21 hcl
  · have he : tierCVecStorage h oldData 8 capacity payload ⊢
        ⌜(MallocngInitBlock h.iface h.γ).pureWf oldData (8 * capacity, payload.map UInt8.toBitVec)⌝ ∗
        (MallocngInitBlock h.iface h.γ).interp oldData (8 * capacity, payload.map UInt8.toBitVec) := by
      apply Entails.trans (Q := tierCOwnedVec h oldData 8 8 capacity capacity payload)
        (Entails.pure_right hshape (Entails.refl _))
      exact append_owned_to_init ctx oldData capacity capacity payload hz
    simp only [appendCoreGrowthPost, appendGrowthRequest, appendGrowthBudget, hz, ↓reduceIte]
    refine SepWP.weaken_pre ?_
      (appendCore_grow_realloc h hAlloc s0 vec oldData capacity capacity payload b ivs
        (by omega) hcap hshape.1 (by omega) hreq hpc hrun hsp hx2 hx21 hcl)
    apply Entails.trans (sepConj_mono_left he)
    change (⌜_⌝ ∗ (h.iface.Block h.γ oldData (8 * capacity) ∗
      pointsToBytes oldData (payload.map UInt8.toBitVec) ∗
      memRegion (oldData + BitVec.ofNat 64 (payload.map UInt8.toBitVec).length)
        (8 * capacity - (payload.map UInt8.toBitVec).length))) ∗ _ ⊢ _
    simp only [List.length_map]
    sep_entail

end CaseStudies.AlloyRlp.Proofs
