module

public import CaseStudies.AlloyRlp.Proofs.DecodeAppendRestrictedCalls
import all CaseStudies.AlloyRlp.Proofs.DecodeAppendRestrictedCalls

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj Arm64.CType ProofLib ProofLib.StdStartup VerifiedLibraries.Mallocng
open VerifiedLibraries.Mallocng.Proofs
set_option maxHeartbeats 8000000
set_option Elab.async false

/- Internal refinements of the allocator call certificates. The reviewed Spec
is unchanged. Normal ownership/accounting stays identical; terminal OOM keeps
the actual tight request instead of discarding it into alignment slack. -/
c_type_spec appendTightMallocSpec (ctx J : MallocngIface) (ctx svc : State → State)
    (ctx γ : GhostName) (ctx A : VerifiedLibraries.Mallocng.MallocngAddrs) (load_addr _b)
    (req : u64) (sp : sp)
    (ghost tp brkStart : BitVec 64) (ghost b : MallocngBudget)
    (ghost ivs0 : List (BitVec 64 × Nat)) : (ret : ptr) where
  -- mallocPlaced_entry_uncond_ok / mallocngMallocSpec: exact request ceiling.
  let ok := decide (req.toNat ≤ MallocngMaxAllocSize)
  -- mallocPlaced_entry_uncond_ok / mallocngMallocSpec: unchanged budget on null.
  let b' := mallocngAllocBudget ok req.toNat b
  -- mallocPlaced_entry_uncond_ok / mallocngMallocSpec: size_t argument in x0.
  c_arg req : Val SizeT
  -- mallocPlaced_entry_uncond_ok / mallocngMallocSpec: null or owned, aligned, disjoint bytes.
  c_ret : Own (OptOwn (MallocngBlock J γ))
    (if ok then some (req.toNat, 16) else none)
  -- mallocPlaced_entry_uncond_ok / mallocngMallocSpec: runtime/locks, heap, no orphans, scratch.
  c_env (MallocngEnv J γ A tp brkStart b ivs0 s0 ∗ stackFrameAt sp mallocngStackBytes) ⇝
        (MallocngPostEnv J γ A tp brkStart b' ivs0 s0 sf ∗ stackFrameAt sp mallocngStackBytes)
  -- mallocPlaced_entry_uncond_ok / mallocngMallocSpec: process preservation and mapping delta.
  ensures_pure MallocngCallAccounting
    16 (MallocngStepBound (if ok then req.toNat else 0) b.peakCount) s0 sf
  -- mallocPlaced_entry_uncond_ok / mallocngMallocSpec: actual terminal physical/VA OOM.
  oom_when MallocngTightOomCond svc (if ok then req.toNat else 0) b.peakCount s0 sf

/-- Clause-for-clause mirror of `reallocPlaced_entry_ok`'s `mallocngReallocSpec`. -/
c_type_spec appendTightReallocSpec (ctx J : MallocngIface) (ctx svc : State → State)
    (ctx γ : GhostName) (ctx A : VerifiedLibraries.Mallocng.MallocngAddrs) (load_addr _b)
    (p : ptr) (newSize : u64) (sp : sp)
    (ghost oldBlk : Option (Nat × List (BitVec 8)))
    (ghost tp brkStart : BitVec 64) (ghost b : MallocngBudget)
    (ghost ivs0 : List (BitVec 64 × Nat)) : (ret : ptr) where
  -- reallocPlaced_entry_ok / mallocngReallocSpec: same exact request ceiling.
  let ok := decide (newSize.toNat ≤ MallocngMaxAllocSize)
  -- reallocPlaced_entry_ok / mallocngReallocSpec: entire initialized old prefix, truncated to fit.
  let keptBs := ((oldBlk.map Prod.snd).getD []).take newSize.toNat
  -- reallocPlaced_entry_ok / mallocngReallocSpec: replacement accounting, unchanged on failure.
  let b' := mallocngReallocBudget ok oldBlk newSize.toNat b
  -- reallocPlaced_entry_ok / mallocngReallocSpec: consume old ownership ONLY on success.
  c_arg p : MutRef (CondOwn (OptOwn (MallocngInitBlock J γ))) (some oldBlk) ⇝
    (if ok then none else some oldBlk)
  -- reallocPlaced_entry_ok / mallocngReallocSpec: size_t argument in x1.
  c_arg newSize : Val SizeT
  -- reallocPlaced_entry_ok / mallocngReallocSpec: null or new ownership with preserved prefix.
  c_ret : Own (OptOwn (MallocngInitBlock J γ))
    (if ok then some (newSize.toNat, keptBs) else none)
  -- reallocPlaced_entry_ok / mallocngReallocSpec: same runtime/locks, no-orphans and scratch.
  c_env (MallocngEnv J γ A tp brkStart b ivs0 s0 ∗ stackFrameAt sp mallocngStackBytes) ⇝
        (MallocngPostEnv J γ A tp brkStart b' ivs0 s0 sf ∗ stackFrameAt sp mallocngStackBytes)
  -- reallocPlaced_entry_ok / mallocngReallocSpec: exact upstream mapping allowance.
  ensures_pure MallocngCallAccounting
    16 (MallocngStepBound (if ok then newSize.toNat + MaxAlignedAllocAlign else 0) b.peakCount) s0 sf
  -- reallocPlaced_entry_ok / mallocngReallocSpec: no invented null/unchanged-state OOM promise.
  oom_when MallocngTightOomCond svc (if ok then newSize.toNat else 0) b.peakCount s0 sf


theorem appendTight_malloc_ok [RlpTierCHeapPlaced] {J : MallocngIface}
    (hAlloc : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl → appendProvedAllocator J (appendAllocatorHeapPlacement mpl)) (γ : GhostName) :
    let A := mallocngAddrsOfPlacement
      (heapAllocatorSparsePlacement (appendAllocatorHeapPlacement tchMpl))
    subroutine_ok ((tchPC0.rebase tchPl0.base (fun _ => none)).withSvc allocMallocng) (tchMpl.base 22)
      (alloyRlpTierCHeapMultiLib.withCodeLoaded tchMpl
        (ToBaseSpec.toSpec (appendTightMallocSpec J allocMallocng γ A) (tchMpl.base 22))) := by
  dsimp only
  have hJ := hAlloc tchMpl RlpTierCHeapPlaced.placeable
  change J = mallocngIface at hJ
  cases hJ
  have hc := appendAllocator_malloc_tight allocMallocng append_allocSvc_valid γ
    ((tchPC0.rebase tchPl0.base (fun _ => none)).withSvc allocMallocng)
    (by intro pc; rw [Program.withSvc_externAt?]
        exact PlacedLib.externAt?_program_rebase_none _ _ _ _)
    (Program.withSvc_svc ..)
  refine subroutine_ok_mono hc (fun _ _ _ hp => hp) (fun _ _ _ _ hq => ?_)
    (hoom := fun _ _ _ _ ho => ho)
  dsimp only [MultiPlacedLib.withCodeLoaded, mallocngMallocTightSpec, appendTightMallocSpec,
    ToBaseSpec.toSpec] at hq ⊢
  simp only [sepConj_assoc] at hq ⊢
  rw [satisfies_pure_sepConj] at hq ⊢
  exact ⟨⟨hq.1.1, MallocngCallAccounting.tight_to_step hq.1.2⟩, hq.2⟩

theorem appendTight_realloc_ok [RlpTierCHeapPlaced] {J : MallocngIface}
    (hAlloc : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl → appendProvedAllocator J (appendAllocatorHeapPlacement mpl)) (γ : GhostName) :
    let A := mallocngAddrsOfPlacement
      (heapAllocatorSparsePlacement (appendAllocatorHeapPlacement tchMpl))
    subroutine_ok ((tchPC0.rebase tchPl0.base (fun _ => none)).withSvc allocMallocng) (tchMpl.base 30)
      (alloyRlpTierCHeapMultiLib.withCodeLoaded tchMpl
        (ToBaseSpec.toSpec (appendTightReallocSpec J allocMallocng γ A) (tchMpl.base 30))) := by
  dsimp only
  have hJ := hAlloc tchMpl RlpTierCHeapPlaced.placeable
  change J = mallocngIface at hJ
  cases hJ
  exact appendAllocator_realloc_tight allocMallocng append_allocSvc_valid γ
    ((tchPC0.rebase tchPl0.base (fun _ => none)).withSvc allocMallocng)
    (by intro pc; rw [Program.withSvc_externAt?]
        exact PlacedLib.externAt?_program_rebase_none _ _ _ _)
    (Program.withSvc_svc ..)

end CaseStudies.AlloyRlp.Proofs
