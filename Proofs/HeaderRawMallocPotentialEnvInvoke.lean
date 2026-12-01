module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawMallocPotentialEnv

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

/-- Internal concrete-interface all-size malloc specification, with every
owned runtime/heap/count fact obtained from the existing real interface. -/
def rawMallocPotentialEnvSpec [RlpRawPlaced] (bud : MallocngBudget) (γ : GhostName)
    (tp brkStart req : BitVec 64) (ivs : List (BitVec 64 × Nat)) : Spec Unit where
  pre := fun _ s0 =>
    ⌜s0.readReg64 .x0 = req ∧ req.toNat ≤ MallocngMaxAllocSize⌝ ∗
    MallocngEnv VerifiedLibraries.Mallocng.Proofs.mallocngIface γ (rawAllocatorAddrs rawMpl)
      tp brkStart bud ivs s0 ∗ stackFrame s0 704
  post := fun _ s0 sf => ⌜RawMallocPotentialReturned bud.peakCount s0 sf⌝ ∗
    rawMallocPotentialEnvStorage s0 sf bud γ tp brkStart req ivs
  onOom := fun _ s0 sf => ⌜physPlusRw s0 ≤ physPlusRw sf ∧ s0.physMemAvail ≤ sf.physMemAvail + rawMallocPhysicalBound req.toNat bud.peakCount⌝

/-- Complete actual default_malloc, including the tail branch, is callable
from its owned real-interface heap. No allocator premise is used. -/
theorem raw_malloc_potential_env_ok [RlpRawPlaced] (bud : MallocngBudget) (γ : GhostName)
    (tp brkStart req : BitVec 64) (ivs : List (BitVec 64 × Nat)) :
    subroutine_ok (rawPC22.rebase rawPl22.base (fun _ => none)) rawPl22.base
      (alloyRlpTierCHeapMultiLib.withCodeLoaded rawMpl
        (rawMallocPotentialEnvSpec bud γ tp brkStart req ivs)) := by
  apply subroutine_ok_of_sepWP_init
  intro _ R s0 hpc hrun hm hsp
  let P := MallocngEnv VerifiedLibraries.Mallocng.Proofs.mallocngIface γ (rawAllocatorAddrs rawMpl)
    tp brkStart bud ivs s0 ∗ stackFrame s0 704
  let H := s0.readReg64 .x0 = req ∧ req.toNat ≤ MallocngMaxAllocSize
  change s0.mem ⊨ ((⌜H⌝ ∗ P) ∗
    ⌜alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl s0.mem⌝) ∗ R at hm
  have he : ((⌜H⌝ ∗ P) ∗ ⌜alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl s0.mem⌝) ∗ R =
    ⌜H⌝ ∗ ⌜alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl s0.mem⌝ ∗ (P ∗ R) := by ac_rfl
  rw [he, satisfies_pure_sepConj, satisfies_pure_sepConj] at hm
  obtain ⟨⟨hx0, hmax⟩, hcl, hm⟩ := hm
  refine ⟨P, hm, SepWP.mono (raw_malloc_default_potential_env s0 bud γ tp brkStart req ivs
    hmax hpc hrun hsp hx0 hcl) ?_⟩
  intro sf Q _ _ ⟨hp, hQ⟩
  refine ⟨?_, hp.1, hp.2.1⟩
  intro hmem
  exact Satisfies.mono (sepConj_mono_left (Entails.trans hQ
    (Entails.pure_right hp (Entails.refl _)))) hmem

/-- The exact retained default_malloc block can be invoked by any hook-free
standard-SVC program under actual Tier C loading. -/
theorem raw_malloc_potential_env_cross [RlpRawPlaced] (bud : MallocngBudget) (γ : GhostName)
    (tp brkStart req : BitVec 64) (ivs : List (BitVec 64 × Nat)) (P : Program)
    (hno : ∀ pc, P.externAt? pc = none) (hsvc : P.svc = Syscall.standard) :
    subroutine_ok P rawPl22.base
      (alloyRlpTierCHeapMultiLib.withCodeLoaded rawMpl
        (rawMallocPotentialEnvSpec bud γ tp brkStart req ivs)) :=
  MultiPlacedLib.subroutine_ok_of_block (by decide : 22 < alloyRlpTierCHeapMultiLib.blocks.length)
    (raw_malloc_potential_env_ok bud γ tp brkStart req ivs) hno hsvc

/-- Invocation from the real decoder or another actual caller. The count
invariant is extracted from the real heap; only the internal request bound
remains explicit, with no successful allocation or allocator premise. -/
theorem raw_malloc_potential_env_call [RlpRawPlaced] (bud : MallocngBudget) (γ : GhostName)
    (tp brkStart req : BitVec 64) (ivs : List (BitVec 64 × Nat))
    (hmax : req.toNat ≤ MallocngMaxAllocSize)
    (P : Program) (hno : ∀ pc, P.externAt? pc = none) (hsvc : P.svc = Syscall.standard)
    (s0 : State) (hpc : s0.pc = rawPl22.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx0 : s0.readReg64 .x0 = req)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl s0.mem) :
    SepWP P (s0.readReg64 .lr) s0
      (MallocngEnv VerifiedLibraries.Mallocng.Proofs.mallocngIface γ (rawAllocatorAddrs rawMpl)
        tp brkStart bud ivs s0 ∗ stackFrame s0 704)
      (sepPostState (RawMallocPotentialReturned bud.peakCount s0)
        (fun sf => rawMallocPotentialEnvStorage s0 sf bud γ tp brkStart req ivs))
      (fun sf => ⌜physPlusRw s0 ≤ physPlusRw sf ∧ s0.physMemAvail ≤ sf.physMemAvail + rawMallocPhysicalBound req.toNat bud.peakCount⌝) := by
  have hcall := raw_malloc_potential_env_cross bud γ tp brkStart req ivs P hno hsvc
  refine SepWP.call_subroutine_frame hcall (x := ()) (F := emp)
    hpc hrun hsp rfl ?_ ?_ ?_ ?_ ?_
  · intro R hm
    simpa [MultiPlacedLib.withCodeLoaded, rawMallocPotentialEnvSpec, hx0,
      hmax, hcl, sepConj_assoc] using hm
  · intro R sf hs hm
    simp [MultiPlacedLib.withCodeLoaded, rawMallocPotentialEnvSpec] at hm
  · intro R code sf hs hm
    simp [MultiPlacedLib.withCodeLoaded, rawMallocPotentialEnvSpec] at hm
  · intro sf hpcf hrunf _ _
    simp only [MultiPlacedLib.withCodeLoaded, rawMallocPotentialEnvSpec,
      sepConj_emp]
    apply SepWP.pure_elim; intro hp
    apply SepWP.done hpcf hrunf
    exact ⟨hp, Entails.refl _⟩
  · intro R sf hs hm
    simpa [MultiPlacedLib.withCodeLoaded, rawMallocPotentialEnvSpec] using hm

end CaseStudies.AlloyRlp.Proofs.Raw
