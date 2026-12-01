module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorMetaAuxvState

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

set_option maxHeartbeats 2000000
set_option Elab.async false

/-- Complete real secret initialization using the actual allocator auxv
predicate, in either tracked or untracked form. The same snapshot/ghost
authority is restored with all caller cells and the actual chosen secret.
No concrete-snapshot premise, allocator premise or input restriction is added. -/
theorem tierCAllocatorVm_meta_secret_state [RlpTierCHeapPlaced]
    (s0 : State) (γ : GhostName) (auxv : BitVec 64) (snap : Option MallocngAuxvSnap)
    (oldSecret saved21 saved22 oldScratch : BitVec 64)
    (hpc : s0.pc = tierCMetaInitPl25.base + 92#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem)
    (hx20 : s0.readReg64 .x20 = Obj.pageOf (nestedMpl.ρ "__malloc_context")) :
    SepWP (tierCMetaInitPC25.rebase tierCMetaInitPl25.base (fun _ => none))
      (tierCMetaInitPl25.base + 28#64) s0
      (MallocngAuxvState γ auxv snap ∗ ((nestedMpl.ρ "__libc" + 8#64) ↦₆₄ auxv) ∗
        ((s0.sp + 32#64) ↦₆₄ saved21) ∗ ((s0.sp + 40#64) ↦₆₄ saved22) ∗
        ((s0.sp + 72#64) ↦₆₄ oldScratch) ∗ (nestedMpl.ρ "__malloc_context" ↦₆₄ oldSecret) ∗
        ((nestedMpl.ρ "__malloc_context" + 8#64) ↦₃₂ 0#32))
      (fun sf Q => sf.sp = s0.sp ∧
        CalleeSavedPreserved (s0.writeReg64 .x19 (sf.readReg64 .x19)) sf ∧
        MallocngProcPreserved s0 sf ∧ sf.mem.perm = s0.mem.perm ∧
        sf.physMemAvail = s0.physMemAvail ∧ sf.brk = s0.brk ∧
        ∃ secret : BitVec 64,
          Q ⊢ MallocngAuxvState γ auxv snap ∗ ((nestedMpl.ρ "__libc" + 8#64) ↦₆₄ auxv) ∗
            ((s0.sp + 32#64) ↦₆₄ s0.readReg64 .x21) ∗
            ((s0.sp + 40#64) ↦₆₄ s0.readReg64 .x22) ∗ ((s0.sp + 72#64) ↦₆₄ secret) ∗
            (nestedMpl.ρ "__malloc_context" ↦₆₄ secret) ∗
            ((nestedMpl.ρ "__malloc_context" + 8#64) ↦₃₂ 1#32)) := by
  apply SepWP.weaken_pre (sepConj_mono_left (tierCAllocatorAuxvState_open γ auxv snap))
  simp only [sepExists_sepConj_left, sepConj_assoc]
  apply SepWP.exists_elim; intro pre
  apply SepWP.exists_elim; intro suf
  apply SepWP.exists_elim; intro random
  apply SepWP.exists_elim; intro nullVal
  apply SepWP.exists_elim; intro secret
  apply SepWP.exists_elim; intro K
  apply SepWP.pure_elim
  rintro ⟨hw, hrestore⟩
  have hcall := tierCAllocatorVm_meta_secret s0 auxv random secret oldSecret saved21 saved22
    oldScratch nullVal pre suf hw.1 hw.2.1 hpc hrun hsp hcl hx20
  have hf := heapVecU8_frame hcall (F := K)
  refine SepWP.weaken_pre (by sep_entail) (SepWP.mono hf ?_ (by wp_close_oom_default))
  intro sf Q _ _ ⟨Qr, ⟨hp, her⟩, heframe⟩
  rcases hp with ⟨hspf, hcsf, hprocf, hpermf, hphysf, hbrkf⟩
  refine ⟨hspf, ?_, hprocf, hpermf, hphysf, hbrkf, secret, ?_⟩
  · have h19f : sf.readReg64 .x19 = BitVec.ofNat 64 (16 * (pre.length + 1 + suf.length)) :=
      hcsf.readReg64_x19
    rw [h19f]
    exact hcsf
  · apply Entails.trans heframe
    apply Entails.trans (sepConj_mono_left her)
    apply Entails.trans (Q :=
      ((auxv ↦₆₄* ((pre ++ [(25#64, random)] ++ suf ++ [(0#64, nullVal)]).flatMap
        fun e => [e.1, e.2])) ∗ ((random + 8#64) ↦₆₄ secret) ∗ K) ∗
      ((nestedMpl.ρ "__libc" + 8#64) ↦₆₄ auxv) ∗
        ((s0.sp + 32#64) ↦₆₄ s0.readReg64 .x21) ∗
        ((s0.sp + 40#64) ↦₆₄ s0.readReg64 .x22) ∗ ((s0.sp + 72#64) ↦₆₄ secret) ∗
        (nestedMpl.ρ "__malloc_context" ↦₆₄ secret) ∗
        ((nestedMpl.ρ "__malloc_context" + 8#64) ↦₃₂ 1#32))
    · sep_entail
    · exact sepConj_mono_left hrestore

end CaseStudies.AlloyRlp.Proofs
