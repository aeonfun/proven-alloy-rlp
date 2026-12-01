module
public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorFreeRetiredFinish

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.TierCFree
open Arm64 Arm64.Obj ProofLib
open VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs
arm64_proof_prelude
set_option maxHeartbeats 2000000
set_option Elab.async false

/-- The exact current allocator environment survives the real retirement
continuation. Its errno word is borrowed, read and restored by machine code. -/
theorem free_retired_finish_env [RlpTierCHeapPlaced]
    (γ : GhostName) (tp brkStart : BitVec 64) (bf : MallocngBudget)
    (roots : List (BitVec 64 × Nat))
    (s0 s : State) (w5 addr len : BitVec 64)
    (hlen : len ≠ 0#64) (halAddr : 4096 ∣ addr.toNat) (halLen : 4096 ∣ len.toNat)
    (hfit : addr.toNat + len.toNat ≤ 2^48)
    (hpc : s.pc = tierCFreePl24.base + 724#64) (hrun : s.status = .Running)
    (hsp : s.sp = s0.sp - 48#64) (hal : s.spAligned = true) (hal0 : s0.spAligned = true)
    (h19 : s.readReg64 .x19 = len) (h20 : s.readReg64 .x20 = addr)
    (hcs : CalleeSaved22_28 s0 s)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s.mem) :
    SepWP (tierCFreePC24.rebase tierCFreePl24.base (fun _ => none)) (s0.readReg64 .lr) s
      (MallocngEnv mallocngIface γ tierCEnframeStoreAddrs tp brkStart bf roots s ∗
        memRegion addr len.toNat ∗ memMapped addr len.toNat ∗
        stackFrameAt (s0.sp - 48#64) 224 ∗ LibcFreeSpillSlots s0.sp s0 w5)
      (fun sf Q => sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧
        MallocngProcPreserved s sf ∧ sf.brk = s.brk ∧
        sf.mem.perm = (s.mem.unmapNonFrozen addr len.toNat).perm ∧
        sf.physMemAvail = s.physMemAvail + s.mem.countRw addr len.toNat ∧
        (∀ a, (a - addr).toNat < len.toNat → sf.mem.perm a = none) ∧
        physPlusRw sf = physPlusRw s ∧
        (Q ⊢ stackFrame s0 272 ∗
          MallocngEnv mallocngIface γ tierCEnframeStoreAddrs tp brkStart bf roots sf)) := by
  refine SepWP.weaken_pre (sepConj_mono_left
    (mallocngEnv_focus_errno γ tierCEnframeStoreAddrs tp brkStart bf roots s)) ?_
  wp_focus_pure; rintro ⟨htp, hbrks⟩
  simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  apply SepWP.exists_elim; intro errno
  let Rest := mallocngIface.MallocngCore γ tierCEnframeStoreAddrs brkStart s.brk bf roots ∗
    ((tierCEnframeStoreAddrs.libc + 3#64) ↦₈ 0#8) ∗
    ((tierCEnframeStoreAddrs.libc + 48#64) ↦₆₄ 4096#64)
  refine SepWP.weaken_pre ?_ (SepWP.mono
    (free_retired_finish s0 s w5 addr len errno Rest hlen halAddr halLen hfit
      hpc hrun hsp hal hal0 h19 h20 hcs hcl) ?_)
  · rw [htp]; dsimp only [Rest]; sep_entail
  · rintro sf Q _ _ ⟨hspf, hcsf, hprocf, hbrkf, hpermf, hphysf, hfree, hcon, hQ⟩
    refine ⟨hspf, hcsf, hprocf, hbrkf, hpermf, hphysf, hfree, hcon, Entails.trans hQ ?_⟩
    unfold MallocngEnv
    rw [pure_sepConj_of_true ⟨hprocf.2.2.1.trans htp, hprocf.2.2.2.1.trans hbrks⟩]
    change _ ⊢ stackFrame s0 272 ∗ MallocngHeapImpl γ tierCEnframeStoreAddrs tp brkStart sf.brk bf roots
    rw [MallocngHeapImpl_eq, hbrkf]
    dsimp only [Rest, mallocngIface]
    unfold MallocngRuntime
    rw [htp]
    apply Entails.trans (Q := stackFrame s0 272 ∗
      MallocngCoreImpl γ tierCEnframeStoreAddrs brkStart s.brk bf roots ∗
      (((tp - 0xa4#64) ↦₃₂ errno) ∗
        ((tierCEnframeStoreAddrs.libc + 3#64) ↦₈ 0#8) ∗
        ((tierCEnframeStoreAddrs.libc + 48#64) ↦₆₄ 4096#64))) (by sep_entail)
    exact sepConj_mono_right (sepConj_mono_right
      (sepConj_mono_left (Entails.sepExists_intro
        (P := fun ev : BitVec 32 => (tp - 0xa4#64) ↦₃₂ ev) errno)))

end CaseStudies.AlloyRlp.Proofs.TierCFree
