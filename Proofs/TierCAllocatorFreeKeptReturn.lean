module
public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorNontrivialKeptEntry
public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorMallocUnlock

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.TierCFree
open Arm64 Arm64.Obj ProofLib ProofLib.ProgramReflection ProofLib.GenPlacedFetches
open VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs
arm64_proof_prelude
set_option maxHeartbeats 2000000
set_option Elab.async false

@[simp, arm64_norm, wp_norm] theorem free_unlock_target [RlpTierCHeapPlaced] :
    tierCFreePl24.base + 720#64 +
      (tierCFreePl24.ρ "__unlock" - tierCFreePl24.base - 720#64) =
      tierCMallocUnlockPl39.base := by
  have hl : lookupBlockSym "__unlock" alloyRlpTierCHeapMultiLib.blocks = some (39, 0) := by decide
  have he : tierCFreePl24.ρ "__unlock" = tierCMallocUnlockPl39.base := by
    simp [tierCFreePl24, tierCMallocUnlockPl39, MultiPlacedLib.blockPlacement,
      MultiPlacedLib.resolve, hl]
  rw [he]; bv_arith

/-- The real common-join BL and uncontended release leaf preserve the exact
memory and physical reserve, along with every callee-saved register. -/
theorem free_unlock_call [RlpTierCHeapPlaced]
    (s0 : State) (lk : BitVec 64)
    (hpc : s0.pc = tierCFreePl24.base + 720#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (h0 : s0.readReg64 .x0 = lk)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem) :
    SepWP (tierCFreePC24.rebase tierCFreePl24.base (fun _ => none))
      (tierCFreePl24.base + 724#64) s0 (lk ↦₃₂ 0#32)
      (fun sf Q => sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧
        MallocngProcPreserved s0 sf ∧ sf.brk = s0.brk ∧ sf.mem = s0.mem ∧
        sf.physMemAvail = s0.physMemAvail ∧ (Q ⊢ lk ↦₃₂ 0#32)) := by
  have hcall := MultiPlacedLib.subroutine_ok_of_block
    (P := tierCFreePC24.rebase tierCFreePl24.base (fun _ => none))
    (j := 39) (by decide) (tierCAllocatorVm_malloc_unlock_ok lk 0#32 (by decide))
    (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _) rfl
  wp_step
  refine SepWP.call_subroutine_frame hcall (x := ()) (F := emp)
    (by simp [arm64_norm]) (by simp [arm64_norm, hrun])
    (by simpa only [State.spAligned, arm64_norm] using hsp) rfl ?_ ?_ ?_ ?_ ?_
  · intro R hm
    simp only [MultiPlacedLib.withCodeLoaded, tierCMallocUnlockSpec, arm64_norm, h0, hcl,
      and_self, pure_true, emp_sepConj]
    exact Satisfies.of_entails hm (by sep_entail)
  · intro R sf hs hm
    exact False.elim (not_satisfies_false_sepConj hm)
  · intro R code sf hs hm
    exact False.elim (not_satisfies_false_sepConj hm)
  · intro sf hpcf hrunf hspf hcsf
    simp only [MultiPlacedLib.withCodeLoaded, tierCMallocUnlockSpec, sepConj_assoc]
    apply SepWP.pure_elim
    rintro ⟨hproc, hbrk, hmem, hphys, _⟩
    apply SepWP.done hpcf hrunf
    exact ⟨hspf, by simpa only [CalleeSavedPreserved, arm64_norm] using hcsf,
      hproc, hbrk, hmem, hphys, by sep_entail⟩
  · intro R sf hs hm
    exact False.elim (not_satisfies_false_sepConj hm)


@[simp, arm64_norm] theorem tierCFreePC24_rebase_fetch_0x2cc [RlpTierCHeapPlaced]
    (b : BitVec 64) (X : String → Option (State → State)) :
    (tierCFreePC24.rebase b X).fetch (b + 716#64) =
      some (.addSubImm .W64 .ADD .x0 .x21
        ((lo12Of tierCEnframeStoreAddrs.lock).truncate 12) false) := by
  exact fetch_rebase_addLo12_of_placeable (w := 0x910002a0#32) (r :=
    { off := 716, kind := .addLo12, sym := "__malloc_lock" }) tierCFreePlaceable24
    (by rfl_kernel) rfl (Or.inr (by rfl_kernel))
    (hookAtOff?_rebase_of_placeable (b := b) (X := X)
      tierCFree24_code_eq tierCFree24_tree_size tierCFreePlaceable24 (by decide))
    (by rfl_kernel) rfl
    (by simpa only [lock_address] using
      (blk_target_ext_zero (lib := tierCFreeLib24) (pl := tierCFreePl24)
        (r := { off := 716, kind := .addLo12, sym := "__malloc_lock" })
        (sym := "__malloc_lock") rfl (by rfl_kernel) rfl)) rfl rfl

/-- Actual zero-unmap-length slow-free return: argument saves, real stock
unlock call, zero-length test, original libc_free restores and RET. -/
theorem free_kept_tail [RlpTierCHeapPlaced]
    (s0 s : State) (w5 : BitVec 64) (Rest : SepProp)
    (hpc : s.pc = tierCFreePl24.base + 708#64) (hrun : s.status = .Running)
    (hsp : s.sp = s0.sp - 48#64) (hal : s.spAligned = true) (hal0 : s0.spAligned = true)
    (h1 : s.readReg64 .x1 = 0#64) (h21 : s.readReg64 .x21 = pageOf tierCEnframeStoreAddrs.lock)
    (hcs : CalleeSaved22_28 s0 s)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s.mem) :
    SepWP (tierCFreePC24.rebase tierCFreePl24.base (fun _ => none)) (s0.readReg64 .lr) s
      ((tierCEnframeStoreAddrs.lock ↦₃₂ 0#32) ∗ Rest ∗
        stackFrameAt (s0.sp - 48#64) 224 ∗ LibcFreeSpillSlots s0.sp s0 w5)
      (fun sf Q => sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧
        sf.physMemAvail = s.physMemAvail ∧ sf.mem = s.mem ∧ sf.brk = s.brk ∧
        MallocngProcPreserved s sf ∧
        (Q ⊢ (tierCEnframeStoreAddrs.lock ↦₃₂ 0#32) ∗ Rest ∗ stackFrame s0 272)) := by
  simp only [Reg.x1, Reg.x21] at h1 h21
  wp_steps 3
  refine SepWP.seq (heapVecU8_frame (free_unlock_call _ tierCEnframeStoreAddrs.lock
    (by simp [arm64_norm]) (by simp [arm64_norm, hrun])
    (by simpa only [State.spAligned, arm64_norm] using hal)
    (by simp [arm64_norm]) hcl) (F := Rest ∗
      stackFrameAt (s0.sp - 48#64) 224 ∗ LibcFreeSpillSlots s0.sp s0 w5)) ?_
  rintro su Q huPc huRun ⟨Qu, hu, hQ⟩
  rcases hu with ⟨hspu, hcsu, hprocu, hbrku, hmemu, hphysu, hQu⟩
  apply SepWP.weaken_pre (Entails.trans hQ (sepConj_mono_left hQu))
  have h19u : su.readReg64 .x19 = 0#64 := by
    rw [hcsu.1]
    simp [arm64_norm, h1]
  have hCsSu : CalleeSaved22_28 s0 su := calleeSaved22_28_trans hcs
    ⟨hcsu.2.2.2.1, hcsu.2.2.2.2.1, hcsu.2.2.2.2.2.1,
      hcsu.2.2.2.2.2.2.1, hcsu.2.2.2.2.2.2.2.1,
      hcsu.2.2.2.2.2.2.2.2.1, hcsu.2.2.2.2.2.2.2.2.2.1,
      hcsu.2.2.2.2.2.2.2.2.2.2.2⟩
  have h19u' : su.readReg64 (.gpr 19#5) = 0#64 := h19u
  wp_step
  apply SepWP.weaken_pre (P' := ((tierCEnframeStoreAddrs.lock ↦₃₂ 0#32) ∗ Rest) ∗
    stackFrameAt (s0.sp - 48#64) 224 ∗ LibcFreeSpillSlots s0.sp s0 w5) (by sep_entail)
  refine SepWP.mono (libcFree_epilogue_ok rfl s0.sp w5
    ((tierCEnframeStoreAddrs.lock ↦₃₂ 0#32) ∗ Rest) s0
    (su.setPC (tierCFreePl24.base + 640#64))
    (by rfl) (by exact huRun)
    (by simpa only [arm64_norm] using hspu.trans hsp) rfl hal0
    (by simpa only [CalleeSaved22_28, arm64_norm] using hCsSu)) ?_
  rintro sf Qf _ _ ⟨hQf, hphysf, hmemf, hbrkf, hprocf, hspf, hcsf⟩
  refine ⟨hspf, hcsf, hphysf.trans (by simpa only [arm64_norm] using hphysu),
    hmemf.trans (by simpa only [arm64_norm] using hmemu),
    hbrkf.trans (by simpa only [arm64_norm] using hbrku),
    MallocngProcPreserved.trans
      (by simpa only [MallocngProcPreserved, arm64_norm] using hprocu) hprocf, ?_⟩
  rw [stackFrameAt_eq_memRegion s0.sp 272] at hQf
  apply Entails.trans hQf
  sep_entail

end CaseStudies.AlloyRlp.Proofs.TierCFree
