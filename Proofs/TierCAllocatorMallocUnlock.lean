module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorMallocEnframeFinish

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib ProofLib.ProgramReflection ProofLib.GenPlacedFetches
open VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 2000000
set_option Elab.async false

abbrev tierCMallocUnlockMpl [RlpTierCHeapPlaced] := nestedMpl

gen_block_fetches tierCMallocUnlock 39 alloyRlpTierCHeapMultiLib RlpTierCHeapPlaced 23 rebase rho sub [0 → 88]
gen_block_fetches tierCMallocUnlock 27 alloyRlpTierCHeapMultiLib RlpTierCHeapPlaced 278 rebase rho sub [416 → 416]

def tierCMallocUnlockCharSyms := sym_chars_of% tierCMallocUnlockProg39
theorem tierCMallocUnlockSyms_eq :
    tierCMallocUnlockLib39.text.symbols = toStringSymbols tierCMallocUnlockCharSyms := rfl
theorem tierCMallocUnlockSyms_fresh :
    allFreshCharSymbols tierCMallocUnlockCharSyms = true := by decide
gen_placed_fnOffs tierCMallocUnlockPC39 tierCMallocUnlockLib39 tierCMallocUnlockCharSyms
  tierCMallocUnlockSyms_eq tierCMallocUnlockSyms_fresh

def tierCMallocUnlockSpec (p : BitVec 64) (w : BitVec 32) : Spec Unit where
  pre := fun _ s0 =>
    ⌜s0.readReg64 .x0 = p ∧ w.toNat < 2^31⌝ ∗ (p ↦₃₂ w)
  post := fun _ s0 sf =>
    ⌜MallocngProcPreserved s0 sf ∧ sf.brk = s0.brk ∧ sf.mem = s0.mem ∧
      sf.physMemAvail = s0.physMemAvail ∧ sf.readReg64 .x0 = w.zeroExtend 64⌝ ∗
    (p ↦₃₂ w)

/-- The real fast path of the extracted `__unlock(p)`: an uncontended
(non-negative) lock word is only read. The post state keeps the exact same
memory and physical resources, and returns the loaded word in `x0`. -/
theorem tierCAllocatorVm_malloc_unlock_ok [RlpTierCHeapPlaced] (p : BitVec 64) (w : BitVec 32)
    (hw : w.toNat < 2^31) :
    subroutine_ok (tierCMallocUnlockPC39.rebase tierCMallocUnlockPl39.base (fun _ => none)) tierCMallocUnlockPl39.base
      (alloyRlpTierCHeapMultiLib.withCodeLoaded nestedMpl
        (tierCMallocUnlockSpec p w)) := by
  suffices ht : subroutine_ok (tierCMallocUnlockPC39.rebase tierCMallocUnlockPl39.base (fun _ => none))
      ((tierCMallocUnlockPC39.rebase tierCMallocUnlockPl39.base (fun _ => none)).fnAddr "__unlock")
      (alloyRlpTierCHeapMultiLib.withCodeLoaded nestedMpl
        (tierCMallocUnlockSpec p w)) by
    simpa only [Program.fnAddr_rebase, tierCMallocUnlockPC39_fnOff_0x0, BitVec.add_zero] using ht
  simp only [tierCMallocUnlockSpec]
  wp_entry
  subst p
  have hbit : (w.getLsbD 31) = false := by
    have : w.toNat < 2^31 := hw
    bv_bits
  wp_steps
  wp_done


@[simp, arm64_norm, wp_norm] theorem tierCMallocUnlock_target [RlpTierCHeapPlaced] :
    tierCMallocUnlockPl27.base + 416#64 +
      (tierCMallocUnlockPl27.ρ "__unlock" - tierCMallocUnlockPl27.base - 416#64) =
      tierCMallocUnlockPl39.base := by
  have hl : lookupBlockSym "__unlock" alloyRlpTierCHeapMultiLib.blocks = some (39, 0) := by decide
  have he : tierCMallocUnlockPl27.ρ "__unlock" = tierCMallocUnlockPl39.base := by
    simp [tierCMallocUnlockPl27, tierCMallocUnlockPl39, MultiPlacedLib.blockPlacement,
      MultiPlacedLib.resolve, hl]
  rw [he]; bv_arith

/-- The real common-join BL and uncontended release leaf preserve the exact
memory and physical reserve, along with every callee-saved register. -/
theorem tierCAllocatorVm_malloc_unlock_call [RlpTierCHeapPlaced]
    (s0 : State) (lk : BitVec 64)
    (hpc : s0.pc = tierCMallocUnlockPl27.base + 416#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (h0 : s0.readReg64 .x0 = lk)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem) :
    SepWP (tierCMallocUnlockPC27.rebase tierCMallocUnlockPl27.base (fun _ => none))
      (tierCMallocUnlockPl27.base + 420#64) s0 (lk ↦₃₂ 0#32)
      (fun sf Q => sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧
        MallocngProcPreserved s0 sf ∧ sf.brk = s0.brk ∧ sf.mem = s0.mem ∧
        sf.physMemAvail = s0.physMemAvail ∧ (Q ⊢ lk ↦₃₂ 0#32)) := by
  have hcall := MultiPlacedLib.subroutine_ok_of_block
    (P := tierCMallocUnlockPC27.rebase tierCMallocUnlockPl27.base (fun _ => none))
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

end CaseStudies.AlloyRlp.Proofs
