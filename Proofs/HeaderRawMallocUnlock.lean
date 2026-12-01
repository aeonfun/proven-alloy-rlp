module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawMallocLargeGroup

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs
open ProofLib.ProgramReflection ProofLib.GenPlacedFetches

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

gen_block_fetches raw 39 alloyRlpTierCHeapMultiLib RlpRawPlaced 23 rebase rho sub [0 → 12]
def rawUnlockCharSyms := sym_chars_of% rawProg39
theorem rawUnlockSyms_eq : rawLib39.text.symbols = toStringSymbols rawUnlockCharSyms := rfl
theorem rawUnlockSyms_fresh : allFreshCharSymbols rawUnlockCharSyms = true := by decide
gen_placed_fnOffs rawPC39 rawLib39 rawUnlockCharSyms rawUnlockSyms_eq rawUnlockSyms_fresh

/-- Exact state change of the real unlocked-word fast return. -/
def rawUnlockZeroSpec (lock : BitVec 64) : Spec Unit where
  pre := fun _ s => ⌜s.readReg64 .x0 = lock⌝ ∗ (lock ↦₃₂ 0#32)
  post := fun _ s0 sf => ⌜sf =
    (((s0.writeReg64 .x3 lock).writeReg32 .x0 0#32).setPC (s0.readReg64 .lr))⌝ ∗
    (lock ↦₃₂ 0#32)

theorem raw_unlock_zero_ok [RlpRawPlaced] (lock : BitVec 64) :
    subroutine_ok (rawPC39.rebase rawPl39.base (fun _ => none)) rawPl39.base
      (alloyRlpTierCHeapMultiLib.withCodeLoaded rawMpl (rawUnlockZeroSpec lock)) := by
  suffices ht : subroutine_ok (rawPC39.rebase rawPl39.base (fun _ => none))
      ((rawPC39.rebase rawPl39.base (fun _ => none)).fnAddr "__unlock")
      (alloyRlpTierCHeapMultiLib.withCodeLoaded rawMpl (rawUnlockZeroSpec lock)) by
    simpa only [Program.fnAddr_rebase, rawPC39_fnOff_0x0, BitVec.add_zero] using ht
  wp_entry
  wp_steps
  wp_done

@[simp, arm64_norm, wp_norm] theorem raw_malloc_unlock_target [RlpRawPlaced] :
    rawPl27.base + 416#64 + (rawPl27.ρ "__unlock" - rawPl27.base - 416#64) =
      rawPl39.base := by
  have hl : lookupBlockSym "__unlock" alloyRlpTierCHeapMultiLib.blocks = some (39, 0) := by decide
  have ha : rawPl27.ρ "__unlock" = rawPl39.base := by
    simp [rawPl27, rawPl39, MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, hl]
  rw [ha]
  bv_arith

/-- The real malloc unlock BL and its zero-word callee through RET. Full
memory, physical budget, process, SP and callee registers are preserved. -/
theorem raw_malloc_unlock_zero [RlpRawPlaced] (s0 : State) (lock : BitVec 64)
    (hpc : s0.pc = rawPl27.base + 416#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx0 : s0.readReg64 .x0 = lock)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl s0.mem) :
    SepWP (rawPC27.rebase rawPl27.base (fun _ => none)) (rawPl27.base + 420#64) s0
      (lock ↦₃₂ 0#32)
      (sepPost (fun sf => sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧
        MallocngProcPreserved s0 sf ∧ sf.brk = s0.brk ∧ sf.mem = s0.mem ∧
        sf.physMemAvail = s0.physMemAvail ∧ physPlusRw sf = physPlusRw s0 ∧
        alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl sf.mem)
        (lock ↦₃₂ 0#32)) := by
  let sm := (s0.writeReg64 .lr (rawPl27.base + 420#64)).setPC rawPl39.base
  have hcall := MultiPlacedLib.subroutine_ok_of_block
    (by decide : 39 < alloyRlpTierCHeapMultiLib.blocks.length) (raw_unlock_zero_ok lock)
    (P := rawPC27.rebase rawPl27.base (fun _ => none))
    (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _) rfl
  wp_step
  change SepWP _ _ sm _ _
  refine SepWP.call_subroutine_frame hcall (x := ()) (F := emp) (ret_pc := rawPl27.base + 420#64)
    rfl (by simpa [sm, arm64_norm] using hrun)
    (by simpa [sm, State.spAligned, arm64_norm] using hsp)
    (by simp [sm, arm64_norm]) ?_ ?_ ?_ ?_ ?_
  · intro R hm
    simpa [MultiPlacedLib.withCodeLoaded, rawUnlockZeroSpec, sm, arm64_norm, hx0, hcl,
      sepConj_assoc] using hm
  · intro R sf hs hm
    simp [MultiPlacedLib.withCodeLoaded, rawUnlockZeroSpec] at hm
  · intro R code sf hs hm
    simp [MultiPlacedLib.withCodeLoaded, rawUnlockZeroSpec] at hm
  · intro sf hpcf hrunf _ _
    simp only [MultiPlacedLib.withCodeLoaded, rawUnlockZeroSpec, sepConj_emp]
    apply SepWP.pure_elim
    intro he
    apply SepWP.done hpcf hrunf
    subst sf
    simp [sm, arm64_norm, CalleeSavedPreserved, MallocngProcPreserved, physPlusRw, hcl]
    exact Entails.refl _
  · intro R sf hs hm
    simp [MultiPlacedLib.withCodeLoaded, rawUnlockZeroSpec] at hm

end CaseStudies.AlloyRlp.Proofs.Raw
