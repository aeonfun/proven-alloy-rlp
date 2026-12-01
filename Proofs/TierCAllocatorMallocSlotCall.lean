module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorGroupMeta

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib ProofLib.ProgramReflection ProofLib.GenPlacedFetches
open VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 2000000
set_option Elab.async false

abbrev tierCSlotCallMpl [RlpTierCHeapPlaced] := nestedMpl

gen_block_fetches tierCSlotCall 27 alloyRlpTierCHeapMultiLib RlpTierCHeapPlaced 278 rebase rho sub [756 → 764]

@[simp, arm64_norm, wp_norm] theorem tierCSlotCall_target [RlpTierCHeapPlaced] :
    tierCSlotCallPl27.base + 764#64 +
      (tierCSlotCallPl27.ρ "alloc_slot [musl_heap]" - tierCSlotCallPl27.base - 764#64) = nestedMpl.base 26 := by
  have hl : lookupBlockSym "alloc_slot [musl_heap]" alloyRlpTierCHeapMultiLib.blocks = some (26, 0) := by decide
  have he : tierCSlotCallPl27.ρ "alloc_slot [musl_heap]" = nestedMpl.base 26 := by
    simp [tierCSlotCallPl27, MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, hl]
  rw [he]; bv_lin

/-- The actual slow malloc argument setup and BL into block26. Exact class,
request and return address, all saved ABI registers, memory and physical
capacity survive this real call prefix. -/
theorem tierCAllocatorVm_malloc_slot_call [RlpTierCHeapPlaced]
    (s0 : State) (sc req : Nat) (hsc : sc < 48)
    (hpc : s0.pc = tierCSlotCallPl27.base + 756#64) (hrun : s0.status = .Running)
    (h19 : s0.readReg64 .x19 = BitVec.ofNat 64 sc)
    (h20 : s0.readReg64 .x20 = BitVec.ofNat 64 req) :
    SepWP (tierCSlotCallPC27.rebase tierCSlotCallPl27.base (fun _ => none))
      (nestedMpl.base 26) s0 emp
      (sepPost (fun sf => sf.sp = s0.sp ∧ sf.brk = s0.brk ∧ sf.mem = s0.mem ∧
        sf.physMemAvail = s0.physMemAvail ∧ MallocngProcPreserved s0 sf ∧
        CalleeSavedPreserved s0 sf ∧ sf.readReg64 .x0 = BitVec.ofNat 64 sc ∧
        sf.readReg64 .x1 = BitVec.ofNat 64 req ∧
        sf.readReg64 .lr = tierCSlotCallPl27.base + 768#64) emp) := by
  have hSc : BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 sc)) = BitVec.ofNat 64 sc := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  wp_steps
  apply SepWP.done
  · rfl
  · exact hrun
  · refine ⟨⟨rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
      ?_, ?_, by simp only [arm64_norm], rfl⟩, Entails.refl _⟩
    · simp only [CalleeSavedPreserved, calleeSavedVRegs, arm64_norm]
    · simpa only [arm64_norm] using hSc

end CaseStudies.AlloyRlp.Proofs
