module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawMallocSmallReturn

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

@[simp, arm64_norm, wp_norm] theorem raw_malloc_slot_target [RlpRawPlaced] :
    rawPl27.base + 764#64 + (rawPl27.ρ "alloc_slot [musl_heap]" - rawPl27.base - 764#64) =
      rawMpl.base 26 := by
  have hl : lookupBlockSym "alloc_slot [musl_heap]" alloyRlpTierCHeapMultiLib.blocks = some (26, 0) := by decide
  have ha : rawPl27.ρ "alloc_slot [musl_heap]" = rawMpl.base 26 := by
    simp [rawPl27, MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, hl]
  rw [ha]
  bv_arith

/-- Actual alloc_slot argument preparation and BL, retaining every caller
save, physical budget, complete heap and selected-class property. -/
theorem raw_malloc_slot_request [RlpRawPlaced] (entry s : State) (req : BitVec 64) (sc : Nat)
    (hd : RawMallocSmallDispatch entry s req sc)
    (hpc : s.pc = rawPl27.base + 756#64) (hrun : s.status = .Running) :
    SepWP (rawPC27.rebase rawPl27.base (fun _ => none)) (rawMpl.base 26) s emp
      (sepPost (fun sf => RawMallocSmallDispatch entry sf req sc ∧
        sf.readReg32 .x0 = BitVec.ofNat 32 sc ∧ sf.readReg64 .x1 = req ∧
        sf.readReg64 .lr = rawPl27.base + 768#64 ∧ sf.mem = s.mem ∧
        CalleeSavedPreserved s sf) emp) := by
  have hx19 := hd.classReg
  have hx20 := hd.request
  wp_steps 3
  apply SepWP.done (by simp [arm64_norm]) (by simp [arm64_norm, hrun])
  refine ⟨⟨?_, by simp [arm64_norm], by simp [arm64_norm], by simp [arm64_norm], rfl, ?_⟩,
    Entails.refl _⟩
  · refine ⟨hd.sp, hd.brk, hd.perm, ?_, ?_, ?_, ?_, ?_, ?_,
      hd.classBound, hd.fits, hd.previous, hd.special, hd.specialCost, hd.loaded⟩
    · simpa [MallocngProcPreserved, arm64_norm] using hd.process
    · exact raw_malloc_enframe_preserved_step hd.high (by simp) (by simp) (by simp)
        (by simp [calleeSavedVRegs]) (by simp) rfl
    · simpa [arm64_norm] using hd.classReg
    · simpa [arm64_norm] using hd.request
    · simpa [arm64_norm] using hd.lock
    · simpa [arm64_norm] using hd.context
  · simp [CalleeSavedPreserved, calleeSavedVRegs, arm64_norm]

/-- Derive the real recursive-stack, depth, request and live-count guards
from the dispatch facts and original allocator count invariant. -/
theorem raw_malloc_slot_bounds [RlpRawPlaced] {entry s : State} {req : BitVec 64} {sc : Nat}
    {st : MallocngSt} {bud : MallocngBudget} {ivs : List (BitVec 64 × Nat)}
    (hd : RawMallocSmallDispatch entry s req sc) (hc : MallocngCountIvsWF bud ivs st) :
    0 + allocSlotDepthBound sc ≤ 6 ∧
    (allocSlotDepthBound sc + 1) * 96 + 224 ≤ 624 ∧
    totalLiveCount st ≤ bud.peakCount ∧
    (BitVec.ofNat 32 sc).toNat = sc ∧ req.toNat ≤ nominalSlotCap sc := by
  have hb := allocSlotDepthBound_le_three sc
  have hc0 := hc.1
  have hc1 := hc.2.1
  have hs := hd.classBound
  refine ⟨by omega, by omega, by omega, ?_, hd.fits⟩
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

end CaseStudies.AlloyRlp.Proofs.Raw
