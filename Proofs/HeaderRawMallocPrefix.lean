module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawMetaInvoke

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs
open ProofLib.ProgramReflection ProofLib.GenPlacedFetches

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

gen_block_fetches raw 27 alloyRlpTierCHeapMultiLib RlpRawPlaced 278 rebase rho sub
  [0 → 1108]

/-- Every register actually saved by the real malloc prologue. The final
unused stack word is kept separately rather than assigned a fabricated save. -/
def rawMallocSavedRegs (sp : BitVec 64) (entry : State) : SepProp :=
  (sp ↦₆₄ entry.readReg64 .fp) ∗ ((sp + 8#64) ↦₆₄ entry.readReg64 .lr) ∗
  ((sp + 16#64) ↦₆₄ entry.readReg64 .x19) ∗ ((sp + 24#64) ↦₆₄ entry.readReg64 .x20) ∗
  ((sp + 32#64) ↦₆₄ entry.readReg64 .x21) ∗ ((sp + 40#64) ↦₆₄ entry.readReg64 .x22) ∗
  ((sp + 48#64) ↦₆₄ entry.readReg64 .x23) ∗ ((sp + 56#64) ↦₆₄ entry.readReg64 .x24) ∗
  ((sp + 64#64) ↦₆₄ entry.readReg64 .x25)

@[simp, arm64_norm, wp_norm] theorem raw_malloc_mmap_target [RlpRawPlaced] :
    rawPl27.base + 508#64 + (rawPl27.ρ "__mmap" - rawPl27.base - 508#64) =
      rawPl33.base := by
  have hl : lookupBlockSym "__mmap" alloyRlpTierCHeapMultiLib.blocks = some (33, 0) := by decide
  have ha : rawPl27.ρ "__mmap" = rawPl33.base := by
    simp [rawPl27, rawPl33, MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, hl]
  rw [ha]
  bv_arith

/-- Actual malloc entry through the large-allocation branch and mmap BL.
Both request tests, the complete prologue and every mmap argument are proved
from the incoming request; no successful allocation or callee is assumed. -/
theorem raw_malloc_large_request [RlpRawPlaced] (s0 : State) (req : BitVec 64)
    (hlarge : 131051 < req.toNat) (hmax : req.toNat ≤ MallocngMaxAllocSize)
    (hx0 : s0.readReg64 .x0 = req)
    (hpc : s0.pc = rawPl27.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl s0.mem) :
    SepWP (rawPC27.rebase rawPl27.base (fun _ => none)) rawPl33.base s0
      (stackFrame s0 80)
      (sepPost (fun sf => sf.sp = s0.sp - 80#64 ∧
        sf.readReg64 .fp = s0.sp - 80#64 ∧ sf.readReg64 .x20 = req ∧
        sf.readReg64 .x21 = req + 20#64 ∧
        sf.readReg64 .x0 = 0#64 ∧ sf.readReg64 .x1 = req + 20#64 ∧
        sf.readReg64 .x2 = 3#64 ∧ sf.readReg64 .x3 = 0x22#64 ∧
        sf.readReg32 .x4 = BitVec.allOnes 32 ∧ sf.readReg64 .x5 = 0#64 ∧
        sf.readReg64 .lr = rawPl27.base + 512#64 ∧
        sf.readReg64 .x26 = s0.readReg64 .x26 ∧
        sf.readReg64 .x27 = s0.readReg64 .x27 ∧
        sf.readReg64 .x28 = s0.readReg64 .x28 ∧ calleeSavedVRegs sf = calleeSavedVRegs s0 ∧
        MallocngProcPreserved s0 sf ∧ sf.brk = s0.brk ∧
        sf.mem.perm = s0.mem.perm ∧ sf.physMemAvail = s0.physMemAvail ∧
        physPlusRw sf = physPlusRw s0 ∧
        alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl sf.mem)
        (rawMallocSavedRegs (s0.sp - 80#64) s0 ∗ memRegion (s0.sp - 8#64) 8)) := by
  unfold stackFrame
  rw [show (80 : Nat) = 8 * 10 by rfl, memRegion_cells _ 10 (by decide)]
  cells_unfold
  apply SepWP.exists_elim; intro v80
  apply SepWP.exists_elim; intro v72
  apply SepWP.exists_elim; intro v64
  apply SepWP.exists_elim; intro v56
  apply SepWP.exists_elim; intro v48
  apply SepWP.exists_elim; intro v40
  apply SepWP.exists_elim; intro v32
  apply SepWP.exists_elim; intro v24
  apply SepWP.exists_elim; intro v16
  apply SepWP.exists_elim; intro v8
  wp_stp64_cl m1 hm1 hcl hcl1
  iterate 4 wp_step
  wp_step
  wp_if hover
  · exfalso
    change (0x7fffffffffffeffe#64).ult req = true at hover
    rw [BitVec.ult_iff_toNat_lt, BitVec.toNat_ofNat] at hover
    unfold MallocngMaxAllocSize at hmax
    omega
  wp_stp64_cl m2 hm2 hcl1 hcl2
  wp_step; wp_step
  wp_stp64_cl m3 hm3 hcl2 hcl3
  wp_step; wp_step
  wp_stp64_cl m4 hm4 hcl3 hcl4
  wp_str64_cl m5 hm5 hcl4 hcl5
  wp_step
  wp_if hbig
  · iterate 8 wp_step
    have hperm := hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1)))
    have hrw := rwBytes_congr (fun a => congrFun hperm a)
    apply SepWP.done (by simp [arm64_norm]) (by simp [arm64_norm, hrun])
    constructor
    · simp [arm64_norm, hperm, physPlusRw, hrw, MallocngProcPreserved, hcl5]
    · unfold rawMallocSavedRegs
      rw [memRegion_eight]
      rw [sepExists_sepConj_right]
      apply Entails.sepExists_right v8
      simp only [arm64_norm]
      sep_entail
  · exfalso
    apply hbig
    rw [BitVec.ult_iff_toNat_lt, BitVec.toNat_ofNat]
    exact hlarge

end CaseStudies.AlloyRlp.Proofs.Raw
