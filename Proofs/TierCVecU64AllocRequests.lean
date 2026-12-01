module

public import CaseStudies.AlloyRlp.Proofs.TierCVecU64Growth
public import CaseStudies.AlloyRlp.Proofs.NestedVecAllocRequests

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

@[simp, arm64_norm, wp_norm] theorem tierCU64Marker_call [RlpTierCHeapPlaced] :
    nestedPl8.base + 116#64 +
      (nestedPl8.ρ "__rustc::__rust_no_alloc_shim_is_unstable_v2" -
        nestedPl8.base - 116#64) = nestedPl40.base := by
  have hl : lookupBlockSym "__rustc::__rust_no_alloc_shim_is_unstable_v2"
      alloyRlpTierCHeapMultiLib.blocks = some (40, 0) := by decide
  have ha : nestedPl8.ρ "__rustc::__rust_no_alloc_shim_is_unstable_v2" = nestedPl40.base := by
    simp [nestedPl8, MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, hl, nestedPl40]
  rw [ha]
  bv_arith

@[simp, arm64_norm, wp_norm] theorem tierCU64Finish_malloc_call [RlpTierCHeapPlaced] :
    nestedPl8.base + 196#64 +
      (nestedPl8.ρ "malloc" - nestedPl8.base - 196#64) = nestedMpl.base 22 := by
  have hl : lookupBlockSym "malloc" alloyRlpTierCHeapMultiLib.blocks = some (22, 0) := by decide
  have ha : nestedPl8.ρ "malloc" = nestedMpl.base 22 := by
    simp [nestedPl8, MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, hl]
  rw [ha]
  bv_arith

/-- The real compiler marker executes before the alignment-eight malloc
request. The actual alignment comparison excludes posix_memalign. -/
theorem tierCVecU64_finish_marker_request [RlpTierCHeapPlaced] (s0 : State)
    (request : Nat) (hreq : 8 ≤ request) (hbound : request < 2^64)
    (hpc : s0.pc = nestedPl8.base + 116#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem)
    (hx20 : s0.readReg64 .x20 = BitVec.ofNat 64 request)
    (hx21 : s0.readReg64 .x21 = 8#64) :
    SepWP (nestedPC8.rebase nestedPl8.base (fun _ => none)) (nestedMpl.base 22) s0 emp
      (sepPost (fun sf =>
        sf.readReg64 .x0 = BitVec.ofNat 64 request ∧
        sf.readReg64 .lr = nestedPl8.base + 200#64 ∧ sf.sp = s0.sp ∧
        CalleeSavedPreserved s0 sf ∧ MallocngProcPreserved s0 sf) emp) := by
  have hguard : (8#64).ule (BitVec.ofNat 64 request) = true := by bv_arith
  simp only [Reg.x20, Reg.x21] at hx20 hx21
  wp_cut_codeLoaded
  wp_steps
  wp_call_block nestedOuter_alloc_marker_ok ()
  wp_steps
  unfold CalleeSavedPreserved MallocngProcPreserved
  wp_done

end CaseStudies.AlloyRlp.Proofs
