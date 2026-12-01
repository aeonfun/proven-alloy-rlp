module

public import CaseStudies.AlloyRlp.Proofs.NestedVecGrowth

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib ProofLib.ProgramReflection ProofLib.GenPlacedFetches
open VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

gen_block_fetches nested 40 alloyRlpTierCHeapMultiLib RlpTierCHeapPlaced 1 rebase rho sub [0 → 0]

@[simp, arm64_norm, wp_norm] theorem nestedOuterMalloc_tail [RlpTierCHeapPlaced] :
    nestedPl4.base + 24#64 +
      (nestedPl4.ρ "malloc" - nestedPl4.base - 24#64) = nestedMpl.base 22 := by
  have hl : lookupBlockSym "malloc" alloyRlpTierCHeapMultiLib.blocks = some (22, 0) := by decide
  have ha : nestedPl4.ρ "malloc" = nestedMpl.base 22 := by
    simp [nestedPl4, MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, hl]
  rw [ha]
  bv_arith

@[simp, arm64_norm, wp_norm] theorem nestedOuterRealloc_tail [RlpTierCHeapPlaced] :
    nestedPl5.base + 36#64 +
      (nestedPl5.ρ "realloc" - nestedPl5.base - 36#64) = nestedMpl.base 30 := by
  have hl : lookupBlockSym "realloc" alloyRlpTierCHeapMultiLib.blocks = some (30, 0) := by decide
  have ha : nestedPl5.ρ "realloc" = nestedMpl.base 30 := by
    simp [nestedPl5, MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, hl]
  rw [ha]
  bv_arith

/-- System's real alignment-eight allocation shim is a tail call into stock
musl malloc, not posix_memalign, for every nonzero byte request. -/
theorem nestedOuter_malloc_shim [RlpTierCHeapPlaced] (s0 : State) (request : Nat)
    (hpos : 8 ≤ request) (hb : request < 2^64)
    (hpc : s0.pc = nestedPl4.base) (hrun : s0.status = .Running)
    (hx0 : s0.readReg64 .x0 = BitVec.ofNat 64 request)
    (hx1 : s0.readReg64 .x1 = 8#64) :
    SepWP (nestedPC4.rebase nestedPl4.base (fun _ => none)) (nestedMpl.base 22) s0 emp
      (sepPost (fun sf =>
        sf.readReg64 .x0 = BitVec.ofNat 64 request ∧
        sf.readReg64 .lr = s0.readReg64 .lr ∧ sf.sp = s0.sp ∧
        CalleeSavedPreserved s0 sf ∧ MallocngProcPreserved s0 sf) emp) := by
  have hcompare : (BitVec.ofNat 64 request).ult 8#64 = false := by bv_arith
  simp only [Reg.x0, Reg.x1] at hx0 hx1
  unfold CalleeSavedPreserved MallocngProcPreserved
  wp_steps
  wp_done

/-- System's real alignment-eight reallocation shim uses stock musl realloc,
never the high-alignment realloc_fallback branch, for nonzero byte requests. -/
theorem nestedOuter_realloc_shim [RlpTierCHeapPlaced] (s0 : State)
    (data : BitVec 64) (oldCapacity request : Nat)
    (hpos : 8 ≤ request) (hb : request < 2^64)
    (hpc : s0.pc = nestedPl5.base) (hrun : s0.status = .Running)
    (hx0 : s0.readReg64 .x0 = data)
    (hx1 : s0.readReg64 .x1 = BitVec.ofNat 64 oldCapacity)
    (hx2 : s0.readReg64 .x2 = 8#64)
    (hx3 : s0.readReg64 .x3 = BitVec.ofNat 64 request) :
    SepWP (nestedPC5.rebase nestedPl5.base (fun _ => none)) (nestedMpl.base 30) s0 emp
      (sepPost (fun sf =>
        sf.readReg64 .x0 = data ∧ sf.readReg64 .x1 = BitVec.ofNat 64 request ∧
        sf.readReg64 .lr = s0.readReg64 .lr ∧ sf.sp = s0.sp ∧
        CalleeSavedPreserved s0 sf ∧ MallocngProcPreserved s0 sf) emp) := by
  have hcompare : (BitVec.ofNat 64 request).ult 8#64 = false := by bv_arith
  simp only [Reg.x0, Reg.x1, Reg.x2, Reg.x3] at hx0 hx1 hx2 hx3
  unfold CalleeSavedPreserved MallocngProcPreserved
  wp_steps
  wp_done


def nestedMarkerCharSyms := sym_chars_of% nestedProg40
theorem nestedMarkerSyms_eq : nestedLib40.text.symbols = toStringSymbols nestedMarkerCharSyms := rfl
theorem nestedMarkerSyms_fresh : allFreshCharSymbols nestedMarkerCharSyms = true := by decide
gen_placed_fnOffs nestedPC40 nestedLib40 nestedMarkerCharSyms nestedMarkerSyms_eq nestedMarkerSyms_fresh

/-- The actual Tier C compiler-marker RET, not an external hook. -/
theorem nestedOuter_alloc_marker_ok [RlpTierCHeapPlaced] :
    subroutine_ok (nestedPC40.rebase nestedPl40.base (fun _ => none)) nestedPl40.base
      (alloyRlpTierCHeapMultiLib.withCodeLoaded nestedMpl heapU8MarkerSpec) := by
  suffices ht : subroutine_ok (nestedPC40.rebase nestedPl40.base (fun _ => none))
    ((nestedPC40.rebase nestedPl40.base (fun _ => none)).fnAddr
      "__rustc::__rust_no_alloc_shim_is_unstable_v2")
      (alloyRlpTierCHeapMultiLib.withCodeLoaded nestedMpl heapU8MarkerSpec) by
    simpa only [Program.fnAddr_rebase, nestedPC40_fnOff_0x0, BitVec.add_zero] using ht
  wp_entry
  wp_steps
  wp_done

@[simp, arm64_norm, wp_norm] theorem nestedOuterMarker_call [RlpTierCHeapPlaced] :
    nestedPl46.base + 104#64 +
      (nestedPl46.ρ "__rustc::__rust_no_alloc_shim_is_unstable_v2" - nestedPl46.base - 104#64) = nestedPl40.base := by
  have hl : lookupBlockSym "__rustc::__rust_no_alloc_shim_is_unstable_v2"
      alloyRlpTierCHeapMultiLib.blocks = some (40, 0) := by decide
  have ha : nestedPl46.ρ "__rustc::__rust_no_alloc_shim_is_unstable_v2" = nestedPl40.base := by
    simp [nestedPl46, nestedPl40, MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, hl]
  rw [ha]
  bv_arith

@[simp, arm64_norm, wp_norm] theorem nestedOuterMalloc_call [RlpTierCHeapPlaced] :
    nestedPl46.base + 116#64 +
      (nestedPl46.ρ "__rustc::__rust_alloc" - nestedPl46.base - 116#64) = nestedPl4.base := by
  have hl : lookupBlockSym "__rustc::__rust_alloc"
      alloyRlpTierCHeapMultiLib.blocks = some (4, 0) := by decide
  have ha : nestedPl46.ρ "__rustc::__rust_alloc" = nestedPl4.base := by
    simp [nestedPl46, nestedPl4, MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, hl]
  rw [ha]
  bv_arith

/-- Execute the marker and real allocation request setup, preserving all
callee-saved state and process fields while requesting alignment eight. -/
theorem nestedOuter_finish_marker_request [RlpTierCHeapPlaced] (s0 : State) (request : Nat)
    (hpc : s0.pc = nestedPl46.base + 104#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem)
    (hx20 : s0.readReg64 .x20 = BitVec.ofNat 64 request)
    (hx21 : s0.readReg64 .x21 = 8#64) :
    SepWP (nestedPC46.rebase nestedPl46.base (fun _ => none)) nestedPl4.base s0 emp
      (sepPost (fun sf =>
        sf.readReg64 .x0 = BitVec.ofNat 64 request ∧ sf.readReg64 .x1 = 8#64 ∧
        sf.readReg64 .lr = nestedPl46.base + 120#64 ∧
        sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧ MallocngProcPreserved s0 sf) emp) := by
  simp only [Reg.x20, Reg.x21] at hx20 hx21
  wp_cut_codeLoaded
  wp_steps
  wp_call_block nestedOuter_alloc_marker_ok ()
  wp_steps
  unfold CalleeSavedPreserved MallocngProcPreserved
  wp_done

end CaseStudies.AlloyRlp.Proofs
