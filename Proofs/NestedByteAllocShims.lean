module

public import CaseStudies.AlloyRlp.Proofs.NestedByteFinishGrow

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng
open ProofLib.ProgramReflection ProofLib.GenPlacedFetches

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

@[simp, arm64_norm, wp_norm] theorem nestedByteMalloc_tail [RlpTierCHeapPlaced] :
    nestedBytePl4.base + 24#64 +
      (nestedBytePl4.ρ "malloc" - nestedBytePl4.base - 24#64) = nestedMpl.base 22 := by
  have hl : lookupBlockSym "malloc" alloyRlpTierCHeapMultiLib.blocks = some (22, 0) := by decide
  have ha : nestedBytePl4.ρ "malloc" = nestedMpl.base 22 := by
    simp [nestedBytePl4, MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, hl]
  rw [ha]
  bv_arith

@[simp, arm64_norm, wp_norm] theorem nestedByteRealloc_tail [RlpTierCHeapPlaced] :
    nestedBytePl5.base + 36#64 +
      (nestedBytePl5.ρ "realloc" - nestedBytePl5.base - 36#64) = nestedMpl.base 30 := by
  have hl : lookupBlockSym "realloc" alloyRlpTierCHeapMultiLib.blocks = some (30, 0) := by decide
  have ha : nestedBytePl5.ρ "realloc" = nestedMpl.base 30 := by
    simp [nestedBytePl5, MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, hl]
  rw [ha]
  bv_arith

/-- System's real alignment-one allocation shim is a tail call into stock
musl malloc, not posix_memalign, for every nonzero byte request. -/
theorem nestedByte_malloc_shim [RlpTierCHeapPlaced] (s0 : State) (request : Nat)
    (hpos : 0 < request) (hb : request < 2^64)
    (hpc : s0.pc = nestedBytePl4.base) (hrun : s0.status = .Running)
    (hx0 : s0.readReg64 .x0 = BitVec.ofNat 64 request)
    (hx1 : s0.readReg64 .x1 = 1#64) :
    SepWP (nestedBytePC4.rebase nestedBytePl4.base (fun _ => none)) (nestedMpl.base 22) s0 emp
      (sepPost (fun sf =>
        sf.readReg64 .x0 = BitVec.ofNat 64 request ∧
        sf.readReg64 .lr = s0.readReg64 .lr ∧ sf.sp = s0.sp ∧
        CalleeSavedPreserved s0 sf ∧ MallocngProcPreserved s0 sf) emp) := by
  have hcompare : (BitVec.ofNat 64 request).ult 1#64 = false := by bv_arith
  simp only [Reg.x0, Reg.x1] at hx0 hx1
  unfold CalleeSavedPreserved MallocngProcPreserved
  wp_steps
  wp_done

/-- System's real alignment-one reallocation shim uses stock musl realloc,
never the high-alignment realloc_fallback branch, for nonzero byte requests. -/
theorem nestedByte_realloc_shim [RlpTierCHeapPlaced] (s0 : State)
    (data : BitVec 64) (oldCapacity request : Nat)
    (hpos : 0 < request) (hb : request < 2^64)
    (hpc : s0.pc = nestedBytePl5.base) (hrun : s0.status = .Running)
    (hx0 : s0.readReg64 .x0 = data)
    (hx1 : s0.readReg64 .x1 = BitVec.ofNat 64 oldCapacity)
    (hx2 : s0.readReg64 .x2 = 1#64)
    (hx3 : s0.readReg64 .x3 = BitVec.ofNat 64 request) :
    SepWP (nestedBytePC5.rebase nestedBytePl5.base (fun _ => none)) (nestedMpl.base 30) s0 emp
      (sepPost (fun sf =>
        sf.readReg64 .x0 = data ∧ sf.readReg64 .x1 = BitVec.ofNat 64 request ∧
        sf.readReg64 .lr = s0.readReg64 .lr ∧ sf.sp = s0.sp ∧
        CalleeSavedPreserved s0 sf ∧ MallocngProcPreserved s0 sf) emp) := by
  have hcompare : (BitVec.ofNat 64 request).ult 1#64 = false := by bv_arith
  simp only [Reg.x0, Reg.x1, Reg.x2, Reg.x3] at hx0 hx1 hx2 hx3
  unfold CalleeSavedPreserved MallocngProcPreserved
  wp_steps
  wp_done

def nestedByteMarkerSpec : Spec Unit where
  pre := fun _ _ => emp
  post := fun _ s0 sf => ⌜sf = s0.setPC (s0.readReg64 .lr)⌝

def nestedByteMarkerCharSyms := sym_chars_of% heapProg63
theorem nestedByteMarkerSyms_eq : heapLib63.text.symbols = toStringSymbols nestedByteMarkerCharSyms := rfl
theorem nestedByteMarkerSyms_fresh : allFreshCharSymbols nestedByteMarkerCharSyms = true := by decide
gen_placed_fnOffs nestedBytePC40 heapLib63 nestedByteMarkerCharSyms nestedByteMarkerSyms_eq nestedByteMarkerSyms_fresh

@[simp, arm64_norm, wp_norm] theorem nestedByteMarker_call [RlpTierCHeapPlaced] :
    nestedBytePl42.base + 84#64 +
      (nestedBytePl42.ρ "__rustc::__rust_no_alloc_shim_is_unstable_v2" -
        nestedBytePl42.base - 84#64) = nestedBytePl40.base := by
  have hl : lookupBlockSym "__rustc::__rust_no_alloc_shim_is_unstable_v2"
      alloyRlpTierCHeapMultiLib.blocks = some (40, 0) := by decide
  have ha : nestedBytePl42.ρ "__rustc::__rust_no_alloc_shim_is_unstable_v2" = nestedBytePl40.base := by
    simp [nestedBytePl42, MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, hl, nestedBytePl40]
  rw [ha]
  bv_arith

theorem nestedByte_alloc_marker_ok [RlpTierCHeapPlaced] :
    subroutine_ok (nestedBytePC40.rebase nestedBytePl40.base (fun _ => none)) nestedBytePl40.base
      (alloyRlpTierCHeapMultiLib.withCodeLoaded nestedMpl nestedByteMarkerSpec) := by
  suffices ht : subroutine_ok (nestedBytePC40.rebase nestedBytePl40.base (fun _ => none))
    ((nestedBytePC40.rebase nestedBytePl40.base (fun _ => none)).fnAddr
      "__rustc::__rust_no_alloc_shim_is_unstable_v2")
      (alloyRlpTierCHeapMultiLib.withCodeLoaded nestedMpl nestedByteMarkerSpec) by
    simpa only [Program.fnAddr_rebase, nestedBytePC40_fnOff_0x0, BitVec.add_zero] using ht
  wp_entry
  wp_steps
  wp_done

/-- Execute the real BL/RET marker pair and continue to the actual allocation
shim. The marker's proved contract, not an assumed external function, is
composed using the library's existing frozen-code facts. -/
theorem nestedByte_finish_marker_request [RlpTierCHeapPlaced] (s0 : State) (capacity : Nat)
    (hpc : s0.pc = nestedBytePl42.base + 84#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem)
    (hx19 : s0.readReg64 .x19 = BitVec.ofNat 64 capacity) :
    SepWP (nestedBytePC42.rebase nestedBytePl42.base (fun _ => none)) nestedBytePl4.base s0 emp
      (sepPost (fun sf =>
        sf.readReg64 .x0 = BitVec.ofNat 64 capacity ∧ sf.readReg64 .x1 = 1#64 ∧
        sf.readReg64 .lr = nestedBytePl42.base + 100#64 ∧
        sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧ MallocngProcPreserved s0 sf) emp) := by
  simp only [Reg.x19] at hx19
  wp_cut_codeLoaded
  wp_steps
  wp_call_block nestedByte_alloc_marker_ok ()
  wp_steps
  unfold CalleeSavedPreserved MallocngProcPreserved
  wp_done

end CaseStudies.AlloyRlp.Proofs
