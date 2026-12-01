module

public import CaseStudies.AlloyRlp.Proofs.HeapVecU8FinishGrow

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng
open ProofLib.ProgramReflection ProofLib.GenPlacedFetches

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

@[simp, arm64_norm, wp_norm] theorem heapU8Malloc_tail [RlpHeapPlaced] :
    heapPl3.base + 24#64 +
      (heapPl3.ρ "malloc" - heapPl3.base - 24#64) = heapMpl.base 44 := by
  have hl : lookupBlockSym "malloc" alloyRlpHeapMultiLib.blocks = some (44, 0) := by decide
  have ha : heapPl3.ρ "malloc" = heapMpl.base 44 := by
    simp [heapPl3, MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, hl]
  rw [ha]
  bv_arith

@[simp, arm64_norm, wp_norm] theorem heapU8Realloc_tail [RlpHeapPlaced] :
    heapPl5.base + 36#64 +
      (heapPl5.ρ "realloc" - heapPl5.base - 36#64) = heapMpl.base 52 := by
  have hl : lookupBlockSym "realloc" alloyRlpHeapMultiLib.blocks = some (52, 0) := by decide
  have ha : heapPl5.ρ "realloc" = heapMpl.base 52 := by
    simp [heapPl5, MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, hl]
  rw [ha]
  bv_arith

/-- System's real alignment-one allocation shim is a tail call into stock
musl malloc, not posix_memalign, for every nonzero byte request. -/
theorem heapVecU8_malloc_shim [RlpHeapPlaced] (s0 : State) (request : Nat)
    (hpos : 0 < request) (hb : request < 2^64)
    (hpc : s0.pc = heapPl3.base) (hrun : s0.status = .Running)
    (hx0 : s0.readReg64 .x0 = BitVec.ofNat 64 request)
    (hx1 : s0.readReg64 .x1 = 1#64) :
    SepWP (heapPC3.rebase heapPl3.base (fun _ => none)) (heapMpl.base 44) s0 emp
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
theorem heapVecU8_realloc_shim [RlpHeapPlaced] (s0 : State)
    (data : BitVec 64) (oldCapacity request : Nat)
    (hpos : 0 < request) (hb : request < 2^64)
    (hpc : s0.pc = heapPl5.base) (hrun : s0.status = .Running)
    (hx0 : s0.readReg64 .x0 = data)
    (hx1 : s0.readReg64 .x1 = BitVec.ofNat 64 oldCapacity)
    (hx2 : s0.readReg64 .x2 = 1#64)
    (hx3 : s0.readReg64 .x3 = BitVec.ofNat 64 request) :
    SepWP (heapPC5.rebase heapPl5.base (fun _ => none)) (heapMpl.base 52) s0 emp
      (sepPost (fun sf =>
        sf.readReg64 .x0 = data ∧ sf.readReg64 .x1 = BitVec.ofNat 64 request ∧
        sf.readReg64 .lr = s0.readReg64 .lr ∧ sf.sp = s0.sp ∧
        CalleeSavedPreserved s0 sf ∧ MallocngProcPreserved s0 sf) emp) := by
  have hcompare : (BitVec.ofNat 64 request).ult 1#64 = false := by bv_arith
  simp only [Reg.x0, Reg.x1, Reg.x2, Reg.x3] at hx0 hx1 hx2 hx3
  unfold CalleeSavedPreserved MallocngProcPreserved
  wp_steps
  wp_done

def heapU8MarkerSpec : Spec Unit where
  pre := fun _ _ => emp
  post := fun _ s0 sf => ⌜sf = s0.setPC (s0.readReg64 .lr)⌝

def heapU8MarkerCharSyms := sym_chars_of% heapProg63
theorem heapU8MarkerSyms_eq : heapLib63.text.symbols = toStringSymbols heapU8MarkerCharSyms := rfl
theorem heapU8MarkerSyms_fresh : allFreshCharSymbols heapU8MarkerCharSyms = true := by decide
gen_placed_fnOffs heapPC63 heapLib63 heapU8MarkerCharSyms heapU8MarkerSyms_eq heapU8MarkerSyms_fresh

@[simp, arm64_norm, wp_norm] theorem heapU8Marker_call [RlpHeapPlaced] :
    heapPl66.base + 84#64 +
      (heapPl66.ρ "__rustc::__rust_no_alloc_shim_is_unstable_v2" -
        heapPl66.base - 84#64) = heapPl63.base := by
  have hl : lookupBlockSym "__rustc::__rust_no_alloc_shim_is_unstable_v2"
      alloyRlpHeapMultiLib.blocks = some (63, 0) := by decide
  have ha : heapPl66.ρ "__rustc::__rust_no_alloc_shim_is_unstable_v2" = heapPl63.base := by
    simp [heapPl66, MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, hl, heapPl63]
  rw [ha]
  bv_arith

theorem heapVecU8_alloc_marker_ok [RlpHeapPlaced] :
    subroutine_ok (heapPC63.rebase heapPl63.base (fun _ => none)) heapPl63.base
      (alloyRlpHeapMultiLib.withCodeLoaded heapMpl heapU8MarkerSpec) := by
  suffices ht : subroutine_ok (heapPC63.rebase heapPl63.base (fun _ => none))
    ((heapPC63.rebase heapPl63.base (fun _ => none)).fnAddr
      "__rustc::__rust_no_alloc_shim_is_unstable_v2")
      (alloyRlpHeapMultiLib.withCodeLoaded heapMpl heapU8MarkerSpec) by
    simpa only [Program.fnAddr_rebase, heapPC63_fnOff_0x0, BitVec.add_zero] using ht
  wp_entry
  wp_steps
  wp_done

/-- Execute the real BL/RET marker pair and continue to the actual allocation
shim. The marker's proved contract, not an assumed external function, is
composed using the library's existing frozen-code facts. -/
theorem heapVecU8_finish_marker_request [RlpHeapPlaced] (s0 : State) (capacity : Nat)
    (hpc : s0.pc = heapPl66.base + 84#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hcl : alloyRlpHeapMultiLib.CodeLoaded heapMpl s0.mem)
    (hx19 : s0.readReg64 .x19 = BitVec.ofNat 64 capacity) :
    SepWP (heapPC66.rebase heapPl66.base (fun _ => none)) heapPl3.base s0 emp
      (sepPost (fun sf =>
        sf.readReg64 .x0 = BitVec.ofNat 64 capacity ∧ sf.readReg64 .x1 = 1#64 ∧
        sf.readReg64 .lr = heapPl66.base + 100#64 ∧
        sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧ MallocngProcPreserved s0 sf) emp) := by
  simp only [Reg.x19] at hx19
  wp_cut_codeLoaded
  wp_steps
  wp_call_block heapVecU8_alloc_marker_ok ()
  wp_steps
  unfold CalleeSavedPreserved MallocngProcPreserved
  wp_done

end CaseStudies.AlloyRlp.Proofs
