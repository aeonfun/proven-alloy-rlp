module

public import CaseStudies.AlloyRlp.Proofs.HeapBytesPlaced
public import CaseStudies.AlloyRlp.Proofs.HeapModel

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng
open ProofLib.ProgramReflection ProofLib.GenPlacedFetches

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

gen_block_fetches heap 38 alloyRlpHeapMultiLib RlpHeapPlaced 63 rebase rho sub [0 → 248]
gen_block_fetches heap 39 alloyRlpHeapMultiLib RlpHeapPlaced 4 rebase rho sub [0 → 12]
gen_block_fetches heap 37 alloyRlpHeapMultiLib RlpHeapPlaced 28 rebase rho sub [0 → 108]
gen_block_fetches heap 60 alloyRlpHeapMultiLib RlpHeapPlaced 74 rebase rho sub [0 → 292]

def heapBytesVecFromSym :=
  "<bytes::bytes::Bytes as core::convert::From<alloc::vec::Vec<u8>>>::from"

def heapBytesVecFromCharSyms := sym_chars_of% heapProg38
theorem heapBytesVecFromSyms_eq :
    heapLib38.text.symbols = toStringSymbols heapBytesVecFromCharSyms := rfl
theorem heapBytesVecFromSyms_fresh : allFreshCharSymbols heapBytesVecFromCharSyms = true := by decide
gen_placed_fnOffs heapPC38 heapLib38 heapBytesVecFromCharSyms
  heapBytesVecFromSyms_eq heapBytesVecFromSyms_fresh

@[simp, arm64_norm, wp_norm] theorem heapBytes_even_table_address [RlpHeapPlaced] :
    heapPl38.ρ "bytes::bytes::PROMOTABLE_EVEN_VTABLE" =
      heapMpl.ρ "bytes::bytes::PROMOTABLE_EVEN_VTABLE" := by
  have h : lookupBlockSym "bytes::bytes::PROMOTABLE_EVEN_VTABLE"
      alloyRlpHeapMultiLib.blocks = none := by decide
  simp [heapPl38, MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, h]

/-- The exact nonempty Vec produced by the decoder has capacity = length.
For an even pointer, Bytes uses its promotable representation, without a
shared-header allocation. The owned payload is preserved in the caller's frame. -/
def heapBytesFromExactVecSpec (mpl : MultiPlacement) (src dst data n : BitVec 64) : Spec Unit where
  pre := fun _ s =>
    ⌜s.readReg64 .x0 = src ∧ s.readReg64 .x8 = dst ∧
      n ≠ 0#64 ∧ data.getLsbD 0 = false⌝ ∗
    (src ↦₆₄ n) ∗ ((src + 8#64) ↦₆₄ data) ∗ ((src + 16#64) ↦₆₄ n) ∗
    memRegion dst 32 ∗ memRegion (s.sp - 48#64) 48
  post := fun _ s0 sf =>
    ⌜MallocngProcPreserved s0 sf⌝ ∗
    (src ↦₆₄ n) ∗ ((src + 8#64) ↦₆₄ data) ∗ ((src + 16#64) ↦₆₄ n) ∗
    (dst ↦₆₄ mpl.ρ "bytes::bytes::PROMOTABLE_EVEN_VTABLE") ∗
    ((dst + 8#64) ↦₆₄ data) ∗ ((dst + 16#64) ↦₆₄ n) ∗
    ((dst + 24#64) ↦₆₄ (data ||| 1#64)) ∗ memRegion (s0.sp - 48#64) 48

theorem heapBytes_fromExactVec [RlpHeapPlaced] (src dst data n : BitVec 64) :
    subroutine_ok (heapPC38.rebase heapPl38.base (fun _ => none))
      ((heapPC38.rebase heapPl38.base (fun _ => none)).fnAddr
        heapBytesVecFromSym)
      (alloyRlpHeapMultiLib.withCodeLoaded heapMpl (heapBytesFromExactVecSpec heapMpl src dst data n)) := by
  unfold heapBytesVecFromSym
  wp_entry
  wp_conv_pre =>
    rw [memRegion_split dst 8 24 (by decide),
      memRegion_split (dst + 8#64) 8 16 (by decide),
      memRegion_split (dst + 8#64 + 8#64) 8 8 (by decide)]
  simp only [memRegion_eight, sepExists_sepConj_left, sepExists_sepConj_right]
  repeat' (apply SepWP.exists_elim; intro)
  wp_steps
  repeat' (wp_step; wp_steps)
  unfold MallocngProcPreserved
  rw [memRegion_split_sub s0.sp 48 8 40,
    memRegion_split_sub s0.sp 40 8 32, memRegion_split_sub s0.sp 32 8 24,
    memRegion_split_sub s0.sp 24 8 16, memRegion_split_sub s0.sp 16 8 8]
  wp_done

/-- Real musl memmove immediately returns when source = destination. It reads
no payload byte and needs no additional memory premise. -/
def heapBytesMemmoveSelfSpec : Spec (BitVec 64) where
  pre := fun data s => ⌜s.readReg64 .x0 = data ∧ s.readReg64 .x1 = data⌝
  post := fun data s0 sf => ⌜sf.readReg64 .x0 = data ∧ MallocngProcPreserved s0 sf⌝

def heapBytesMemmoveCharSyms := sym_chars_of% heapProg60
theorem heapBytesMemmoveSyms_eq :
    heapLib60.text.symbols = toStringSymbols heapBytesMemmoveCharSyms := rfl
theorem heapBytesMemmoveSyms_fresh : allFreshCharSymbols heapBytesMemmoveCharSyms = true := by decide
gen_placed_fnOffs heapPC60 heapLib60 heapBytesMemmoveCharSyms
  heapBytesMemmoveSyms_eq heapBytesMemmoveSyms_fresh

theorem heapBytes_memmoveSelf [RlpHeapPlaced] :
    subroutine_ok (heapPC60.rebase heapPl60.base (fun _ => none))
      ((heapPC60.rebase heapPl60.base (fun _ => none)).fnAddr "memmove")
      (alloyRlpHeapMultiLib.withCodeLoaded heapMpl heapBytesMemmoveSelfSpec) := by
  wp_entry
  unfold MallocngProcPreserved
  wp_steps
  wp_done

def heapBytesPromotableVecCharSyms := sym_chars_of% heapProg37
theorem heapBytesPromotableVecSyms_eq :
    heapLib37.text.symbols = toStringSymbols heapBytesPromotableVecCharSyms := rfl
theorem heapBytesPromotableVecSyms_fresh :
    allFreshCharSymbols heapBytesPromotableVecCharSyms = true := by decide
gen_placed_fnOffs heapPC37 heapLib37 heapBytesPromotableVecCharSyms
  heapBytesPromotableVecSyms_eq heapBytesPromotableVecSyms_fresh

@[simp, arm64_norm, wp_norm] theorem heapBytes_memmove_address [RlpHeapPlaced] :
    heapPl37.ρ "memmove" = heapPl60.base := by
  have h : lookupBlockSym "memmove" alloyRlpHeapMultiLib.blocks = some (60, 0) := by decide
  simp [heapPl37, heapPl60, MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, h]

@[simp, arm64_norm, wp_norm] theorem heapBytes_memmove_call [RlpHeapPlaced] :
    heapPl37.base + 84#64 + (heapPl60.base - heapPl37.base - 84#64) = heapPl60.base := by
  bv_lin

def heapBytesPromotableToVecSpec (dst data n : BitVec 64) : Spec Unit where
  pre := fun _ s =>
    ⌜s.readReg64 .x0 = data ||| 1#64 ∧ s.readReg64 .x1 = data ∧
      s.readReg64 .x2 = n ∧ s.readReg64 .x8 = dst ∧ data.getLsbD 0 = false⌝ ∗
    memRegion dst 24 ∗ memRegion (s.sp - 48#64) 48
  post := fun _ s0 sf =>
    ⌜MallocngProcPreserved s0 sf⌝ ∗
    (dst ↦₆₄ n) ∗ ((dst + 8#64) ↦₆₄ data) ∗ ((dst + 16#64) ↦₆₄ n) ∗
    memRegion (s0.sp - 48#64) 48

/-- The even-promotable vtable arm restores the original exact Vec. Its actual
memmove call has equal pointers and is proved above over real instructions. -/
theorem heapBytes_promotableToVec [RlpHeapPlaced] (dst data n : BitVec 64) :
    subroutine_ok (heapPC37.rebase heapPl37.base (fun _ => none))
      ((heapPC37.rebase heapPl37.base (fun _ => none)).fnAddr
        "bytes::bytes::promotable_even_to_vec")
      (alloyRlpHeapMultiLib.withCodeLoaded heapMpl (heapBytesPromotableToVecSpec dst data n)) := by
  wp_entry
  wp_cut_codeLoaded
  have htag : (data ||| 1#64).getLsbD 0 = true := by bv_bits
  have hmask : (data ||| 1#64) &&& 18446744073709551614#64 = data := by bv_bits
  wp_conv_pre =>
    rw [memRegion_split dst 8 16 (by decide),
      memRegion_split (dst + 8#64) 8 8 (by decide)]
  simp only [memRegion_eight, sepExists_sepConj_left, sepExists_sepConj_right]
  repeat' (apply SepWP.exists_elim; intro)
  wp_steps
  repeat' (wp_step; wp_steps)
  wp_call_block heapBytes_memmoveSelf data
  wp_steps
  repeat' (wp_step; wp_steps)
  unfold MallocngProcPreserved at *
  rw [memRegion_split_sub s0.sp 48 8 40,
    memRegion_split_sub s0.sp 40 8 32, memRegion_split_sub s0.sp 32 8 24,
    memRegion_split_sub s0.sp 24 8 16, memRegion_split_sub s0.sp 16 8 8]
  wp_done

def heapBytesIntoVecCharSyms := sym_chars_of% heapProg39
theorem heapBytesIntoVecSyms_eq :
    heapLib39.text.symbols = toStringSymbols heapBytesIntoVecCharSyms := rfl
theorem heapBytesIntoVecSyms_fresh : allFreshCharSymbols heapBytesIntoVecCharSyms = true := by decide
gen_placed_fnOffs heapPC39 heapLib39 heapBytesIntoVecCharSyms
  heapBytesIntoVecSyms_eq heapBytesIntoVecSyms_fresh

def heapBytesIntoVecSpec (src dst table data n : BitVec 64) (entry : BitVec 64) : Spec Unit where
  pre := fun _ s =>
    ⌜s.readReg64 .x0 = src ∧ s.readReg64 .x8 = dst ∧ data.getLsbD 0 = false⌝ ∗
    (src ↦₆₄ table) ∗ ((src + 8#64) ↦₆₄ data) ∗ ((src + 16#64) ↦₆₄ n) ∗
    ((src + 24#64) ↦₆₄ (data ||| 1#64)) ∗ pointsTo64RO (table + 8#64) entry ∗
    memRegion dst 24 ∗ memRegion (s.sp - 48#64) 48
  post := fun _ s0 sf =>
    ⌜MallocngProcPreserved s0 sf⌝ ∗
    (src ↦₆₄ table) ∗ ((src + 8#64) ↦₆₄ data) ∗ ((src + 16#64) ↦₆₄ n) ∗
    ((src + 24#64) ↦₆₄ (data ||| 1#64)) ∗ pointsTo64RO (table + 8#64) entry ∗
    (dst ↦₆₄ n) ∗ ((dst + 8#64) ↦₆₄ data) ∗ ((dst + 16#64) ↦₆₄ n) ∗
    memRegion (s0.sp - 48#64) 48

/-- The indirect dispatch loads the actual read-only vtable slot and branches
to its proved even-promotable implementation. It assumes no decoder or
conversion behavior, and the payload stays in the caller's separating frame. -/
theorem heapBytes_intoExactVec [RlpHeapPlaced] (src dst table data n : BitVec 64) :
    subroutine_ok (heapPC39.rebase heapPl39.base (fun _ => none))
      ((heapPC39.rebase heapPl39.base (fun _ => none)).fnAddr
        "<alloc::vec::Vec<u8> as core::convert::From<bytes::bytes::Bytes>>::from")
      (alloyRlpHeapMultiLib.withCodeLoaded heapMpl
        (heapBytesIntoVecSpec src dst table data n heapPl37.base)) := by
  wp_entry
  wp_cut_codeLoaded
  wp_steps
  repeat' (wp_step; wp_steps)
  have ht := heapBytes_promotableToVec dst data n
  wp_call_block ht ()
  unfold MallocngProcPreserved at *
  wp_done

end CaseStudies.AlloyRlp.Proofs
