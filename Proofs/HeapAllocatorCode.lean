module

public import CaseStudies.AlloyRlp.Spec.AllocatorLoading
public import CaseStudies.AlloyRlp.Proofs.HeapAllocatorPlacement

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj VerifiedLibraries

set_option maxHeartbeats 8000000

def heapAllocatorReloc (r : RelocEntry) : RelocEntry :=
  { r with sym := heapAllocatorSym r.sym }

def heapAllocatorLinkShape (b : CodeBlock) (off : Nat) : Bool × Bool × Bool :=
  (b.relaxableAt off, b.gotPairAt off, b.tlsieRelaxableAt off)

/-- Finite, kernel-decided evidence about the original templates. Besides
bytes and relocations, check every aligned link-shape query and exclude
local-symbol branch-to-branch candidates and undefined weak branches. -/
def heapAllocatorTextCheck (src dst : CodeBlock) : Bool :=
  decide (src.code = dst.code) &&
  decide (src.relocs.map heapAllocatorReloc = dst.relocs) &&
  decide (src.weakRefs = []) && decide (dst.weakRefs = []) &&
  src.relocs.all (fun r => decide (lookup r.sym src.symbols = none)) &&
  dst.relocs.all (fun r => decide (lookup r.sym dst.symbols = none)) &&
  (List.range (src.code.length / 4)).all (fun j =>
    decide (heapAllocatorLinkShape src (4 * j) =
      heapAllocatorLinkShape dst (4 * j)))

theorem heapAllocator_code_certificates :
    heapAllocatorBlocks.all (fun p => heapAllocatorTextCheck
      (mallocngLib.blockLib p.1).text (alloyRlpHeapMultiLib.blockLib p.2).text) = true := by
  decide

/-- A block-local stock placement, not an allocator environment transport.
Its nominal base is the matched block's address, not RLP block zero. -/
def heapAllocatorTextPlacement (dst : CodeBlock) (pl : Placement) : Placement :=
  { pl with ρ := fun s => dst.resolve pl (heapAllocatorSym s) }

theorem heapAllocator_relocAt {src dst : CodeBlock}
    (hr : src.relocs.map heapAllocatorReloc = dst.relocs) (off : Nat) :
    dst.relocAt? off = (src.relocAt? off).map heapAllocatorReloc := by
  simp only [CodeBlock.relocAt?, ← hr, List.find?_map, Function.comp_def,
    heapAllocatorReloc]

theorem heapAllocator_patchedWord {src dst : CodeBlock}
    (hc : heapAllocatorTextCheck src dst = true) (pl : Placement)
    (j : Nat) (hj : j < src.code.length / 4) :
    src.patchedWord (heapAllocatorTextPlacement dst pl) (4 * j) =
      dst.patchedWord pl (4 * j) := by
  simp only [heapAllocatorTextCheck, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true, List.mem_range] at hc
  rcases hc with ⟨⟨⟨⟨⟨⟨hcode, hrel⟩, hsw⟩, hdw⟩, hsn⟩, hdn⟩, hshape⟩
  have hw : ∀ off, src.wordAt off = dst.wordAt off := by
    intro off
    simp only [CodeBlock.wordAt, hcode]
  have hcur := hshape j hj
  have hprev := hshape (j - 1) (by omega)
  have hoff : 4 * j - 4 = 4 * (j - 1) := by omega
  have hsh0 := congrArg Prod.fst hcur
  have hsh1 := congrArg (fun p => p.2.1) hcur
  have hsh2 := congrArg (fun p => p.2.2) hcur
  have hpr0 := congrArg Prod.fst hprev
  have hpr1 := congrArg (fun p => p.2.1) hprev
  simp only [heapAllocatorLinkShape] at hsh0 hsh1 hsh2 hpr0 hpr1
  have hra := heapAllocator_relocAt hrel (4 * j)
  cases hr : src.relocAt? (4 * j) with
  | none =>
    rw [hr, Option.map_none] at hra
    simp only [CodeBlock.patchedWord, hr, hra, hw]
  | some r =>
    have hrs : r ∈ src.relocs := List.mem_of_find?_eq_some hr
    have hrd : heapAllocatorReloc r ∈ dst.relocs := by
      rw [← hrel]
      exact List.mem_map.mpr ⟨r, hrs, rfl⟩
    have htarget : src.target (heapAllocatorTextPlacement dst pl) r =
        dst.target pl (heapAllocatorReloc r) := by
      simp only [CodeBlock.target, CodeBlock.resolve, hsn r hrs,
        heapAllocatorTextPlacement, heapAllocatorReloc]
    have hbs : src.b2bNext? r = none := by
      simp [CodeBlock.b2bNext?, hsn r hrs]
    have hbd : dst.b2bNext? (heapAllocatorReloc r) = none := by
      simp [CodeBlock.b2bNext?, hdn _ hrd]
    simp only [heapAllocatorTextPlacement, heapAllocatorReloc] at htarget
    simp only [heapAllocatorReloc] at hbd
    rw [hr, Option.map_some] at hra
    simp only [CodeBlock.patchedWord, hr, hra, CodeBlock.relaxedAt,
      heapAllocatorTextPlacement, hw, hsh0, hsh1, hsh2, hoff, hpr0, hpr1,
      CodeBlock.undefWeakBranch, hsw, hdw, List.contains_nil, Bool.false_and,
      CodeBlock.relocTarget, hbs, heapAllocatorReloc]
    simp only [hbd, htarget, ite_self, Bool.false_eq_true, ↓reduceIte]

/-- Full relocated-byte equality for arbitrary bases, symbol addresses and
relax/b2b flags. No stock CodeLoaded, extra code, executable hook, or change to
the real extracted program is assumed. -/
theorem heapAllocator_patched {src dst : CodeBlock}
    (hc : heapAllocatorTextCheck src dst = true) (pl : Placement) :
    src.patched (heapAllocatorTextPlacement dst pl) = dst.patched pl := by
  have hl : src.code.length = dst.code.length := by
    have h := hc
    simp only [heapAllocatorTextCheck, Bool.and_eq_true, decide_eq_true_eq] at h
    exact congrArg List.length h.1.1.1.1.1.1
  unfold CodeBlock.patched
  rw [← hl]
  rw [List.flatMap_def, List.flatMap_def]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro j hj
  rw [heapAllocator_patchedWord hc pl j (List.mem_range.mp hj)]

theorem heapAllocator_blocks_patched (i k : Nat)
    (hik : (i, k) ∈ heapAllocatorBlocks) (pl : Placement) :
    (mallocngLib.blockLib i).text.patched
        (heapAllocatorTextPlacement (alloyRlpHeapMultiLib.blockLib k).text pl) =
      (alloyRlpHeapMultiLib.blockLib k).text.patched pl := by
  apply heapAllocator_patched
  exact List.all_eq_true.mp heapAllocator_code_certificates (i, k) hik

/-- The extracted memcpy includes one trailing padding word. All 99 stock
instructions, rather than just sampled bytes, are identical under every
placement. No claim is made that the padding is executable memcpy code. -/
theorem heapAllocator_memcpy_prefix (srcPl dstPl : Placement) :
    (mallocngLib.blockLib 20).text.patched srcPl =
      ((alloyRlpHeapMultiLib.blockLib 41).text.patched dstPl).take 396 := by
  change ((List.range 99).flatMap fun j =>
      bytesOfWordLE ((mallocngLib.blockLib 20).text.wordAt (4 * j))) =
    ((List.range 100).flatMap fun j =>
      bytesOfWordLE ((alloyRlpHeapMultiLib.blockLib 41).text.wordAt (4 * j))).take 396
  decide

def heapAllocatorBlockProgram (mpl : MultiPlacement) (i k : Nat) : Program :=
  (mallocngLib.blockLib i).program
    (heapAllocatorTextPlacement (alloyRlpHeapMultiLib.blockLib k).text
      (alloyRlpHeapMultiLib.blockPlacement mpl k))

theorem heapAllocator_block_bounds :
    heapAllocatorBlocks.all (fun p => decide
      (p.1 < mallocngLib.blocks.length ∧ p.2 < alloyRlpHeapMultiLib.blocks.length)) = true := by
  decide

/-- Actual loaded-code transport for each exact-length block, with no memory
overlay. In particular, the block-zero nominal-base obstruction is not hidden
inside a false full-library loading hypothesis. -/
theorem heapAllocator_block_codeLoaded {mpl : MultiPlacement} {m : Memory}
    (hh : alloyRlpHeapMultiLib.CodeLoaded mpl m) (i k : Nat)
    (hik : (i, k) ∈ heapAllocatorBlocks) :
    (heapAllocatorBlockProgram mpl i k).CodeLoaded m := by
  have hk := List.all_eq_true.mp heapAllocator_block_bounds (i, k) hik
  have hkb : k < alloyRlpHeapMultiLib.blocks.length := (of_decide_eq_true hk).2
  exact (hh k hkb).of_base_code rfl
    (heapAllocator_blocks_patched i k hik (alloyRlpHeapMultiLib.blockPlacement mpl k))

theorem heapAllocator_codeLoaded_prefix {P Q : Program} {m : Memory}
    (hq : Q.CodeLoaded m) (hb : P.base = Q.base) (n : Nat)
    (hc : P.code = Q.code.take n) : P.CodeLoaded m := by
  refine Program.CodeLoaded.intro (hb ▸ hq.aligned) ?_ ?_
  · rw [hb, hc, List.length_take]
    have hn := hq.no_wrap
    omega
  · intro j hj
    have hjq : j < Q.code.length := by rw [hc, List.length_take] at hj; omega
    have he : P.code[j] = Q.code[j]'hjq := by simp only [hc, List.getElem_take]
    rw [hb, he]
    exact ⟨hq.byte_eq j hjq, hq.perm_eq j hjq, hq.isLazyFree_eq j hjq⟩

theorem heapAllocator_memcpy_codeLoaded {mpl : MultiPlacement} {m : Memory}
    (hh : alloyRlpHeapMultiLib.CodeLoaded mpl m) :
    (heapAllocatorBlockProgram mpl 20 41).CodeLoaded m := by
  apply heapAllocator_codeLoaded_prefix (P := heapAllocatorBlockProgram mpl 20 41)
    (hh 41 (by decide)) rfl 396
  exact heapAllocator_memcpy_prefix _ _

def heapAllocatorHeapIndices : List Nat := heapAllocatorBlocks.map Prod.snd ++ [41]

/-- Closure of direct call/jump relocation targets, not a whole-execution
reachability claim. The discarded calloc/allzerop/memset blocks are not needed
by any such branch in the retained allocator code. -/
def heapAllocatorBranchesClosed (lib : MultiPlacedLib) (indices : List Nat) : Bool :=
  indices.all fun i => (lib.blockLib i).text.relocs.all fun r =>
    if r.kind == .call26 || r.kind == .jump26 then
      match lookupBlockSym r.sym lib.blocks with
      | some (j, _) => indices.contains j
      | none => false
    else true

theorem heapAllocator_stock_branches_closed :
    heapAllocatorBranchesClosed mallocngLib heapAllocatorStockIndices = true := by decide

theorem heapAllocator_heap_branches_closed :
    heapAllocatorBranchesClosed alloyRlpHeapMultiLib heapAllocatorHeapIndices = true := by decide

end CaseStudies.AlloyRlp.Proofs
