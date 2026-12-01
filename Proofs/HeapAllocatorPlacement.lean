module

public import CaseStudies.AlloyRlp.Spec.HeapContracts
public import ProofLib.Invariant
public import ProofLib.Placed.Fetch

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj VerifiedLibraries VerifiedLibraries.Mallocng

/- The two libraries number their blocks differently. In particular, the
reviewed heap address map records the RLP block-zero address, whereas stock
mallocng records the errno-location block-zero address. This is a bridge
obligation, not permission to strengthen the reviewed precondition. -/

theorem heap_codeLoaded_base_byte {mpl : MultiPlacement} {m : Memory}
    (h : alloyRlpHeapMultiLib.CodeLoaded mpl m) :
    m.read8 (mpl.base 0) = 0x0b#8 := by
  have h0 := h 0 (by decide)
  have hpos : 0 < (alloyRlpHeapMultiLib.blockProgram mpl 0).code.length := by
    change 0 < ((alloyRlpHeapMultiLib.blockLib 0).text.patched
      (alloyRlpHeapMultiLib.blockPlacement mpl 0)).length
    rw [CodeBlock.length_patched]
    decide
  have hb := h0.byte_eq 0 hpos
  have hw : (alloyRlpHeapMultiLib.blockLib 0).text.patchedWord
      (alloyRlpHeapMultiLib.blockPlacement mpl 0) 0 = 0xf940040b#32 :=
    (CodeBlock.patchedWord_of_relocAt_none (by decide)).trans (by decide)
  have ht := CodeBlock.take4_drop_patched
    (blk := (alloyRlpHeapMultiLib.blockLib 0).text)
    (pl := alloyRlpHeapMultiLib.blockPlacement mpl 0) (off := 0) (by decide) (by decide)
  rw [hw] at ht
  have hg := congrArg (fun xs => xs[0]?) ht
  have hc : (alloyRlpHeapMultiLib.blockProgram mpl 0).code[0]'hpos = 0x0b#8 := by
    have hg' : (alloyRlpHeapMultiLib.blockProgram mpl 0).code[0]? =
        (bytesOfWordLE 0xf940040b#32)[0]? := by
      simpa [MultiPlacedLib.blockProgram, PlacedLib.program] using hg
    rw [show (bytesOfWordLE 0xf940040b#32)[0]? = some 0x0b#8 by decide,
      List.getElem?_eq_getElem hpos] at hg'
    exact Option.some.inj hg'
  rw [hc] at hb
  simpa only [MultiPlacedLib.blockProgram, PlacedLib.program,
    MultiPlacedLib.blockPlacement, BitVec.add_zero] using hb

theorem heap_mallocng_codeLoaded_base_byte {mpl : MultiPlacement} {m : Memory}
    (h : mallocngLib.CodeLoaded mpl m) :
    m.read8 (mpl.base 0) = 0x40#8 := by
  have h0 := h 0 (by decide)
  have hpos : 0 < (mallocngLib.blockProgram mpl 0).code.length := by
    change 0 < ((mallocngLib.blockLib 0).text.patched
      (mallocngLib.blockPlacement mpl 0)).length
    rw [CodeBlock.length_patched]
    decide
  have hb := h0.byte_eq 0 hpos
  have hw : (mallocngLib.blockLib 0).text.patchedWord
      (mallocngLib.blockPlacement mpl 0) 0 = 0xd53bd040#32 :=
    (CodeBlock.patchedWord_of_relocAt_none (by decide)).trans (by decide)
  have ht := CodeBlock.take4_drop_patched
    (blk := (mallocngLib.blockLib 0).text)
    (pl := mallocngLib.blockPlacement mpl 0) (off := 0) (by decide) (by decide)
  rw [hw] at ht
  have hg := congrArg (fun xs => xs[0]?) ht
  have hc : (mallocngLib.blockProgram mpl 0).code[0]'hpos = 0x40#8 := by
    have hg' : (mallocngLib.blockProgram mpl 0).code[0]? =
        (bytesOfWordLE 0xd53bd040#32)[0]? := by
      simpa [MultiPlacedLib.blockProgram, PlacedLib.program] using hg
    rw [show (bytesOfWordLE 0xd53bd040#32)[0]? = some 0x40#8 by decide,
      List.getElem?_eq_getElem hpos] at hg'
    exact Option.some.inj hg'
  rw [hc] at hb
  simpa only [MultiPlacedLib.blockProgram, PlacedLib.program,
    MultiPlacedLib.blockPlacement, BitVec.add_zero] using hb

/-- Even remapping the other 23 allocator blocks cannot leave block zero at
the RLP block-zero address. No placement or satisfiability hypothesis is
needed for this byte-level obstruction. -/
theorem heap_mallocng_codeLoaded_base_ne {mpl alloc : MultiPlacement} {m : Memory}
    (hh : alloyRlpHeapMultiLib.CodeLoaded mpl m)
    (ha : mallocngLib.CodeLoaded alloc m) :
    alloc.base 0 ≠ mpl.base 0 := by
  intro heq
  have hh0 := heap_codeLoaded_base_byte hh
  have ha0 := heap_mallocng_codeLoaded_base_byte ha
  rw [heq, hh0] at ha0
  contradiction

/-- Consequently, direct application of the public allocator contracts with
exactly the reviewed address-map value cannot supply their CodeLoaded premise.
This rules out that bridge, not the reviewed export theorem itself. -/
theorem heap_mallocng_codeLoaded_not_of_addrs_eq {mpl alloc : MultiPlacement} {m : Memory}
    (hh : alloyRlpHeapMultiLib.CodeLoaded mpl m)
    (ha : mallocngAddrsOfPlacement alloc = heapMallocngAddrs mpl) :
    ¬ mallocngLib.CodeLoaded alloc m := by
  intro hc
  apply heap_mallocng_codeLoaded_base_ne hh hc
  exact congrArg MallocngAddrs.base ha

end CaseStudies.AlloyRlp.Proofs
