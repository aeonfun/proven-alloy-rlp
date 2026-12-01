module

public import CaseStudies.AlloyRlp.Proofs.HeapBytesPlaced

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib

set_option maxRecDepth 200000
set_option maxHeartbeats 8000000

abbrev heapBytesEvenTableSym := "bytes::bytes::PROMOTABLE_EVEN_VTABLE"
abbrev heapBytesStaticTableSym := "bytes:.rodata..Lanon.4"

/-- All library data apart from the two vtables actually used by this decoder. -/
def heapBytesOtherData (mpl : MultiPlacement) : SepProp :=
  sepAll ((alloyRlpHeapMultiLib.data.filter fun d =>
    !heapAllocatorSymbols.contains d.sym &&
      d.sym != heapBytesEvenTableSym && d.sym != heapBytesStaticTableSym).map fun d =>
      if d.readOnly then pointsToBytesRO (mpl.ρ d.sym) (alloyRlpHeapMultiLib.patchedData mpl d)
      else pointsToBytes (mpl.ρ d.sym) (alloyRlpHeapMultiLib.patchedData mpl d))

/-- Relocations in the even-promotable vtable name the real extracted blocks. -/
theorem heapBytes_evenTable_bytes (mpl : MultiPlacement) :
    alloyRlpHeapMultiLib.patchedData mpl (alloyRlpHeapData[12]'(by decide)) =
      unpack64 (mpl.base 33) ++ unpack64 (mpl.base 37) ++ unpack64 (mpl.base 36) ++
        unpack64 (mpl.base 31) ++ unpack64 (mpl.base 30) := by
  simp [MultiPlacedLib.patchedData, MultiPlacedLib.patchDataReloc,
    alloyRlpHeapData, alloyRlpHeapPlacedData12, MultiPlacedLib.resolve,
    alloyRlpHeapMultiLib, alloyRlpHeapBlocks, lookupBlockSym, lookupBlockSymAux, lookup, addSignedAddr,
    bytesLE, unpack64, List.range_succ]

theorem heapBytes_staticTable_bytes (mpl : MultiPlacement) :
    alloyRlpHeapMultiLib.patchedData mpl (alloyRlpHeapData[4]'(by decide)) =
      unpack64 (mpl.base 19) ++ unpack64 (mpl.base 23) ++ unpack64 (mpl.base 22) ++
        unpack64 (mpl.base 25) ++ unpack64 (mpl.base 17) := by
  simp [MultiPlacedLib.patchedData, MultiPlacedLib.patchDataReloc,
    alloyRlpHeapData, alloyRlpHeapPlacedData4, MultiPlacedLib.resolve,
    alloyRlpHeapMultiLib, alloyRlpHeapBlocks, lookupBlockSym, lookupBlockSymAux, lookup, addSignedAddr,
    bytesLE, unpack64, List.range_succ]

def heapBytesVtable (mpl : MultiPlacement) (sym : String) (clone intoVec intoMut unique drop : Nat) :
    SepProp :=
  pointsTo64RO (mpl.ρ sym) (mpl.base clone) ∗
    pointsTo64RO (mpl.ρ sym + 8#64) (mpl.base intoVec) ∗
    pointsTo64RO (mpl.ρ sym + 16#64) (mpl.base intoMut) ∗
    pointsTo64RO (mpl.ρ sym + 24#64) (mpl.base unique) ∗
    pointsTo64RO (mpl.ρ sym + 32#64) (mpl.base drop)

theorem heapBytes_evenTable_memory (mpl : MultiPlacement) :
    pointsToBytesRO (mpl.ρ heapBytesEvenTableSym)
      (alloyRlpHeapMultiLib.patchedData mpl (alloyRlpHeapData[12]'(by decide))) =
    heapBytesVtable mpl heapBytesEvenTableSym 33 37 36 31 30 := by
  rw [heapBytes_evenTable_bytes]
  simp only [pointsToBytesRO_append, List.length_append, unpack64_length,
    ← pointsTo64RO_eq_pointsToBytesRO, heapBytesVtable]
  simp only [Nat.reduceAdd, sepConj_assoc]

theorem heapBytes_staticTable_memory (mpl : MultiPlacement) :
    pointsToBytesRO (mpl.ρ heapBytesStaticTableSym)
      (alloyRlpHeapMultiLib.patchedData mpl (alloyRlpHeapData[4]'(by decide))) =
    heapBytesVtable mpl heapBytesStaticTableSym 19 23 22 25 17 := by
  rw [heapBytes_staticTable_bytes]
  simp only [pointsToBytesRO_append, List.length_append, unpack64_length,
    ← pointsTo64RO_eq_pointsToBytesRO, heapBytesVtable]
  simp only [Nat.reduceAdd, sepConj_assoc]

/-- Both actual dispatch slots are resources already present in the reviewed
library-data predicate; no additional read-only table premise is needed. -/
theorem heapBytes_data (mpl : MultiPlacement) :
    heapLibraryData mpl =
      heapBytesVtable mpl heapBytesEvenTableSym 33 37 36 31 30 ∗
        heapBytesVtable mpl heapBytesStaticTableSym 19 23 22 25 17 ∗ heapBytesOtherData mpl := by
  rw [← heapBytes_evenTable_memory, ← heapBytes_staticTable_memory]
  simp (config := { decide := true }) only [heapLibraryData, heapBytesOtherData,
    alloyRlpHeapMultiLib, alloyRlpHeapData, heapAllocatorSymbols,
    List.filter_cons, List.filter_nil, List.contains_cons, List.contains_nil,
    List.map_cons, List.map_nil, sepAll,
    heapBytesEvenTableSym, heapBytesStaticTableSym, ↓reduceIte]
  ac_rfl

end CaseStudies.AlloyRlp.Proofs
