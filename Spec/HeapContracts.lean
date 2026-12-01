module

public import CaseStudies.AlloyRlp.Spec.Heap
public import CaseStudies.AlloyRlp.Generated.AlloyRlpHeapPlacedObj
public import VerifiedLibraries.Mallocng.Spec.Top

@[expose] public section
namespace CaseStudies.AlloyRlp
open Arm64 VerifiedLibraries.Mallocng

/-- DRAFT: resources for a call on an initialized single-threaded stock musl
heap, possibly containing other live allocations. The caller keeps their
allocation tokens in its separating frame. No allocator function is hooked.
J must be the interface supplied by the existing stock mallocng theorem. -/
structure HeapContext where
  iface : MallocngIface
  γ : GhostName
  tp : BitVec 64
  brkStart : BitVec 64
  budget : MallocngBudget
  dynamicIvs : List (BitVec 64 × Nat)
  /-- A finite cover of initially mapped non-heap memory, including code, input,
  output, stack and TLS. This grants no write permission to those mappings. -/
  staticIvs : List (BitVec 64 × Nat)

/-- Same symbols as the stock library, with the exporter's local-name suffixes. -/
def heapMallocngAddrs (mpl : Obj.MultiPlacement) : MallocngAddrs :=
  { mallocngAddrsOfPlacement mpl with
    debruijnFree := mpl.ρ "debruijn32.4681 [musl_heap]"
    medCntTab := mpl.ρ "med_cnt_tab [musl_heap]"
    smallCntTab := mpl.ρ "small_cnt_tab [musl_heap]"
    debruijnAlloc := mpl.ρ "debruijn32.5048 [musl_heap]" }

/-- These objects are already owned by MallocngEnv, including the allocator's
read-only tables. Requiring dataInit for them again would make the precondition
unsatisfiable and incorrectly require a fresh heap on every call. -/
def heapAllocatorSymbols : List String :=
  ["__malloc_context", "__malloc_size_classes", "debruijn32.4681 [musl_heap]",
   "med_cnt_tab [musl_heap]", "small_cnt_tab [musl_heap]", "debruijn32.5048 [musl_heap]",
   "__libc", "__malloc_lock", "__malloc_replaced", "__aligned_alloc_replaced"]

def heapLibraryData (mpl : Obj.MultiPlacement) : SepProp :=
  Obj.sepAll ((alloyRlpHeapMultiLib.data.filter fun d =>
    !heapAllocatorSymbols.contains d.sym).map fun d =>
      if d.readOnly then pointsToBytesRO (mpl.ρ d.sym) (alloyRlpHeapMultiLib.patchedData mpl d)
      else pointsToBytes (mpl.ρ d.sym) (alloyRlpHeapMultiLib.patchedData mpl d))

/-- Conservative draft bounds, not wire-format restrictions. Vec growth can
temporarily retain old and new buffers, and Bytes can own a shared header.
The largest request covers 8-byte elements and geometric spare capacity.
Normal returns bound the live and peak budget fields. Terminal OOM also
bounds a budget snapshot of the actual allocator heap at the failing entry;
that snapshot does not record historical peaks along the execution. -/
def heapMaxRequest (inputLength : Nat) : Nat := 16 * inputLength + 128
def heapPeakCost (h : HeapContext) (n : Nat) : Nat :=
  max h.budget.peakCost (h.budget.liveCost + 4 * max (heapMaxRequest n) MallocngMinBlockCost)
def heapPeakCount (h : HeapContext) : Nat := max h.budget.peakCount (h.budget.liveCount + 4)
def heapStepReserve (h : HeapContext) (n : Nat) : Nat :=
  MallocngStepBound (heapMaxRequest n) (heapPeakCount h)
def heapMappedReserve (h : HeapContext) (n : Nat) : Nat :=
  MallocngBaseOverhead + MallocngLinearFactor * heapPeakCost h n + heapStepReserve h n

/-- Explicit resource domain. Covers all input byte sequences whose
actual machine resources fit. It never assumes successful decoding/allocation.
Both physical memory and a worst-case free VA gap are accounted for. -/
def HeapResourcesFit (h : HeapContext) (n : Nat) (s : State) : Prop :=
  heapMaxRequest n ≤ MallocngMaxAllocSize ∧
  heapMappedReserve h n + heapStepReserve h n ≤ s.physMemAvail ∧
  (∀ a : BitVec 64, (s.mem.perm a).mapped = true →
    MallocngInIntervals (h.staticIvs ++ h.dynamicIvs) a) ∧
  (∀ iv ∈ h.staticIvs, iv.1.toNat + iv.2 ≤ 2^48) ∧
  0x10000 + (h.staticIvs.map Prod.snd).sum + heapMappedReserve h n +
    (h.staticIvs.length + 80 + 2 * heapPeakCount h) *
      (heapStepReserve h n + 4096) + heapStepReserve h n ≤ 2^48

/-- Historical peaks may increase even on malformed input, but no partially
decoded vector or Bytes metadata remains live. Only the returned buffer is
added to liveCount/liveCost; existing caller allocations are never freed. -/
def HeapBudgetPost (h : HeapContext) (n request : Nat) (after : MallocngBudget) : Prop :=
  after.liveCount = h.budget.liveCount + (if request = 0 then 0 else 1) ∧
  after.liveCost = h.budget.liveCost + (if request = 0 then 0 else max request MallocngMinBlockCost) ∧
  h.budget.peakCount ≤ after.peakCount ∧ after.peakCount ≤ heapPeakCount h ∧
  h.budget.peakCost ≤ after.peakCost ∧ after.peakCost ≤ heapPeakCost h n

def heapScratchBytes : Nat := 8192

/-- Exact 40-byte record and transferable mallocng ownership, including every
spare byte. Empty successful vectors have their typed dangling sentinel and
no allocation token; errors have zero pointer/length/capacity/consumed.
Allocator-chosen capacity/address are existential, not a spec of Rust layout. -/
def heapOutput (h : HeapContext) (out data : BitVec 64) (width capacity : Nat)
    (result : HeapResult) : SepProp :=
  pointsToBytes out ((heapRecord data.toNat capacity result).map UInt8.toBitVec) ∗
  if result.error ≠ 0 then
    ⌜data = 0#64 ∧ capacity = 0⌝
  else
    ⌜result.payload.length = width * result.length ∧ result.length ≤ capacity ∧
      data ≠ 0#64 ∧ data.toNat % width = 0 ∧
      data.toNat + width * capacity ≤ 2^64 ∧
      (result.length = 0 ↔ capacity = 0) ∧
      (capacity = 0 → data = BitVec.ofNat 64 width)⌝ ∗
    if capacity = 0 then emp
    else h.iface.Block h.γ data (width * capacity) ∗
      pointsToBytes data (result.payload.map UInt8.toBitVec) ∗
      memRegion (data + BitVec.ofNat 64 result.payload.length)
        (width * capacity - result.payload.length)

/-- The actual allocator entry address record. Its nominal base is the
carried mallocng block 42; all static-data addresses are unchanged. -/
def heapEntryMallocngAddrs (mpl : Obj.MultiPlacement) : MallocngAddrs :=
  { heapMallocngAddrs mpl with base := mpl.base 42 }

/-- Budget snapshot at the failing allocator entry. The same existential
budget indexes the heap in sc.mem and supplies the OOM call's peak counter;
its peakCost field is bounded by the export's resource envelope. With the
concrete allocator invariant this bounds current live allocations and retained
mappings. The no-orphan relation connects those mappings to s0.mem. There is
no budget-transition history or bound on earlier, already released peaks. -/
def HeapAllocatorBudgetAtEntry (mpl : Obj.MultiPlacement) (h : HeapContext)
    (n peak : Nat) (s0 sc : State)
    (initialIvs : List (BitVec 64 × Nat) := h.dynamicIvs) : Prop :=
  ∃ (budget : MallocngBudget) (ivs : List (BitVec 64 × Nat)),
    budget.peakCount = peak ∧ budget.peakCost ≤ heapPeakCost h n ∧
    sc.mem ⊨ MallocngEnv h.iface h.γ (heapEntryMallocngAddrs mpl)
      h.tp h.brkStart budget ivs sc ∧
    MallocngNoOrphanMappings initialIvs ivs s0.mem sc.mem

/-- Terminal physical/VA OOM at a reachable allocator entry, with a bounded
budget snapshot of that entry's heap and a no-orphan mapping relation from
export entry. The snapshot constrains retained allocations and mappings, not
historical peaks throughout the prefix. The per-call MallocngOomCond retains
realloc's alignment allowance. -/
def HeapAllocatorTerminalOom (mpl : Obj.MultiPlacement) (h : HeapContext)
    (n : Nat) (s0 sf : State)
    (initialIvs : List (BitVec 64 × Nat) := h.dynamicIvs) : Prop :=
  ∃ (sc : State) (request peak : Nat),
    Steps (alloyRlpHeapMultiLib.blockProgram mpl 0) s0 sc ∧
    sc.status = .Running ∧
    ((sc.pc = mpl.base 44 ∧ request = (sc.readReg64 .x0).toNat) ∨
      (sc.pc = mpl.base 52 ∧
        request = (sc.readReg64 .x1).toNat + MaxAlignedAllocAlign)) ∧
    request ≤ heapMaxRequest n + MaxAlignedAllocAlign ∧
    peak ≤ heapPeakCount h ∧
    MallocngOomCond Syscall.standard request peak sc sf ∧
    HeapAllocatorBudgetAtEntry mpl h n peak s0 sc initialIvs

/-- DRAFT total-correctness contract. Input is read-only; writes are confined
to the record, explicit stack scratch and initialized allocator-owned memory
(plus OS mappings obtained by stock mallocng). No arbitrary writable frame,
external semantic hooks, instruction overrides, or panic assumptions.
The postcondition recovers the heap invariant, live-block accounting, library
data and no-orphan-mapping condition, so repeated calls compose. -/
def heapCallSpec (mpl : Obj.MultiPlacement) (h : HeapContext)
    (args : CallMemory → List (Reg × BitVec 64)) (bytes initial : List UInt8)
    (width : Nat) (result : HeapResult) : Spec CallMemory where
  pre := fun m s =>
    ⌜(∀ rv ∈ args m, s.readReg64 rv.1 = rv.2) ∧
      s.sp = m.sp ∧ heapScratchBytes ≤ m.sp.toNat ∧
      m.input ≠ 0#64 ∧ m.output ≠ 0#64 ∧
      bytes.length < 2^63 ∧ initial.length = 40 ∧
      m.input.toNat + bytes.length ≤ 2^64 ∧ m.output.toNat + 40 ≤ 2^64 ∧
      m.output.toNat % 8 = 0 ∧
      HeapResourcesFit h bytes.length s⌝ ∗
    inputBytes m.input bytes ∗ pointsToBytes m.output (initial.map UInt8.toBitVec) ∗
    memRegion (m.sp - BitVec.ofNat 64 heapScratchBytes) heapScratchBytes ∗
    heapLibraryData mpl ∗
    MallocngEnv h.iface h.γ (heapMallocngAddrs mpl) h.tp h.brkStart h.budget h.dynamicIvs s
  post := fun m s0 sf =>
    ∃∗ data : BitVec 64, ∃∗ capacity : Nat, ∃∗ budget : MallocngBudget,
    ⌜sf.readReg64 .x0 = BitVec.ofNat 64 result.error ∧
      width * capacity ≤ heapMaxRequest bytes.length ∧
      HeapBudgetPost h bytes.length (width * capacity) budget ∧
      MallocngProcPreserved s0 sf⌝ ∗
    inputBytes m.input bytes ∗ heapOutput h m.output data width capacity result ∗
    memRegion (m.sp - BitVec.ofNat 64 heapScratchBytes) heapScratchBytes ∗
    heapLibraryData mpl ∗
    MallocngPostEnv h.iface h.γ (heapMallocngAddrs mpl) h.tp h.brkStart budget h.dynamicIvs s0 sf
  onOom := fun _ s0 sf => ⌜HeapAllocatorTerminalOom mpl h bytes.length s0 sf⌝

end CaseStudies.AlloyRlp
