module

public import CaseStudies.AlloyRlp.Spec.TierCHeap
public import CaseStudies.AlloyRlp.Spec.HeapContracts
public import CaseStudies.AlloyRlp.Generated.AlloyRlpTierCHeapPlacedObj

@[expose] public section
namespace CaseStudies.AlloyRlp
open Arm64 VerifiedLibraries.Mallocng

/-! Reviewed placement-generic total-return contracts. The exact public targets
are in Spec/TierCHeapTarget.lean. Stock mallocng
resources follow Tier B, but nested lists need a variable live-block bound.
No allocator hooks, semantic overrides, success assumptions or fresh-heap
requirement. Existing caller allocations stay in the separating frame.

Default indices count borrowed descriptor/payload bytes plus any append allocation.
The word encoder instead supplies independent limits for its two malloc calls.
Resource predicates constrain available memory, independently of wire-format behavior. -/
def tierCMaxRequest (n : Nat) : Nat := 64 * n + 256
/-- Each additional live child needs at least two encoded bytes (one list
header and one integer); empty children allocate nothing. Borrowed nested
encoding descriptors cost 16 bytes each. Eight further blocks cover outer
arrays, their old/new growth buffers, and other wrapper temporaries. -/
def tierCAddedCount (n : Nat) : Nat := n / 2 + 8
/-- Sum of requests, not a maximum request charged once per child. -/
def tierCAddedCost (n : Nat) : Nat :=
  tierCAddedCount n * MallocngMinBlockCost + tierCMaxRequest n
def tierCPeakCount (h : HeapContext) (n : Nat) : Nat :=
  max h.budget.peakCount (h.budget.liveCount + tierCAddedCount n)
def tierCPeakCost (h : HeapContext) (n : Nat) : Nat :=
  max h.budget.peakCost
    (h.budget.liveCost + tierCAddedCost n)
def tierCStepReserve (h : HeapContext) (n : Nat) : Nat :=
  MallocngStepBound (tierCMaxRequest n) (tierCPeakCount h n)
def tierCMappedReserve (h : HeapContext) (n : Nat) : Nat :=
  MallocngBaseOverhead + MallocngLinearFactor * tierCPeakCost h n + tierCStepReserve h n

/-- Worst-case gap/physical accounting still uses the unchanged coarse stock
allocator interface. With zero entry budget and no static intervals:
 n bytes       physical bytes        VA bytes
 1 KiB          1,744,015,360           41,802,305,536
64 KiB        103,683,297,280       11,393,412,272,128
 1 MiB      1,657,043,783,680    2,359,277,340,233,728
Thus 1 MiB of worst-case tiny nested children still does NOT fit 251 GiB or
the 48-bit gap bound. The 64 KiB-per-block charge and count-times-step VA
argument remain conservative domain limitations, not actual memory use.
Testing/TierCHeapReview checks these exact expressions, not estimates. -/
def tierCVirtualReserve (h : HeapContext) (n : Nat) : Nat :=
  0x10000 + (h.staticIvs.map Prod.snd).sum + tierCMappedReserve h n +
    (h.staticIvs.length + 80 + 2 * tierCPeakCount h n) *
      (tierCStepReserve h n + 4096) + tierCStepReserve h n

def TierCHeapResourcesFit (h : HeapContext) (n : Nat) (s : State) : Prop :=
  tierCMaxRequest n ≤ MallocngMaxAllocSize ∧
  tierCMappedReserve h n + tierCStepReserve h n ≤ s.physMemAvail ∧
  (∀ a : BitVec 64, (s.mem.perm a).mapped = true →
    MallocngInIntervals (h.staticIvs ++ h.dynamicIvs) a) ∧
  (∀ iv ∈ h.staticIvs, iv.1.toNat + iv.2 ≤ 2^48) ∧
  tierCVirtualReserve h n ≤ 2^48

/-- Allocator funding separates maximum request, additional live blocks and
additional live cost. Natural-number indices retain the original coarse profile. -/
structure TierCResourceProfile where
  maxRequest : Nat
  addedCount : Nat
  addedCost : Nat
  requestPositive : 1 ≤ maxRequest

def tierCDefaultProfile (n : Nat) : TierCResourceProfile :=
  ⟨64 * n + 256, n / 2 + 8,
    (n / 2 + 8) * MallocngMinBlockCost + (64 * n + 256), by omega⟩

instance : Coe Nat TierCResourceProfile := ⟨tierCDefaultProfile⟩
instance (n : Nat) : OfNat TierCResourceProfile n := ⟨tierCDefaultProfile n⟩

def tierCProfileMaxRequest (p : TierCResourceProfile) : Nat := p.maxRequest
def tierCProfileAddedCount (p : TierCResourceProfile) : Nat := p.addedCount
def tierCProfileAddedCost (p : TierCResourceProfile) : Nat := p.addedCost
def tierCProfilePeakCount (h : HeapContext) (n : TierCResourceProfile) : Nat :=
  max h.budget.peakCount (h.budget.liveCount + tierCProfileAddedCount n)
def tierCProfilePeakCost (h : HeapContext) (n : TierCResourceProfile) : Nat :=
  max h.budget.peakCost
    (h.budget.liveCost + tierCProfileAddedCost n)
def tierCProfileStepReserve (h : HeapContext) (n : TierCResourceProfile) : Nat :=
  MallocngStepBound (tierCProfileMaxRequest n) (tierCProfilePeakCount h n)
def tierCProfileMappedReserve (h : HeapContext) (n : TierCResourceProfile) : Nat :=
  MallocngBaseOverhead + MallocngLinearFactor * tierCProfilePeakCost h n + tierCProfileStepReserve h n

/-- The same gap argument parameterized by independent request, count and
cost limits. Fixed additional block counts make this reserve linear. -/
def tierCProfileVirtualReserve (h : HeapContext) (n : TierCResourceProfile) : Nat :=
  0x10000 + (h.staticIvs.map Prod.snd).sum + tierCProfileMappedReserve h n +
    (h.staticIvs.length + 80 + 2 * tierCProfilePeakCount h n) *
      (tierCProfileStepReserve h n + 4096) + tierCProfileStepReserve h n

def TierCProfileResourcesFit (h : HeapContext) (n : TierCResourceProfile) (s : State) : Prop :=
  tierCProfileMaxRequest n ≤ MallocngMaxAllocSize ∧
  tierCProfileMappedReserve h n + tierCProfileStepReserve h n ≤ s.physMemAvail ∧
  (∀ a : BitVec 64, (s.mem.perm a).mapped = true →
    MallocngInIntervals (h.staticIvs ++ h.dynamicIvs) a) ∧
  (∀ iv ∈ h.staticIvs, iv.1.toNat + iv.2 ≤ 2^48) ∧
  tierCProfileVirtualReserve h n ≤ 2^48

/-- Internal funding can use the count-refined execution footprint. Coercions
retain the original profile and its definitionally identical resource predicate. -/
structure TierCFundingProfile extends TierCResourceProfile where
  countRefined : Bool := false

def tierCFundingCoarse (p : TierCResourceProfile) : TierCFundingProfile := ⟨p, false⟩
instance : Coe TierCResourceProfile TierCFundingProfile := ⟨tierCFundingCoarse⟩
instance : Coe Nat TierCFundingProfile := ⟨fun n => tierCFundingCoarse (tierCDefaultProfile n)⟩
instance (n : Nat) : OfNat TierCFundingProfile n := ⟨tierCFundingCoarse (tierCDefaultProfile n)⟩

def tierCFundingMaxRequest (p : TierCFundingProfile) := p.maxRequest
def tierCFundingAddedCount (p : TierCFundingProfile) := p.addedCount
def tierCFundingAddedCost (p : TierCFundingProfile) := p.addedCost
def tierCFundingPeakCount (h : HeapContext) (n : TierCFundingProfile) : Nat :=
  max h.budget.peakCount (h.budget.liveCount + tierCFundingAddedCount n)
def tierCFundingPeakCost (h : HeapContext) (n : TierCFundingProfile) : Nat :=
  max h.budget.peakCost
    (h.budget.liveCost + tierCFundingAddedCost n)
def tierCFundingStepReserve (h : HeapContext) (n : TierCFundingProfile) : Nat :=
  MallocngStepBound (tierCFundingMaxRequest n) (tierCFundingPeakCount h n)
def tierCFundingMappedReserve (h : HeapContext) (n : TierCFundingProfile) : Nat :=
  MallocngBaseOverhead + MallocngLinearFactor * tierCFundingPeakCost h n + tierCFundingStepReserve h n
def tierCFundingVirtualReserve (h : HeapContext) (n : TierCFundingProfile) : Nat :=
  0x10000 + (h.staticIvs.map Prod.snd).sum + tierCFundingMappedReserve h n +
    (h.staticIvs.length + 80 + 2 * tierCFundingPeakCount h n) *
      (tierCFundingStepReserve h n + 4096) + tierCFundingStepReserve h n

/-- Count-refined dynamic footprint, including seven in-flight small claims. -/
def tierCCountFootprint (peakCost peakCount : Nat) : Nat :=
  24158208 + 24576 * ((88 + 8 * peakCount) / 101) + 1048576 * peakCount + peakCost

def tierCFundingFootprint (h : HeapContext) (p : TierCFundingProfile) : Nat :=
  let coarse := MallocngBaseOverhead + MallocngLinearFactor * tierCFundingPeakCost h p
  if p.countRefined then min coarse
    (tierCCountFootprint (tierCFundingPeakCost h p) (tierCFundingPeakCount h p)) else coarse

def tierCFundingPhysicalReserve (h : HeapContext) (p : TierCFundingProfile) : Nat :=
  tierCFundingFootprint h p + tierCFundingStepReserve h p + tierCFundingStepReserve h p

def TierCFundingResourcesFit (h : HeapContext) (p : TierCFundingProfile) (s : State) : Prop :=
  tierCFundingMaxRequest p ≤ MallocngMaxAllocSize ∧
  tierCFundingPhysicalReserve h p ≤ s.physMemAvail ∧
  (∀ a : BitVec 64, (s.mem.perm a).mapped = true →
    MallocngInIntervals (h.staticIvs ++ h.dynamicIvs) a) ∧
  (∀ iv ∈ h.staticIvs, iv.1.toNat + iv.2 ≤ 2^48) ∧
  tierCFundingVirtualReserve h p ≤ 2^48

/-- The nested decoder retains the reviewed count/cost envelopes but funds
actual allocator execution with the count-refined physical footprint. -/
def tierCNestedDecodeFundingProfile (n : Nat) : TierCFundingProfile :=
  ⟨tierCDefaultProfile n, true⟩

def TierCNestedDecodeResourcesFit (h : HeapContext) (n : Nat) (s : State) : Prop :=
  TierCFundingResourcesFit h (tierCNestedDecodeFundingProfile n) s

/-- A fresh word decoder keeps one buffer and a realloc transient.
Capacity doubling requests at most 16*n+32 bytes; both live requests and
minimum block costs fit the independent cost envelope. -/
def tierCU64DecodeFundingProfile (n : Nat) : TierCFundingProfile :=
  ⟨⟨16 * n + 32, 2, 32 * n + 131136, by omega⟩, true⟩

/-- Extent of the outer list item that a vector decoder may allocate for.
Header errors and strings return before allocating. Bytes outside the declared
list extent remain borrowed but do not increase the resource charge. -/
def tierCDecodeSize (bytes : List UInt8) : Nat :=
  match decodeHeader bytes with
  | .error _ => 0
  | .ok (header, off) => if header.list then off + header.payloadLength else 0

/-- These inputs return through the outer header path before any allocator
call. Header errors, strings and empty outer lists require no allocation reserve. -/
def TierCNestedDecodeHeaderOnly (bytes : List UInt8) : Prop :=
  ∀ header off, decodeHeader bytes = .ok (header, off) →
    header.list = true → header.payloadLength = 0

/-- A nonempty outer list can fail its first child's header before creating
any vector. The rest of the declared payload does not need allocation funding. -/
def TierCNestedDecodeFirstChildHeaderError (bytes : List UInt8) : Prop :=
  ∃ (header : Header) (off : Nat) (e : DecodeError),
    decodeHeader bytes = .ok (header, off) ∧ header.list = true ∧
      0 < header.payloadLength ∧
      decodeBytesList ((bytes.drop off).take header.payloadLength) = .error e

/-- Resource-free outer and first-child header returns, or directly funded
nested allocation. All former callers and return guarantees are retained. -/
def TierCNestedDecodeCallResourcesFit (h : HeapContext) (bytes : List UInt8) (s : State) : Prop :=
  (TierCNestedDecodeHeaderOnly bytes ∨ TierCNestedDecodeFirstChildHeaderError bytes) ∨
    TierCNestedDecodeResourcesFit h (tierCDecodeSize bytes) s

/-- At either raw-decoder malloc entry only the temporary descriptor array
can be live in addition to the entry heap. The second allocation is the
returned array; its historical budget is still specified by TierCHeapBudgetPost. -/
def tierCRawPeakCount (h : HeapContext) : Nat :=
  max h.budget.peakCount (h.budget.liveCount + 1)
def tierCRawPeakCost (h : HeapContext) (count : Nat) : Nat :=
  max h.budget.peakCost (h.budget.liveCost + max (16 * count) MallocngMinBlockCost)
def tierCRawStepReserve (h : HeapContext) (count : Nat) : Nat :=
  MallocngStepBound (16 * count) (tierCRawPeakCount h)
/-- Proved execution charge for both exact malloc calls. This counts actual
physical consumption, rather than the abstract 64 KiB minimum block cost. -/
def tierCRawPhysicalCharge (h : HeapContext) (count : Nat) : Nat :=
  32 * count + 4194304 + 2048 * (h.budget.peakCount + tierCRawPeakCount h)
def tierCRawMappedReserve (h : HeapContext) (count : Nat) : Nat :=
  MallocngBaseOverhead + MallocngLinearFactor * tierCRawPeakCost h count +
    tierCRawStepReserve h count
/-- Linear in the actual output descriptor count for each fixed entry heap.
The coarse allocator footprint is retained only for the VA gap argument. -/
def tierCRawVirtualReserve (h : HeapContext) (count : Nat) : Nat :=
  0x10000 + (h.staticIvs.map Prod.snd).sum + tierCRawMappedReserve h count +
    (h.staticIvs.length + 80 + 2 * tierCRawPeakCount h) *
      (tierCRawStepReserve h count + 4096) + tierCRawStepReserve h count

def TierCRawResourcesFit (h : HeapContext) (count : Nat) (s : State) : Prop :=
  16 * count ≤ MallocngMaxAllocSize ∧
  tierCRawPhysicalCharge h count + tierCRawStepReserve h count ≤ s.physMemAvail ∧
  (∀ a : BitVec 64, (s.mem.perm a).mapped = true →
    MallocngInIntervals (h.staticIvs ++ h.dynamicIvs) a) ∧
  (∀ iv ∈ h.staticIvs, iv.1.toNat + iv.2 ≤ 2^48) ∧
  tierCRawVirtualReserve h count ≤ 2^48

/-- An empty outer list returns before allocating either descriptor array.
All other calls retain the already proved linear actual-output profile. -/
def TierCRawCallResourcesFit (h : HeapContext) (bytes : List UInt8) (s : State) : Prop :=
  bytes.head? = some 0xc0 ∨ TierCRawResourcesFit h (decodeRawResult bytes).spans.length s

/-- Before either word-encoder malloc at most the temporary word copy is
live beyond the entry heap. The output request includes the list header. -/
def tierCWordEncodeProfile (words : Nat) : TierCResourceProfile :=
  ⟨16 * (words + 1), 1, max (8 * words) MallocngMinBlockCost, by omega⟩

/-- The same two actual malloc calls, using count-refined physical backing. -/
def tierCWordEncodeFundingProfile (words : Nat) : TierCFundingProfile :=
  ⟨tierCWordEncodeProfile words, true⟩

def tierCBlockCount (requests : List Nat) : Nat :=
  (requests.filter (· != 0)).length
def tierCBlockCost (requests : List Nat) : Nat :=
  ((requests.filter (· != 0)).map fun r => max r MallocngMinBlockCost).sum

/-- Replace exactly the owned entry blocks, retaining every unrelated block.
Errors can raise historical peaks but fresh-decoder temporary blocks are freed.
Append instead reissues its (possibly reallocated, partly appended) block. -/
def TierCHeapBudgetPost (h : HeapContext) (n : Nat) (removed added : List Nat)
    (after : MallocngBudget) : Prop :=
  tierCBlockCount removed ≤ h.budget.liveCount ∧
  tierCBlockCost removed ≤ h.budget.liveCost ∧
  after.liveCount = h.budget.liveCount - tierCBlockCount removed + tierCBlockCount added ∧
  after.liveCost = h.budget.liveCost - tierCBlockCost removed + tierCBlockCost added ∧
  h.budget.peakCount ≤ after.peakCount ∧ after.peakCount ≤ tierCPeakCount h n ∧
  h.budget.peakCost ≤ after.peakCost ∧ after.peakCost ≤ tierCPeakCost h n ∧
  tierCBlockCount added ≤ tierCAddedCount n ∧ added.sum ≤ tierCMaxRequest n ∧
  ∀ request ∈ added, request ≤ tierCMaxRequest n

def tierCHeapLibraryData (mpl : Obj.MultiPlacement) : SepProp :=
  Obj.sepAll ((alloyRlpTierCHeapMultiLib.data.filter fun d =>
    !heapAllocatorSymbols.contains d.sym).map fun d =>
      if d.readOnly then pointsToBytesRO (mpl.ρ d.sym) (alloyRlpTierCHeapMultiLib.patchedData mpl d)
      else pointsToBytes (mpl.ρ d.sym) (alloyRlpTierCHeapMultiLib.patchedData mpl d))

/-- Full transferable allocation ownership, including spare bytes. Alignment
is separate from element width: OwnedBytes is 24 bytes but only 8-aligned.
Empty Vecs with spare capacity are valid (essential for repeated append).
Zero-capacity inputs may use any aligned non-null pointer, with no Block token.
Fresh outputs additionally pin the wrapper's typed dangling sentinel. -/
def tierCVecStorage (h : HeapContext) (data : BitVec 64)
    (width capacity : Nat) (payload : List UInt8) : SepProp :=
  if capacity = 0 then emp
  else h.iface.Block h.γ data (width * capacity) ∗
    pointsToBytes data (payload.map UInt8.toBitVec) ∗
    memRegion (data + BitVec.ofNat 64 payload.length) (width * capacity - payload.length)

def tierCOwnedVec (h : HeapContext) (data : BitVec 64)
    (width align length capacity : Nat) (payload : List UInt8) : SepProp :=
  ⌜payload.length = width * length ∧ length ≤ capacity ∧
    data ≠ 0#64 ∧ data.toNat % align = 0 ∧
    width * capacity < 2^63 ∧ data.toNat + width * capacity ≤ 2^64⌝ ∗
  tierCVecStorage h data width capacity payload

/-- Pinned Rust/System raw-parts capacity after single-element pushes up to
`length`, starting with `initial` capacity. Minima are 4 for u64/24-byte
descriptors and 8 for u8. This accounts for arbitrarily many doublings,
including partial appends on error. It does not constrain the RLP model. -/
def tierCVecCapacity (minimum initial : Nat) : Nat → Nat
  | 0 => initial
  | length + 1 =>
    let capacity := tierCVecCapacity minimum initial length
    if length < capacity then capacity else max minimum (2 * capacity)

def TierCFreshVecShape (data : BitVec 64) (align length capacity : Nat) : Prop :=
  (length = 0 → capacity = 0) ∧
  (capacity = 0 → data = BitVec.ofNat 64 align)

instance (data : BitVec 64) (align length capacity : Nat) :
    Decidable (TierCFreshVecShape data align length capacity) := inferInstanceAs
      (Decidable ((_ → _) ∧ (_ → _)))

/-- Common stock heap frame. `before`/`after` below are instantiated only with
the explicit borrowed input, exact records and owned buffers for each ABI. -/
def tierCHeapCallSpec (mpl : Obj.MultiPlacement) (h : HeapContext)
    (n recordSize : Nat) (args : CallMemory → List (Reg × BitVec 64))
    (domain : CallMemory → Prop) (before : CallMemory → SepProp)
    (after : CallMemory → MallocngBudget → SepProp) (ret : Nat)
    (resources : HeapContext → Nat → State → Prop := TierCHeapResourcesFit) : Spec CallMemory where
  pre := fun m s =>
    ⌜(∀ rv ∈ args m, s.readReg64 rv.1 = rv.2) ∧ domain m ∧
      s.sp = m.sp ∧ heapScratchBytes ≤ m.sp.toNat ∧
      (recordSize ≠ 0 → m.output.toNat % 8 = 0 ∧
        m.output.toNat + recordSize ≤ 2^64 ∧ m.output ≠ 0#64) ∧
      resources h n s⌝ ∗
    before m ∗ memRegion (m.sp - BitVec.ofNat 64 heapScratchBytes) heapScratchBytes ∗
    tierCHeapLibraryData mpl ∗
    MallocngEnv h.iface h.γ (heapMallocngAddrs mpl) h.tp h.brkStart h.budget h.dynamicIvs s
  post := fun m s0 sf =>
    ∃∗ budget : MallocngBudget,
    ⌜sf.readReg64 .x0 = BitVec.ofNat 64 ret ∧ MallocngProcPreserved s0 sf⌝ ∗
    after m budget ∗
    memRegion (m.sp - BitVec.ofNat 64 heapScratchBytes) heapScratchBytes ∗
    tierCHeapLibraryData mpl ∗
    MallocngPostEnv h.iface h.γ (heapMallocngAddrs mpl) h.tp h.brkStart budget h.dynamicIvs s0 sf

def tierCBorrowDomain (input : BitVec 64) (size align : Nat) : Prop :=
  input ≠ 0#64 ∧ input.toNat % align = 0 ∧
  size < 2^63 ∧ input.toNat + size ≤ 2^64

def tierCFreshOutput (h : HeapContext) (n width align : Nat) (out : BitVec 64)
    (result : HeapResult) (expectedCapacity : Nat) (budget : MallocngBudget) : SepProp :=
  if result.error ≠ 0 then
    pointsToBytes out ((heapRecord 0 0 result).map UInt8.toBitVec) ∗
    ⌜TierCHeapBudgetPost h n [] [] budget⌝
  else ∃∗ data : BitVec 64, ∃∗ capacity : Nat,
    pointsToBytes out ((heapRecord data.toNat capacity result).map UInt8.toBitVec) ∗
    tierCOwnedVec h data width align result.length capacity result.payload ∗
    ⌜TierCFreshVecShape data align result.length capacity ∧ capacity = expectedCapacity ∧
      TierCHeapBudgetPost h n [] [width * capacity] budget⌝

def tierCFreshSpec (mpl : Obj.MultiPlacement) (h : HeapContext)
    (bytes initial : List UInt8) (result : HeapResult) : Spec CallMemory :=
  tierCHeapCallSpec mpl h bytes.length 40 (decoderArgs bytes)
    (fun m => tierCBorrowDomain m.input bytes.length 1 ∧ initial.length = 40)
    (fun m => inputBytes m.input bytes ∗ pointsToBytes m.output (initial.map UInt8.toBitVec))
    (fun m budget => inputBytes m.input bytes ∗
      tierCFreshOutput h bytes.length 8 8 m.output result
        (tierCVecCapacity 4 0 result.length) budget) result.error
    (fun h _ => TierCFundingResourcesFit h (tierCU64DecodeFundingProfile (tierCDecodeSize bytes)))

def tierCRawOutput (h : HeapContext) (n : Nat) (out : BitVec 64)
    (r : RawResult) (budget : MallocngBudget) : SepProp :=
  if r.error ≠ 0 ∨ r.kind = 0 then
    pointsToBytes out ((rawRecord 0 0 r).map UInt8.toBitVec) ∗
    ⌜TierCHeapBudgetPost h n [] [] budget⌝
  else ∃∗ data : BitVec 64, ∃∗ capacity : Nat,
    pointsToBytes out ((rawRecord data.toNat capacity r).map UInt8.toBitVec) ∗
    tierCOwnedVec h data 16 8 r.length capacity (rawSpanBytes r.spans) ∗
    ⌜TierCFreshVecShape data 8 r.length capacity ∧ capacity = r.length ∧
      TierCHeapBudgetPost h n [] [16 * capacity] budget⌝

structure TierCAllocation where
  data : BitVec 64
  capacity : Nat

def tierCNestedRecords (values : List (List UInt8)) (allocs : List TierCAllocation) : List UInt8 :=
  ((values.zip allocs).map fun (v, a) =>
    wordLE a.data.toNat ++ wordLE v.length ++ wordLE a.capacity).flatten

def tierCNestedOutput (h : HeapContext) (n : Nat) (out : BitVec 64)
    (r : NestedResult) (budget : MallocngBudget) : SepProp :=
  if r.error ≠ 0 then
    pointsToBytes out ((heapRecord 0 0 { error := r.error }).map UInt8.toBitVec) ∗
    ⌜TierCHeapBudgetPost h n [] [] budget⌝
  else ∃∗ data : BitVec 64, ∃∗ capacity : Nat, ∃∗ allocs : List TierCAllocation,
    let payload := tierCNestedRecords r.values allocs
    pointsToBytes out ((heapRecord data.toNat capacity
      ⟨payload, r.values.length, r.consumed, 0⟩).map UInt8.toBitVec) ∗
    tierCOwnedVec h data 24 8 r.values.length capacity payload ∗
    ⌜allocs.length = r.values.length ∧
      TierCFreshVecShape data 8 r.values.length capacity ∧
      -- Same-layout into_iter/map/collect reuses the grown outer Vec buffer,
      -- not a new exact-length descriptor array (pinned Rust 1.98.1).
      capacity = tierCVecCapacity 4 0 r.values.length ∧
      TierCHeapBudgetPost h n [] (24 * capacity :: allocs.map (·.capacity)) budget⌝ ∗
    Obj.sepAll ((r.values.zip allocs).map fun (v, a) =>
      tierCOwnedVec h a.data 1 1 v.length a.capacity v ∗
      ⌜TierCFreshVecShape a.data 1 v.length a.capacity ∧
        a.capacity = tierCVecCapacity 8 0 v.length⌝)

/-- Input is borrowed stable C descriptors plus each exact child byte slice.
The wrapper creates owned Rust Vec copies before invoking the actual traits. -/
def tierCNestedInputRecord (values : List (List UInt8)) (ptrs : List (BitVec 64)) : List UInt8 :=
  ((values.zip ptrs).map fun (v, p) => wordLE p.toNat ++ wordLE v.length).flatten
def tierCNestedInput (input : BitVec 64) (values : List (List UInt8))
    (ptrs : List (BitVec 64)) : SepProp :=
  inputBytes input (tierCNestedInputRecord values ptrs) ∗
  Obj.sepAll ((values.zip ptrs).map fun (v, p) => inputBytes p v)
def tierCNestedDomain (input : BitVec 64) (values : List (List UInt8))
    (ptrs : List (BitVec 64)) : Prop :=
  ptrs.length = values.length ∧ tierCBorrowDomain input (16 * values.length) 8 ∧
  ∀ vp ∈ values.zip ptrs, tierCBorrowDomain vp.2 vp.1.length 1
def tierCNestedSize (values : List (List UInt8)) : Nat :=
  16 * values.length + (values.map List.length).sum

def tierCEncodeWordsSpec (mpl : Obj.MultiPlacement) (h : HeapContext)
    (values : List (BitVec 64)) (initial : List UInt8) (lengthOnly : Bool) : Spec CallMemory :=
  let bytes := (values.map fun v => wordLE v.toNat).flatten
  let result := encodeVecU64Result (values.map BitVec.toNat)
  tierCHeapCallSpec mpl h bytes.length (if lengthOnly then 0 else 40)
    (fun m => [(.x0, m.input), (.x1, BitVec.ofNat 64 values.length)] ++
      if lengthOnly then [] else [(.x2, m.output)])
    -- Explicit encoded-size bound excludes capacity_overflow independently
    -- of the physical-memory hypothesis, also for the length-only sibling.
    (fun m => tierCBorrowDomain m.input (8 * values.length) 8 ∧ result.length < 2^63 ∧
      (lengthOnly = false → initial.length = 40))
    (fun m => inputBytes m.input bytes ∗
      if lengthOnly then emp else pointsToBytes m.output (initial.map UInt8.toBitVec))
    (fun m budget => inputBytes m.input bytes ∗
      if lengthOnly then ⌜TierCHeapBudgetPost h bytes.length [] [] budget⌝
      else tierCFreshOutput h bytes.length 1 1 m.output result result.length budget)
    (if lengthOnly then result.length else 0)
    (if lengthOnly then (fun h _ => TierCRawResourcesFit h values.length)
      else (fun h _ => TierCFundingResourcesFit h (tierCWordEncodeFundingProfile values.length)))

/-- Funding for the borrowed nested encoder/length wrapper. Only nonempty
children allocate. The descriptor copy and the exact child block costs bound
the heap before every malloc, including the final encoder output malloc. -/
def tierCNestedEncodeFundingProfile (values : List (List UInt8)) : TierCFundingProfile :=
  ⟨⟨2 * tierCNestedSize values + 32,
    tierCBlockCount (values.map List.length) + 1,
    max (24 * values.length) MallocngMinBlockCost + tierCBlockCost (values.map List.length),
    by omega⟩, true⟩

def tierCEncodeNestedSpec (mpl : Obj.MultiPlacement) (h : HeapContext)
    (values : List (List UInt8)) (ptrs : List (BitVec 64))
    (initial : List UInt8) (lengthOnly : Bool) : Spec CallMemory :=
  let n := tierCNestedSize values
  let result := encodeVecVecU8Result values
  tierCHeapCallSpec mpl h n (if lengthOnly then 0 else 40)
    (fun m => [(.x0, m.input), (.x1, BitVec.ofNat 64 values.length)] ++
      if lengthOnly then [] else [(.x2, m.output)])
    (fun m => tierCNestedDomain m.input values ptrs ∧ result.length < 2^63 ∧
      (lengthOnly = false → initial.length = 40))
    (fun m => tierCNestedInput m.input values ptrs ∗
      if lengthOnly then emp else pointsToBytes m.output (initial.map UInt8.toBitVec))
    (fun m budget => tierCNestedInput m.input values ptrs ∗
      if lengthOnly then ⌜TierCHeapBudgetPost h n [] [] budget⌝
      else tierCFreshOutput h n 1 1 m.output result result.length budget)
    (if lengthOnly then result.length else 0)
    (fun h _ => TierCFundingResourcesFit h (tierCNestedEncodeFundingProfile values))

def tierCAppendSpec (mpl : Obj.MultiPlacement) (h : HeapContext)
    (bytes : List UInt8) (old : List (BitVec 64)) (data : BitVec 64)
    (capacity : Nat) (oldConsumed oldError : BitVec 64) : Spec CallMemory :=
  let values := old.map BitVec.toNat
  let r := decodeAppendU64 values bytes
  let n := bytes.length + 8 * capacity
  tierCHeapCallSpec mpl h n 40 (decoderArgs bytes)
    (fun m => tierCBorrowDomain m.input bytes.length 1 ∧
      tierCBlockCount [8 * capacity] ≤ h.budget.liveCount ∧
      tierCBlockCost [8 * capacity] ≤ h.budget.liveCost)
    (fun m => inputBytes m.input bytes ∗
      pointsToBytes m.output ((appendRecord data.toNat capacity
        ⟨values, oldConsumed.toNat, oldError.toNat⟩).map UInt8.toBitVec) ∗
      tierCOwnedVec h data 8 8 values.length capacity (values.map wordLE).flatten)
    (fun m budget => ∃∗ newData : BitVec 64, ∃∗ newCapacity : Nat,
      inputBytes m.input bytes ∗
      pointsToBytes m.output ((appendRecord newData.toNat newCapacity r).map UInt8.toBitVec) ∗
      tierCOwnedVec h newData 8 8 r.values.length newCapacity (r.values.map wordLE).flatten ∗
      ⌜newCapacity = tierCVecCapacity 4 capacity r.values.length ∧
        capacity ≤ newCapacity ∧
        (capacity < r.values.length → capacity < newCapacity) ∧
        (r.values.length ≤ capacity → newData = data ∧ newCapacity = capacity) ∧
        TierCHeapBudgetPost h n [8 * capacity] [8 * newCapacity] budget⌝) r.error
    (fun h _ s => r.values.length ≤ capacity ∨
      TierCFundingResourcesFit h (tierCU64DecodeFundingProfile (tierCDecodeSize bytes + 8 * capacity)) s)

end CaseStudies.AlloyRlp
