module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawOomBounds
import all ProofLib.SepLogic.WP.Defs
import all ProofLib.Hoare.SubroutineOk

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

/-- The two exact descriptor allocations need only one additional live block
before the second call. In particular their historical peak fits the existing
Tier B terminal-OOM predicate, without using Tier C's larger count reserve. -/
theorem raw_malloc_heap_peak_bound (h : HeapContext) (request : Nat) :
    (mallocngAllocBudget true request h.budget).peakCount ≤ heapPeakCount h := by
  simp only [mallocngAllocBudget, ↓reduceIte, heapPeakCount]
  omega

/-- The current reviewed raw contract allows only a normal ABI return.
In particular the approved Tier B OOM predicate is not definitionally an
allowed raw outcome in this checkout. -/
theorem raw_outcome_iff_returned (mpl : MultiPlacement) (h : HeapContext)
    (bytes initial : List UInt8) (m : CallMemory) (R : SepProp) (s0 sf : State) :
    SubroutineOutcome (rawSpec mpl h bytes initial (decodeRawResult bytes)) m R s0 sf ↔
      Returned s0 sf ∧ CallingConventionPreserved s0 sf ∧
        (sf.mem ⊨ (rawSpec mpl h bytes initial (decodeRawResult bytes)).post m s0 sf ∗ R) := by
  simp [SubroutineOutcome, rawSpec, tierCHeapCallSpec]

/-- A reachable running call precedes any reachable terminal OOM state in
the same deterministic execution. This recovers the actual allocator tail;
a per-call OOM predicate alone does not assert any execution steps. -/
theorem raw_oom_suffix {P : Program} {s0 sc sf : State}
    (hc : Steps P s0 sc) (hf : Steps P s0 sf)
    (hr : sc.status = .Running) (ho : sf.status = .OutOfMemory) :
    Steps P sc sf := by
  rcases ProofLib.Steps.compare hc hf with hs | hs
  · exact hs
  · cases hs with
    | refl => rw [hr] at ho; contradiction
    | step hfirst _ =>
      have hrFirst := hfirst.status_running
      rw [ho] at hrFirst
      contradiction

/-- Recover both halves of an actual failing malloc execution, retaining
exact upstream OOM accounting. The suffix is proved by machine determinism,
not inferred from the allocator's OOM postcondition. -/
theorem raw_decode_oom_call_steps [RlpRawPlaced] (ctx : HeapContext)
    (bytes : List UInt8) (s0 sf : State)
    (hex : Steps (rawPC16.rebase rawPl16.base (fun _ => none)) s0 sf)
    (hstatus : sf.status = .OutOfMemory) (ho : RawDecodeOom ctx bytes s0 sf) :
    ∃ sc : State, ∃ request peak : Nat,
      Steps (rawPC16.rebase rawPl16.base (fun _ => none)) s0 sc ∧
      Steps (rawPC16.rebase rawPl16.base (fun _ => none)) sc sf ∧
      sc.status = .Running ∧ sc.pc = rawMpl.base 22 ∧
      (sc.readReg64 .x0).toNat = request ∧
      request ≤ heapMaxRequest bytes.length ∧ peak ≤ heapPeakCount ctx ∧
      MallocngOomCond Syscall.standard request peak sc sf := by
  rcases ho with ⟨header, off, spans, hh, _, _, hs,
    sc, peak, hsteps, hrun, hpc, hreq, hp, ho⟩
  have hb := decodeHeader_bounds bytes header off hh
  have hspans := raw_list_bounds bytes header off spans hh hs
  have hc : spans.length ≤ bytes.length := by omega
  refine ⟨sc, 16 * spans.length, peak, hsteps,
    raw_oom_suffix hsteps hex hrun hstatus, hrun, hpc, hreq, ?_,
    Nat.le_trans hp (raw_malloc_heap_peak_bound ctx (16 * spans.length)), ho⟩
  unfold heapMaxRequest
  omega


end CaseStudies.AlloyRlp.Proofs.Raw
