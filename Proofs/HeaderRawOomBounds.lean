module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawExecution
public import CaseStudies.AlloyRlp.Proofs.HeaderRawResources

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

/-- The historical count used by either real malloc fits the reviewed Tier C
envelope: at the second call only the temporary is live in addition to the
entry allocations. -/
theorem raw_malloc_peak_bound (h : HeapContext) (n request : Nat) :
    (mallocngAllocBudget true request h.budget).peakCount ≤ tierCPeakCount h n := by
  simp only [mallocngAllocBudget, ↓reduceIte, tierCPeakCount, tierCAddedCount]
  omega

/-- Every remaining OOM witness has a positive exact descriptor request
within the unchanged reviewed request/step envelope and historical count.
The bounds follow from the successful shallow partition, without an input
restriction or a different allocator contract. -/
theorem raw_decode_oom_bounds [RlpRawPlaced] (h : HeapContext) (bytes : List UInt8)
    (s0 sf : State) (hf : TierCHeapResourcesFit h bytes.length s0)
    (ho : RawDecodeOom h bytes s0 sf) :
    ∃ sc : State, ∃ request peak : Nat,
      Steps (rawPC16.rebase rawPl16.base (fun _ => none)) s0 sc ∧
      sc.status = .Running ∧ sc.pc = rawMpl.base 22 ∧
      (sc.readReg64 .x0).toNat = request ∧
      0 < request ∧ request < 2^63 ∧ request ≤ tierCMaxRequest bytes.length ∧
      peak ≤ tierCPeakCount h bytes.length ∧
      MallocngStepBound request peak ≤ tierCStepReserve h bytes.length ∧
      MallocngOomCond Syscall.standard request peak sc sf := by
  rcases ho with ⟨header, off, spans, hh, _, hn, hs, sc, peak, hsteps, hrun, hpc, hreq, hp, ho⟩
  have hb := decodeHeader_bounds bytes header off hh
  have hspans := raw_list_bounds bytes header off spans hh hs
  have hc : spans.length ≤ bytes.length := by omega
  have hpay : ((bytes.drop off).take header.payloadLength).length = header.payloadLength := by
    simp only [List.length_take, List.length_drop]; omega
  have hne : spans ≠ [] := by
    have hshape := (spans_shape header.payloadLength off ((bytes.drop off).take header.payloadLength) spans hs).1
    intro he; rw [he] at hshape; simp at hshape; omega
  have hpos : 0 < spans.length := List.length_pos_iff.mpr hne
  have hfit := raw_request_fits h bytes.length spans.length s0 hf hc
  have hpeak : peak ≤ tierCPeakCount h bytes.length :=
    Nat.le_trans hp (raw_malloc_peak_bound h bytes.length (16 * spans.length))
  exact ⟨sc, 16 * spans.length, peak, hsteps, hrun, hpc, hreq,
    by omega, hfit.2.1, hfit.2.2, hpeak,
    tierC_stepBound_le h bytes.length (16 * spans.length) peak hfit.2.2 hpeak, ho⟩

end CaseStudies.AlloyRlp.Proofs.Raw
