module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawOutcome
public import CaseStudies.AlloyRlp.Proofs.HeapAllocatorTerminalOom

/-! The old per-call-only raw diagnostic is retained here with its original
conclusion spelled out. It cannot establish the stronger Tier B OOM predicate.
The current raw executor instead uses the proved Tier C no-OOM theorem. -/

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

theorem raw_decode_terminal_oom [RlpRawPlaced] (h : HeapContext) (bytes : List UInt8)
    (s0 sf : State) (ho : RawDecodeOom h bytes s0 sf) :
    ∃ (sc : State) (request peak : Nat),
      Steps (alloyRlpHeapMultiLib.blockProgram (rawAllocatorHeapPlacement rawMpl) 0) s0 sc ∧
      sc.status = .Running ∧
      ((sc.pc = (rawAllocatorHeapPlacement rawMpl).base 44 ∧ request = (sc.readReg64 .x0).toNat) ∨
        (sc.pc = (rawAllocatorHeapPlacement rawMpl).base 52 ∧
          request = (sc.readReg64 .x1).toNat + MaxAlignedAllocAlign)) ∧
      request ≤ heapMaxRequest bytes.length + MaxAlignedAllocAlign ∧
      peak ≤ heapPeakCount h ∧ MallocngOomCond Syscall.standard request peak sc sf := by
  rcases ho with ⟨header, off, spans, hh, _, _, hs,
    sc, peak, hsteps, hrun, hpc, hreq, hp, ho⟩
  have hb := decodeHeader_bounds bytes header off hh
  have hspans := raw_list_bounds bytes header off spans hh hs
  have hc : spans.length ≤ bytes.length := by omega
  have hrequest : 16 * spans.length ≤ heapMaxRequest bytes.length := by
    unfold heapMaxRequest
    omega
  have hpeak : peak ≤ heapPeakCount h :=
    Nat.le_trans hp (raw_malloc_heap_peak_bound h (16 * spans.length))
  have hentry : sc.pc = (rawAllocatorHeapPlacement rawMpl).base 44 := by
    rw [raw_allocator_heap_base rawMpl 44 22 (by decide)]
    exact hpc
  refine ⟨sc, 16 * spans.length, peak,
    heapAllocatorTerminalOom_prefix_steps
      (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _) rfl hsteps,
    hrun, Or.inl ⟨hentry, hreq.symm⟩, ?_, hpeak, ho⟩
  omega

end CaseStudies.AlloyRlp.Proofs.Raw
