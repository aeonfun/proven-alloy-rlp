module

public import CaseStudies.AlloyRlp.Spec.RawAllocatorPlacement
public import CaseStudies.AlloyRlp.Spec.TierCHeapContracts
public import CaseStudies.AlloyRlp.Spec.AllocatorContract
public import CaseStudies.AlloyRlp.Spec.AllocatorInterface
import CaseStudies.AlloyRlp.Proofs.HeaderRawTerminalContract

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 Arm64.Obj

/-- Reviewable all-input terminal-outcome composition expressed entirely in
Spec vocabulary. The raw precondition and normal postcondition are exactly
the checked-in Tier C clauses. This internal theorem does not change the
current false-OOM contract or export a replacement for it. -/
theorem raw_terminal_public (ctx : HeapContext)
    (hAlloc : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl → AllocatorContract mallocngIface (rawAllocatorHeapPlacement mpl)) (bytes initial : List UInt8) :
    alloyRlpTierCHeapMultiLib.subroutineOk "rlp_header_decode_raw"
      (fun mpl =>
        { tierCHeapCallSpec mpl {ctx with iface := mallocngIface} bytes.length 56
            (decoderArgs bytes)
            (fun m => tierCBorrowDomain m.input bytes.length 1 ∧ initial.length = 56)
            (fun m => inputBytes m.input bytes ∗
              pointsToBytes m.output (initial.map UInt8.toBitVec))
            (fun m budget => inputBytes m.input bytes ∗
              tierCRawOutput {ctx with iface := mallocngIface} bytes.length m.output
                (decodeRawResult bytes) budget)
            (decodeRawResult bytes).error
            (fun h _ => TierCRawResourcesFit h (decodeRawResult bytes).spans.length) with
          onOom := fun _ s0 sf => ⌜HeapAllocatorTerminalOom
            (CaseStudies.AlloyRlp.rawAllocatorHeapPlacement mpl) ctx bytes.length s0 sf⌝ }) := by
  simpa only [rawTerminalSpec, rawSpec, raw_allocator_heap_placement_spec] using
    raw_terminal_contract ctx hAlloc bytes initial

end CaseStudies.AlloyRlp.Proofs.Raw
