module

public import CaseStudies.AlloyRlp.Spec.AllocatorPrimitives
public import ProofLib.SepLogic
public import ProofLib.SepLogic.Bytes
public import ProofLib.SepLogic.Defs
import all ProofLib.SepLogic
import all ProofLib.SepLogic.Bytes
import all ProofLib.SepLogic.Defs

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs

/- Whole-function equalities, rather than sampled ownership or byte values.
   The new specification spellings have exactly the original semantics. -/
theorem allocator_ghostMapAuthHeap_eq :
    AllocatorPrimitives.ghostMapAuthHeap = ProofLib.ghostMapAuthHeap := rfl

theorem allocator_ghostMapElemHeap_eq :
    AllocatorPrimitives.ghostMapElemHeap = ProofLib.ghostMapElemHeap := rfl

theorem allocator_ghostMapAuth_eq :
    AllocatorPrimitives.ghostMapAuth = ProofLib.ghostMapAuth := by
  unfold AllocatorPrimitives.ghostMapAuth ProofLib.ghostMapAuth
  rfl

theorem allocator_ghostMapElem_eq :
    AllocatorPrimitives.ghostMapElem = ProofLib.ghostMapElem := by
  unfold AllocatorPrimitives.ghostMapElem ProofLib.ghostMapElem
  rfl

theorem allocator_mappedHeap_eq :
    AllocatorPrimitives.mappedHeap = Arm64.mappedHeap := by
  unfold AllocatorPrimitives.mappedHeap Arm64.mappedHeap
  rfl

theorem allocator_memMapped_eq :
    AllocatorPrimitives.memMapped = Arm64.memMapped := by
  unfold AllocatorPrimitives.memMapped Arm64.memMapped
  rw [allocator_mappedHeap_eq]

theorem allocator_unpack64_eq :
    AllocatorPrimitives.unpack64 = ProofLib.unpack64 := rfl

theorem allocator_unpack32_eq :
    AllocatorPrimitives.unpack32 = ProofLib.unpack32 := rfl

theorem allocator_unpack16_eq :
    AllocatorPrimitives.unpack16 = ProofLib.unpack16 := rfl

end CaseStudies.AlloyRlp.Proofs
