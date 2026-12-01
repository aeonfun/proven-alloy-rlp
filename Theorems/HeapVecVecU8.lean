module

public import CaseStudies.AlloyRlp.Spec.TierCHeapTarget
public import CaseStudies.AlloyRlp.Spec.RawAllocatorPlacement
import CaseStudies.AlloyRlp.Proofs.AllocatorPremiseAdapters
public import CaseStudies.AlloyRlp.Spec.AllocatorContract
public import CaseStudies.AlloyRlp.Spec.AllocatorInterface
import CaseStudies.AlloyRlp.Proofs.AllocatorInterface
import CaseStudies.AlloyRlp.Proofs.NestedVecDecodeConcrete

@[expose] public section
namespace CaseStudies.AlloyRlp

/-- All-input, placement-generic correctness of the actual Vec<Vec<u8>>
decoder against its unchanged reviewed nested heap contract. All child/outer
vector growth is funded from the reviewed resources, and every non-allocator
block is proved over extracted machine code. The sole premise supplies the
reviewed allocator bundle for stock-free cleanup on malformed inputs. -/
theorem decodeVecVecU8_correct : DecodeVecVecU8Correct := by
  intro ctx hAlloc bytes initial
  change alloyRlpTierCHeapMultiLib.subroutineOk "rlp_decode_vec_vec_u8"
    (fun mpl => Proofs.nestedHeapSpec mpl { ctx with iface := mallocngIface }
      bytes initial (decodeVecVecU8Result bytes))
  have hAllocUpstream : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl → AllocatorContract VerifiedLibraries.Mallocng.Proofs.mallocngIface (rawAllocatorHeapPlacement mpl) := by
    simpa only [Proofs.allocatorInterface_upstream] using hAlloc
  simpa only [Proofs.allocatorInterface_upstream] using
    Proofs.nestedVec_decode_concrete ctx (fun mpl hp => Proofs.allocatorContract_raw_to_tierC mpl (hAllocUpstream mpl hp)) bytes initial

end CaseStudies.AlloyRlp
