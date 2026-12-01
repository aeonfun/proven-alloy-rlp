module

public import CaseStudies.AlloyRlp.Proofs.HeapVecU64Sparse

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng
open VerifiedLibraries.Mallocng.Proofs

/-- All-input concrete-interface correctness for the actual Tier B u64 Vec
decoder. The existing concrete base equality relates the sparse allocator
record to every clause of the unchanged reviewed heapCallSpec. -/
theorem heapVecU64_concrete_placed [RlpHeapPlaced] (ctx : HeapContext)
    (hAlloc : AllocatorContract mallocngIface heapMpl) (bytes initial : List UInt8) :
    let h : HeapContext := { ctx with iface := mallocngIface }
    let prog := heapPC11.rebase heapPl11.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "rlp_decode_vec_u64")
      (alloyRlpHeapMultiLib.withCodeLoaded heapMpl
        (heapCallSpec heapMpl h (decoderArgs bytes) bytes initial 8 (decodeVecU64Result bytes))) := by
  dsimp only
  have ht := heapVecU64_sparse_placed { ctx with iface := mallocngIface } hAlloc bytes initial
  dsimp only at ht
  simpa only [heapCallSpec_sparse_concrete_eq] using ht

/-- Placement-generic correctness with exactly the reviewed allocator bundle;
all non-allocator paths, repeated growth, cleanup and terminal OOM are proved. -/
theorem heapVecU64_concrete (ctx : HeapContext)
    (hAlloc : ∀ mpl, alloyRlpHeapMultiLib.Placeable mpl → AllocatorContract mallocngIface mpl) (bytes initial : List UInt8) :
    alloyRlpHeapMultiLib.subroutineOk "rlp_decode_vec_u64"
      (fun mpl => heapCallSpec mpl { ctx with iface := mallocngIface }
        (decoderArgs bytes) bytes initial 8 (decodeVecU64Result bytes)) := by
  have ht := heapVecU64_sparse { ctx with iface := mallocngIface } hAlloc bytes initial
  simpa only [heapCallSpec_sparse_concrete_eq] using ht

end CaseStudies.AlloyRlp.Proofs
