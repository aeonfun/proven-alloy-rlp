module

public import CaseStudies.AlloyRlp.Proofs.HeapVecU8Sparse
public import CaseStudies.AlloyRlp.Proofs.HeapAllocatorBaseMatch

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj Arm64.CType ProofLib VerifiedLibraries.Mallocng
open VerifiedLibraries.Mallocng.Proofs

/-- At the concrete upstream interface the sparse and reviewed heap
contracts agree as whole specifications. No analogous equality is asserted for
an arbitrary abstract interface. -/
theorem heapCallSpec_sparse_concrete_eq (mpl : MultiPlacement) (ctx : HeapContext)
    (args : CallMemory → List (Reg × BitVec 64)) (bytes initial : List UInt8)
    (width : Nat) (result : HeapResult) :
    let h : HeapContext := { ctx with iface := mallocngIface }
    heapCallSpec mpl (heapSparseContext mpl h) args bytes initial width result =
      heapCallSpec mpl h args bytes initial width result := by
  dsimp only
  unfold heapCallSpec
  congr 1
  · funext m s
    dsimp only [heapSparseContext]
    rw [heapIfaceAtBase_env, ← heapAllocator_sparse_addrs, ← heapAllocator_env_base_match]
    rfl
  · funext m s0 sf
    dsimp only [heapSparseContext]
    simp only [heapIfaceAtBase_postEnv, ← heapAllocator_sparse_addrs,
      ← heapAllocator_postEnv_base_match]
    rfl

/-- Concrete-interface successful allocation path against the exact reviewed
contract. This specialization uses the proved concrete base equality; it does
not assert base irrelevance of an arbitrary abstract allocator interface. -/
theorem heapVecU8_concrete_success [RlpHeapPlaced] (ctx : HeapContext)
    (hAlloc : AllocatorContract mallocngIface heapMpl)
    (bytes initial values : List UInt8) (header : Header) (off : Nat)
    (ho : decodeHeader bytes = .ok (header, off)) (hl : header.list = true)
    (hvalues : values ≠ [])
    (hp : (bytes.drop off).take header.payloadLength = heapU8WireList values) :
    let h : HeapContext := { ctx with iface := mallocngIface }
    let prog := heapPC12.rebase heapPl12.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "rlp_decode_vec_u8")
      (alloyRlpHeapMultiLib.withCodeLoaded heapMpl
        (heapCallSpec heapMpl h (decoderArgs bytes) bytes initial 1 (decodeVecU8Result bytes))) := by
  dsimp only
  have ht := heapVecU8_sparse_success { ctx with iface := mallocngIface } hAlloc
    bytes initial values header off ho hl hvalues hp
  dsimp only at ht
  simpa only [heapCallSpec_sparse_concrete_eq] using ht

/-- Concrete-interface malformed-later-child path against every clause of the
reviewed contract, including actual free, cleared record and historical peaks. -/
theorem heapVecU8_concrete_error [RlpHeapPlaced] (ctx : HeapContext)
    (hAlloc : AllocatorContract mallocngIface heapMpl)
    (bytes initial values : List UInt8) (child : UInt8) (tail : List UInt8)
    (e : DecodeError) (he : decodeUInt 1 (child :: tail) = .error e)
    (header : Header) (off : Nat)
    (ho : decodeHeader bytes = .ok (header, off)) (hl : header.list = true)
    (hvalues : values ≠ [])
    (hp : (bytes.drop off).take header.payloadLength = heapU8WireList values ++ child :: tail) :
    let h : HeapContext := { ctx with iface := mallocngIface }
    let prog := heapPC12.rebase heapPl12.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "rlp_decode_vec_u8")
      (alloyRlpHeapMultiLib.withCodeLoaded heapMpl
        (heapCallSpec heapMpl h (decoderArgs bytes) bytes initial 1 (decodeVecU8Result bytes))) := by
  dsimp only
  have ht := heapVecU8_sparse_error { ctx with iface := mallocngIface } hAlloc
    bytes initial values child tail e he header off ho hl hvalues hp
  dsimp only at ht
  simpa only [heapCallSpec_sparse_concrete_eq] using ht

/-- All input bytes at the concrete upstream interface, with exactly the
reviewed heap contract and one named allocator premise. The arbitrary-interface
export remains open: this theorem deliberately specializes only the interface. -/
theorem heapVecU8_concrete_placed [RlpHeapPlaced] (ctx : HeapContext)
    (hAlloc : AllocatorContract mallocngIface heapMpl) (bytes initial : List UInt8) :
    let h : HeapContext := { ctx with iface := mallocngIface }
    let prog := heapPC12.rebase heapPl12.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "rlp_decode_vec_u8")
      (alloyRlpHeapMultiLib.withCodeLoaded heapMpl
        (heapCallSpec heapMpl h (decoderArgs bytes) bytes initial 1 (decodeVecU8Result bytes))) := by
  dsimp only
  have ht := heapVecU8_sparse_placed { ctx with iface := mallocngIface } hAlloc bytes initial
  dsimp only at ht
  simpa only [heapCallSpec_sparse_concrete_eq] using ht

/-- Placement-generic concrete-interface specialization. No input restriction,
extra resource inequality, growth premise or abstract decoder premise is used. -/
theorem heapVecU8_concrete (ctx : HeapContext)
    (hAlloc : ∀ mpl, alloyRlpHeapMultiLib.Placeable mpl → AllocatorContract mallocngIface mpl) (bytes initial : List UInt8) :
    alloyRlpHeapMultiLib.subroutineOk "rlp_decode_vec_u8"
      (fun mpl => heapCallSpec mpl { ctx with iface := mallocngIface }
        (decoderArgs bytes) bytes initial 1 (decodeVecU8Result bytes)) := by
  have ht := heapVecU8_sparse { ctx with iface := mallocngIface } hAlloc bytes initial
  simpa only [heapCallSpec_sparse_concrete_eq] using ht

end CaseStudies.AlloyRlp.Proofs
