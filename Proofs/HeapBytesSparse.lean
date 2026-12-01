module

public import CaseStudies.AlloyRlp.Proofs.HeapBytesHeaderSuccess
public import CaseStudies.AlloyRlp.Proofs.HeapBytesHeaderOnly
public import CaseStudies.AlloyRlp.Proofs.HeapVecU8Concrete

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj Arm64.CType ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 16000000
set_option Elab.async false

theorem heapBytes_header_success_model (bytes payload : List UInt8)
    (header : Header) (off : Nat) (ho : decodeHeader bytes = .ok (header, off))
    (hl : header.list = false) (hp : (bytes.drop off).take header.payloadLength = payload) :
    decodeBytesResult bytes = ⟨payload, payload.length, off + header.payloadLength, 0⟩ := by
  simp [decodeBytesResult, decodeOwnedBytes, decodeBytesString, decodeBytes,
    ho, hl, hp, Except.mapError, Except.bind, Bind.bind, heapByteResult]

/-- Exact reviewed heap contract for a successful nonempty string, with the
allocator record's nominal base made explicit in the auxiliary context. -/
theorem heapBytes_sparse_success [RlpHeapPlaced] (h : HeapContext)
    (hAlloc : AllocatorContract h.iface heapMpl)
    (bytes initial payload : List UInt8) (header : Header) (off : Nat)
    (ho : decodeHeader bytes = .ok (header, off)) (hl : header.list = false)
    (hne : payload ≠ []) (hp : (bytes.drop off).take header.payloadLength = payload) :
    let hs := heapSparseContext heapMpl h
    let prog := heapPC9.rebase heapPl9.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "rlp_decode_bytes")
      (alloyRlpHeapMultiLib.withCodeLoaded heapMpl
        (heapCallSpec heapMpl hs (decoderArgs bytes) bytes initial 1 (decodeBytesResult bytes))) := by
  dsimp only
  let hs := heapSparseContext heapMpl h
  change subroutine_ok _ _ (alloyRlpHeapMultiLib.withCodeLoaded heapMpl
    (heapCallSpec heapMpl hs (decoderArgs bytes) bytes initial 1 (decodeBytesResult bytes)))
  rw [heapBytes_header_success_model bytes payload header off ho hl hp]
  wp_entry
  have hargs : ∀ rv ∈ decoderArgs bytes a, s0.readReg64 rv.1 = rv.2 := by assumption
  have hx0 := hargs (.x0, a.input) (by simp [decoderArgs])
  have hx1 := hargs (.x1, BitVec.ofNat 64 bytes.length) (by simp [decoderArgs])
  have hx2 := hargs (.x2, a.output) (by simp [decoderArgs])
  have hsp0 : s0.sp = a.sp := by assumption
  have hfit : HeapResourcesFit h bytes.length s0 := by assumption
  have hlen : initial.length = 40 := by assumption
  have hmem : pointsToBytes a.output (initial.map UInt8.toBitVec) ⊢ memRegion a.output 40 := by
    simpa only [List.length_map, hlen] using
      pointsToBytes_entails_memRegion a.output (initial.map UInt8.toBitVec)
  have hb := decodeHeader_bounds bytes header off ho
  have hpos : 0 < payload.length := List.length_pos_iff.mpr hne
  have hreq : payload.length ≤ heapMaxRequest bytes.length := by
    have hpLen := congrArg List.length hp
    simp only [List.length_take, List.length_drop] at hpLen
    unfold heapMaxRequest
    omega
  have hg := heapBytes_header_success h hAlloc s0 bytes payload header off a.input a.output
    ho hl hp hne (heap_request_length_bound _ hfit.1) hfit.1
    (by wp_norm_lhs) (by assumption) (by assumption) hx0 hx1 hx2 (by assumption)
  dsimp only at hg
  refine SepWP.weaken_pre ?_ (SepWP.mono hg ?_)
  · apply Entails.trans (sepConj_mono_right (sepConj_mono_left hmem))
    dsimp only [hs, heapSparseContext, heapIfaceAtBase, MallocngEnv]
    rw [hsp0]
    dsimp only [heapScratchBytes]
    sep_entail
  · intro sf Q hpcf hrunf hf
    rcases hf with ⟨hret, hsp, hcs, hproc, data, hwf, hQ⟩
    refine ⟨?_, hsp, hcs⟩
    intro hm
    have hpost := heap_success_post hs heapMpl a bytes initial payload data 1 payload.length
      payload.length (off + header.payloadLength)
      (mallocngAllocBudget true payload.length h.budget)
      (by simp) (Nat.le_refl _) hwf.1 (Nat.mod_one _)
      (by simpa only [Nat.one_mul] using Nat.le_of_lt hwf.2.2.1)
      Iff.rfl (by omega) (by simpa only [Nat.one_mul] using hreq)
      (by simpa only [Nat.one_mul, hs, heapSparseContext_budget] using
        heapBudgetPost_alloc h bytes.length payload.length hpos hreq) hret hproc
    apply Satisfies.mono (sepConj_mono_left (Entails.trans hQ (Entails.trans ?_ hpost))) hm
    rw [heapSuccessFrame_flat]
    simp only [Nat.one_mul, List.length_map, heapScratchBytes]
    dsimp only [hs, heapSparseContext, heapIfaceAtBase, MallocngPostEnv, MallocngEnv,
      MallocngInitBlock]
    simp only [Nat.sub_self, memRegion_zero, sepConj_emp]
    rw [hsp0]
    sep_entail

/-- Every input is either an already proved allocation-free path or a
successful complete nonempty string. No input restriction is assumed. -/
theorem heapBytes_sparse_placed [RlpHeapPlaced] (h : HeapContext)
    (hAlloc : AllocatorContract h.iface heapMpl) (bytes initial : List UInt8) :
    let prog := heapPC9.rebase heapPl9.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "rlp_decode_bytes")
      (alloyRlpHeapMultiLib.withCodeLoaded heapMpl
        (heapCallSpec heapMpl (heapSparseContext heapMpl h) (decoderArgs bytes)
          bytes initial 1 (decodeBytesResult bytes))) := by
  classical
  dsimp only
  by_cases hn : HeapBytesHeaderOnly bytes
  · exact heapBytes_headerOnly_placed (heapSparseContext heapMpl h) bytes initial hn
  · have hex : ∃ header off, decodeHeader bytes = .ok (header, off) ∧
        header.list = false ∧ 0 < header.payloadLength := by
      apply Classical.byContradiction
      intro hno
      apply hn
      intro header off hd hl
      apply Classical.byContradiction
      intro hz
      exact hno ⟨header, off, hd, hl, by omega⟩
    obtain ⟨header, off, hd, hl, hpos⟩ := hex
    have hb := decodeHeader_bounds bytes header off hd
    have hne : (bytes.drop off).take header.payloadLength ≠ [] := by
      intro heq
      have hlen := congrArg List.length heq
      simp only [List.length_take, List.length_drop, List.length_nil] at hlen
      omega
    exact heapBytes_sparse_success h hAlloc bytes initial _ header off hd hl hne rfl

/-- All-input placement-generic proof at the explicitly indexed allocator
record. The concrete interface transport recovers the reviewed context. -/
theorem heapBytes_sparse (h : HeapContext)
    (hAlloc : ∀ mpl, alloyRlpHeapMultiLib.Placeable mpl → AllocatorContract h.iface mpl) (bytes initial : List UInt8) :
    alloyRlpHeapMultiLib.subroutineOk "rlp_decode_bytes"
      (fun mpl => heapCallSpec mpl (heapSparseContext mpl h)
        (decoderArgs bytes) bytes initial 1 (decodeBytesResult bytes)) := by
  refine ⟨by decide, 9, 0, by decide, fun mpl hpl => ?_⟩
  letI : RlpHeapPlaced := ⟨mpl, hpl⟩
  have ht := heapBytes_sparse_placed h (hAlloc mpl hpl) bytes initial
  have hf : alloyRlpHeapMultiLib.fnAddr mpl "rlp_decode_bytes" = heapPl9.base := by
    have hlook : lookupBlockSym "rlp_decode_bytes" alloyRlpHeapMultiLib.blocks = some (9, 0) := by decide
    simp only [MultiPlacedLib.fnAddr, hlook, heapPl9, MultiPlacedLib.blockPlacement, BitVec.add_zero]
    rfl
  rw [hf]
  change subroutine_ok (heapPC9.rebase heapPl9.base (fun _ => none)) heapPl9.base
    (alloyRlpHeapMultiLib.withCodeLoaded heapMpl
      (heapCallSpec heapMpl (heapSparseContext heapMpl h) (decoderArgs bytes)
        bytes initial 1 (decodeBytesResult bytes)))
  simpa only [Program.fnAddr_rebase, heapPC9_fnOff_0x0, BitVec.add_zero] using ht

/-- The reviewed contract at the real upstream interface, for every input
and placement and with exactly one reviewed allocator-bundle premise. -/
theorem heapBytes_concrete (ctx : HeapContext)
    (hAlloc : ∀ mpl, alloyRlpHeapMultiLib.Placeable mpl → AllocatorContract VerifiedLibraries.Mallocng.Proofs.mallocngIface mpl)
    (bytes initial : List UInt8) :
    alloyRlpHeapMultiLib.subroutineOk "rlp_decode_bytes"
      (fun mpl => heapCallSpec mpl
        { ctx with iface := VerifiedLibraries.Mallocng.Proofs.mallocngIface }
        (decoderArgs bytes) bytes initial 1 (decodeBytesResult bytes)) := by
  have ht := heapBytes_sparse
    { ctx with iface := VerifiedLibraries.Mallocng.Proofs.mallocngIface } hAlloc bytes initial
  simpa only [heapCallSpec_sparse_concrete_eq] using ht

end CaseStudies.AlloyRlp.Proofs
