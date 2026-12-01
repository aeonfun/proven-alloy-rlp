module

public import CaseStudies.AlloyRlp.Proofs.HeapVecU8ContractAssembly

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj Arm64.CType ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Proof-side address reindexing, not an additional interface law. Allocation
ownership is unchanged; only the heap/core's nominal address-record base is
selected explicitly. No reviewed contract or allocator premise is changed. -/
def heapIfaceAtBase (J : MallocngIface) (base : BitVec 64) : MallocngIface where
  MallocngHeap γ A := J.MallocngHeap γ { A with base := base }
  MallocngCore γ A := J.MallocngCore γ { A with base := base }
  Block := J.Block
  block_noWrap := J.block_noWrap

/-- Explicit meaning of interface reindexing at an arbitrary address record. -/
theorem heapIfaceAtBase_env (J : MallocngIface) (base : BitVec 64)
    (γ : GhostName) (A : VerifiedLibraries.Mallocng.MallocngAddrs)
    (tp brkStart : BitVec 64) (b : MallocngBudget)
    (ivs : List (BitVec 64 × Nat)) (s : State) :
    MallocngEnv (heapIfaceAtBase J base) γ A tp brkStart b ivs s =
      MallocngEnv J γ { A with base := base } tp brkStart b ivs s := rfl

/-- Reindexing retains the post-call no-orphan-mapping existential. -/
theorem heapIfaceAtBase_postEnv (J : MallocngIface) (base : BitVec 64)
    (γ : GhostName) (A : VerifiedLibraries.Mallocng.MallocngAddrs)
    (tp brkStart : BitVec 64) (b : MallocngBudget)
    (ivs : List (BitVec 64 × Nat)) (s0 sf : State) :
    MallocngPostEnv (heapIfaceAtBase J base) γ A tp brkStart b ivs s0 sf =
      MallocngPostEnv J γ { A with base := base } tp brkStart b ivs s0 sf := rfl

/-- The auxiliary context that makes the sparse allocator record explicit.
This context is not asserted equal to the caller's reviewed context. -/
def heapSparseContext (mpl : MultiPlacement) (h : HeapContext) : HeapContext :=
  { h with iface := heapIfaceAtBase h.iface (mpl.base 42) }

/-- Reindexing uses exactly the address record supplied by the reviewed
allocator premise, including every static-data address. -/
theorem heapSparseContext_env (mpl : MultiPlacement) (h : HeapContext)
    (b : MallocngBudget) (ivs : List (BitVec 64 × Nat)) (s : State) :
    MallocngEnv (heapSparseContext mpl h).iface h.γ (heapMallocngAddrs mpl)
        h.tp h.brkStart b ivs s =
      MallocngEnv h.iface h.γ (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement mpl))
        h.tp h.brkStart b ivs s := rfl

/-- The normal post-call interval existential uses the same sparse record. -/
theorem heapSparseContext_postEnv (mpl : MultiPlacement) (h : HeapContext)
    (b : MallocngBudget) (ivs : List (BitVec 64 × Nat)) (s0 sf : State) :
    MallocngPostEnv (heapSparseContext mpl h).iface h.γ (heapMallocngAddrs mpl)
        h.tp h.brkStart b ivs s0 sf =
      MallocngPostEnv h.iface h.γ (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement mpl))
        h.tp h.brkStart b ivs s0 sf := rfl

/-- The entire output, including the original interface's allocation token,
initialized prefix and all spare bytes, is definitionally unchanged. -/
theorem heapSparseContext_output (mpl : MultiPlacement) (h : HeapContext)
    (out data : BitVec 64) (width capacity : Nat) (result : HeapResult) :
    heapOutput (heapSparseContext mpl h) out data width capacity result =
      heapOutput h out data width capacity result := rfl

/-- Resource bounds are not strengthened by address reindexing. -/
theorem heapSparseContext_resources (mpl : MultiPlacement) (h : HeapContext)
    (n : Nat) (s : State) :
    HeapResourcesFit (heapSparseContext mpl h) n s = HeapResourcesFit h n s := rfl

/-- Historical budget bounds are unchanged. -/
theorem heapSparseContext_budget (mpl : MultiPlacement) (h : HeapContext)
    (n request : Nat) (b : MallocngBudget) :
    HeapBudgetPost (heapSparseContext mpl h) n request b = HeapBudgetPost h n request b := rfl

/-- The actual-execution OOM predicate is unchanged, not replaced by a
capacity-only approximation or an existential allocator-success hypothesis. -/
theorem heapSparseContext_oom (mpl : MultiPlacement) (h : HeapContext)
    (n : Nat) (s0 sf : State) :
    HeapAllocatorTerminalOom mpl (heapSparseContext mpl h) n s0 sf =
      HeapAllocatorTerminalOom mpl h n s0 sf := rfl

/-- Complete successful allocation path at the sparse record for an arbitrary
interface, using only its one named reviewed allocator premise. -/
theorem heapVecU8_sparse_success [RlpHeapPlaced] (h : HeapContext)
    (hAlloc : AllocatorContract h.iface heapMpl)
    (bytes initial values : List UInt8) (header : Header) (off : Nat)
    (ho : decodeHeader bytes = .ok (header, off)) (hl : header.list = true)
    (hvalues : values ≠ [])
    (hp : (bytes.drop off).take header.payloadLength = heapU8WireList values) :
    let hs := heapSparseContext heapMpl h
    let prog := heapPC12.rebase heapPl12.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "rlp_decode_vec_u8")
      (alloyRlpHeapMultiLib.withCodeLoaded heapMpl
        (heapCallSpec heapMpl hs (decoderArgs bytes) bytes initial 1 (decodeVecU8Result bytes))) := by
  dsimp only
  let hs := heapSparseContext heapMpl h
  change subroutine_ok _ _ (alloyRlpHeapMultiLib.withCodeLoaded heapMpl
    (heapCallSpec heapMpl hs (decoderArgs bytes) bytes initial 1 (decodeVecU8Result bytes)))
  rw [heapVecU8_header_success_model bytes values header off ho hl hp]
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
  have hg := heapVecU8_header_growing_success h hAlloc s0 bytes values header off a.input a.output
    ho hl hvalues hp (heap_request_length_bound _ hfit.1) hfit.1
    (by assumption) (by wp_norm_lhs) (by assumption) (by assumption) hx0 hx1 hx2 (by assumption)
  dsimp only at hg
  refine SepWP.weaken_pre ?_ (heapVecU8_seq_frame (F := heapLibraryData heapMpl) hg ?_)
  · dsimp only [hs, heapSparseContext, heapIfaceAtBase, MallocngEnv]
    rw [hsp0]
    dsimp only [heapScratchBytes]
    apply Entails.trans (sepConj_mono_right (sepConj_mono_left hmem))
    sep_entail
  · intro sf Q hpcf hrunf hf
    apply SepWP.done hpcf hrunf
    rcases hf with ⟨hret, hsp, hcs, hproc, data, capacity, b,
      hpos, hroom, hreq, hbudget, hwf, hQ⟩
    refine ⟨?_, hsp, hcs⟩
    intro hm
    have hzero : values.length = 0 ↔ capacity = 0 := by
      have hv := List.length_pos_iff.mpr hvalues
      omega
    have hpost := heap_success_post hs heapMpl a bytes initial values data 1 capacity values.length
      (off + header.payloadLength) b (by simp) hroom hwf.1 (by omega) (by dsimp at hwf; omega)
      hzero (by omega) (by simpa using hreq)
      (by simpa only [Nat.one_mul, hs, heapSparseContext_budget] using hbudget)
      hret hproc
    apply Satisfies.mono (sepConj_mono_left (Entails.trans ?_ hpost)) hm
    apply Entails.trans (sepConj_mono_left hQ)
    rw [heapSuccessFrame_flat]
    simp only [Nat.one_mul, List.length_map, heapScratchBytes]
    dsimp only [hs, heapSparseContext, heapIfaceAtBase, MallocngPostEnv, MallocngEnv]
    rw [hsp0]
    sep_entail

/-- Complete malformed-later-child path at the sparse record, including
actual free, cleared output record, historical peaks and returned scratch. -/
theorem heapVecU8_sparse_error [RlpHeapPlaced] (h : HeapContext)
    (hAlloc : AllocatorContract h.iface heapMpl)
    (bytes initial values : List UInt8) (child : UInt8) (tail : List UInt8)
    (e : DecodeError) (he : decodeUInt 1 (child :: tail) = .error e)
    (header : Header) (off : Nat)
    (ho : decodeHeader bytes = .ok (header, off)) (hl : header.list = true)
    (hvalues : values ≠ [])
    (hp : (bytes.drop off).take header.payloadLength = heapU8WireList values ++ child :: tail) :
    let hs := heapSparseContext heapMpl h
    let prog := heapPC12.rebase heapPl12.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "rlp_decode_vec_u8")
      (alloyRlpHeapMultiLib.withCodeLoaded heapMpl
        (heapCallSpec heapMpl hs (decoderArgs bytes) bytes initial 1 (decodeVecU8Result bytes))) := by
  dsimp only
  let hs := heapSparseContext heapMpl h
  change subroutine_ok _ _ (alloyRlpHeapMultiLib.withCodeLoaded heapMpl
    (heapCallSpec heapMpl hs (decoderArgs bytes) bytes initial 1 (decodeVecU8Result bytes)))
  rw [heapVecU8_header_error_model bytes values child tail e header off ho hl hp he]
  wp_entry
  have he0 : e.code ≠ 0 := by cases e <;> simp [DecodeError.code, RlpError.code] <;> split <;> decide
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
  have hg := heapVecU8_header_growing_error h hAlloc s0 bytes values child tail e he header off
    a.input a.output ho hl hvalues hp (heap_request_length_bound _ hfit.1) hfit.1
    (by assumption) (by wp_norm_lhs) (by assumption) (by assumption) hx0 hx1 hx2 (by assumption)
  dsimp only at hg
  refine SepWP.weaken_pre ?_ (heapVecU8_seq_frame (F := heapDataFrame heapMpl) hg ?_)
  · dsimp only [hs, heapSparseContext, heapIfaceAtBase, MallocngEnv]
    rw [hsp0, heap_data]
    dsimp only [heapScratchBytes]
    apply Entails.trans (sepConj_mono_right (sepConj_mono_left hmem))
    sep_entail
  · intro sf Q hpcf hrunf hf
    apply SepWP.done hpcf hrunf
    rcases hf with ⟨hret, hsp, hcs, hproc, b, hbudget, hQ⟩
    refine ⟨?_, hsp, hcs⟩
    intro hm
    have hpost := heap_error_post_budget hs heapMpl a bytes initial e.code he0 b hbudget hret hproc
    apply Satisfies.mono (sepConj_mono_left (Entails.trans ?_ hpost)) hm
    apply Entails.trans (sepConj_mono_left hQ)
    dsimp only [hs, heapSparseContext, heapIfaceAtBase, MallocngPostEnv, MallocngEnv]
    rw [hsp0, heap_data]
    sep_entail

/-- All byte sequences at an arbitrary interface and the sparse record. No
base transport, input restriction, growth premise or interface law is assumed.
The reviewed export uses the unreindexed context and remains a separate goal. -/
theorem heapVecU8_sparse_placed [RlpHeapPlaced] (h : HeapContext)
    (hAlloc : AllocatorContract h.iface heapMpl) (bytes initial : List UInt8) :
    let hs := heapSparseContext heapMpl h
    let prog := heapPC12.rebase heapPl12.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "rlp_decode_vec_u8")
      (alloyRlpHeapMultiLib.withCodeLoaded heapMpl
        (heapCallSpec heapMpl hs (decoderArgs bytes) bytes initial 1 (decodeVecU8Result bytes))) := by
  classical
  dsimp only
  by_cases hn : HeapVecU8HeaderOnly bytes
  · exact heapVecU8_headerOnly_placed (heapSparseContext heapMpl h) bytes initial hn
  · have hex : ∃ header off, decodeHeader bytes = .ok (header, off) ∧
        header.list = true ∧ 0 < header.payloadLength := by
      apply Classical.byContradiction
      intro hno
      apply hn
      intro header off hd hl
      apply Classical.byContradiction
      intro hz
      exact hno ⟨header, off, hd, hl, by omega⟩
    obtain ⟨header, off, hd, hl, hpos⟩ := hex
    have hbound := heapU8ListHeaderShape_bounds
      (heapU8ListHeaderShape_of_decode bytes header off hd hl hpos)
    have hne : (bytes.drop off).take header.payloadLength ≠ [] := by
      intro heq
      have hlen := congrArg List.length heq
      simp only [List.length_take, List.length_drop, List.length_nil] at hlen
      omega
    rcases heap_u8_nonempty_payload_cases _ hne with hs | hf | he
    · obtain ⟨values, hv, hp⟩ := hs
      exact heapVecU8_sparse_success h hAlloc bytes initial values header off hd hl hv hp
    · obtain ⟨child, tail, e, hp, he⟩ := hf
      exact heapVecU8_first_error (heapSparseContext heapMpl h)
        bytes initial header off child tail e hd hl hp he
    · obtain ⟨values, child, tail, e, hv, hp, he⟩ := he
      exact heapVecU8_sparse_error h hAlloc bytes initial values child tail e he header off hd hl hv hp

/-- Placement-generic all-input theorem at the sparse allocator record. The
context depends on placement solely to select the nominal heap/core base. -/
theorem heapVecU8_sparse (h : HeapContext)
    (hAlloc : ∀ mpl, alloyRlpHeapMultiLib.Placeable mpl → AllocatorContract h.iface mpl) (bytes initial : List UInt8) :
    alloyRlpHeapMultiLib.subroutineOk "rlp_decode_vec_u8"
      (fun mpl => heapCallSpec mpl (heapSparseContext mpl h)
        (decoderArgs bytes) bytes initial 1 (decodeVecU8Result bytes)) := by
  refine ⟨by decide, 12, 0, by decide, fun mpl hpl => ?_⟩
  letI : RlpHeapPlaced := ⟨mpl, hpl⟩
  have ht := heapVecU8_sparse_placed h (hAlloc mpl hpl) bytes initial
  have hf : alloyRlpHeapMultiLib.fnAddr mpl "rlp_decode_vec_u8" = heapPl12.base := by
    have hlook : lookupBlockSym "rlp_decode_vec_u8" alloyRlpHeapMultiLib.blocks = some (12, 0) := by decide
    simp only [MultiPlacedLib.fnAddr, hlook, heapPl12, MultiPlacedLib.blockPlacement, BitVec.add_zero]
    rfl
  rw [hf]
  change subroutine_ok (heapPC12.rebase heapPl12.base (fun _ => none)) heapPl12.base
    (alloyRlpHeapMultiLib.withCodeLoaded heapMpl
      (heapCallSpec heapMpl (heapSparseContext heapMpl h)
        (decoderArgs bytes) bytes initial 1 (decodeVecU8Result bytes)))
  simpa only [Program.fnAddr_rebase, heapPC12_fnOff_0x0, BitVec.add_zero] using ht


end CaseStudies.AlloyRlp.Proofs
