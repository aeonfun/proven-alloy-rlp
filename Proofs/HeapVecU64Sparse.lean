module

public import CaseStudies.AlloyRlp.Proofs.HeapVecU64HeaderError
public import CaseStudies.AlloyRlp.Proofs.HeapVecU8Concrete

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj Arm64.CType ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

theorem heapVecU64_header_success_model (bytes payload : List UInt8) (values : List Nat)
    (header : Header) (off : Nat) (ho : decodeHeader bytes = .ok (header, off))
    (hl : header.list = true) (hp : (bytes.drop off).take header.payloadLength = payload)
    (hd : decodeUIntItems 8 payload.length payload = .ok values) :
    decodeVecU64Result bytes =
      ⟨(values.map wordLE).flatten, values.length, off + header.payloadLength, 0⟩ := by
  simp [decodeVecU64Result, decodeVecU64, decodeUIntList, decodeBytesList, decodeBytes,
    ho, hl, hp, hd, Except.mapError, Except.bind, Bind.bind, heapWordResult]

theorem heapVecU64_header_error_model (bytes payload : List UInt8) (e : DecodeError)
    (header : Header) (off : Nat) (ho : decodeHeader bytes = .ok (header, off))
    (hl : header.list = true) (hp : (bytes.drop off).take header.payloadLength = payload)
    (he : decodeUIntItems 8 payload.length payload = .error e) :
    decodeVecU64Result bytes = { error := e.code } := by
  simp [decodeVecU64Result, decodeVecU64, decodeUIntList, decodeBytesList, decodeBytes,
    ho, hl, hp, he, Except.mapError, Except.bind, Bind.bind, heapWordResult]

theorem heapU64Payload_length (values : List Nat) :
    (values.map wordLE).flatten.length = 8 * values.length := by
  have h := heapU64ValueBytes_length values
  simpa only [heapU64ValueBytes_payload, List.length_map] using h

theorem heap_word_error_post_budget (h : HeapContext) (mpl : MultiPlacement) (m : CallMemory)
    (bytes initial : List UInt8) (e : Nat) (he : e ≠ 0) (b : MallocngBudget)
    (hb : HeapBudgetPost h bytes.length 0 b) {s0 sf : State}
    (hret : sf.readReg64 .x0 = BitVec.ofNat 64 e) (hproc : MallocngProcPreserved s0 sf) :
    inputBytes m.input bytes ∗
      pointsToBytes m.output ((heapRecord 0 0 { error := e }).map UInt8.toBitVec) ∗
      memRegion (m.sp - 8192#64) 8192 ∗ heapLibraryData mpl ∗
      MallocngPostEnv h.iface h.γ (heapMallocngAddrs mpl) h.tp h.brkStart b h.dynamicIvs s0 sf ⊢
    (heapCallSpec mpl h (decoderArgs bytes) bytes initial 8 { error := e }).post m s0 sf := by
  dsimp only [heapCallSpec]
  refine Entails.sepExists_right (0#64) (Entails.sepExists_right 0
    (Entails.sepExists_right b ?_))
  apply Entails.pure_right ⟨hret, by simp [heapMaxRequest], hb, hproc⟩
  dsimp only [heapOutput, heapScratchBytes]
  rw [ite_eq_left he]
  simp only [BitVec.reduceToNat, and_self, pure_true, sepConj_emp]
  sep_entail

/-- Actual nonempty success at the sparse allocator record. Only the reviewed
allocator premise is used, and the full owned capacity is transferred. -/
theorem heapVecU64_sparse_success [RlpHeapPlaced] (h : HeapContext)
    (hAlloc : AllocatorContract h.iface heapMpl)
    (bytes initial payload : List UInt8) (values : List Nat) (header : Header) (off : Nat)
    (ho : decodeHeader bytes = .ok (header, off)) (hl : header.list = true)
    (hvalues : values ≠ []) (hp : (bytes.drop off).take header.payloadLength = payload)
    (hd : decodeUIntItems 8 payload.length payload = .ok values) :
    let hs := heapSparseContext heapMpl h
    let prog := heapPC11.rebase heapPl11.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "rlp_decode_vec_u64")
      (alloyRlpHeapMultiLib.withCodeLoaded heapMpl
        (heapCallSpec heapMpl hs (decoderArgs bytes) bytes initial 8 (decodeVecU64Result bytes))) := by
  dsimp only
  let hs := heapSparseContext heapMpl h
  change subroutine_ok _ _ (alloyRlpHeapMultiLib.withCodeLoaded heapMpl
    (heapCallSpec heapMpl hs (decoderArgs bytes) bytes initial 8 (decodeVecU64Result bytes)))
  rw [heapVecU64_header_success_model bytes payload values header off ho hl hp hd]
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
  have hg := heapVecU64_header_growing_success h hAlloc s0 bytes payload values header off a.input a.output
    ho hl hvalues hp hd (heap_request_length_bound _ hfit.1) hfit.1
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
      hcapacity, hbudget, hwf, hQ⟩
    refine ⟨?_, hsp, hcs⟩
    intro hm
    have hcapbounds := tierCVecCapacity_fresh_bounds 4 (by decide) values.length
    rw [← hcapacity] at hcapbounds
    have hzero : values.length = 0 ↔ capacity = 0 := by
      have hv := List.length_pos_iff.mpr hvalues
      omega
    have hsize : values.length ≤ bytes.length := by
      have hv := heap_items_length 8 payload.length payload values hd
      have hp' := congrArg List.length hp
      simp only [List.length_take, List.length_drop] at hp'
      omega
    have hreq : 8 * capacity ≤ heapMaxRequest bytes.length := by unfold heapMaxRequest; omega
    have halign : data.toNat % 8 = 0 :=
      Nat.mod_eq_zero_of_dvd (Nat.dvd_trans (by decide : 8 ∣ 16) hwf.2.1)
    have hpost := heap_success_post hs heapMpl a bytes initial (values.map wordLE).flatten data
      8 capacity values.length (off + header.payloadLength) b (heapU64Payload_length values)
      hcapbounds.1 hwf.1 halign (by omega)
      hzero (by have hv := List.length_pos_iff.mpr hvalues; omega) hreq hbudget hret hproc
    apply Satisfies.mono (sepConj_mono_left (Entails.trans ?_ hpost)) hm
    apply Entails.trans (sepConj_mono_left hQ)
    rw [heapSuccessFrame_flat]
    simp only [List.length_map, heapScratchBytes]
    dsimp only [hs, heapSparseContext, heapIfaceAtBase, MallocngPostEnv, MallocngEnv,
      MallocngInitBlock]
    rw [hsp0]
    sep_entail

/-- Every failing payload, before or after allocation, satisfies the reviewed
cleared-result contract with actual cleanup and bounded historical peaks. -/
theorem heapVecU64_sparse_error [RlpHeapPlaced] (h : HeapContext)
    (hAlloc : AllocatorContract h.iface heapMpl)
    (bytes initial payload : List UInt8) (e : DecodeError) (header : Header) (off : Nat)
    (ho : decodeHeader bytes = .ok (header, off)) (hl : header.list = true)
    (hp : (bytes.drop off).take header.payloadLength = payload)
    (he : decodeUIntItems 8 payload.length payload = .error e) :
    let hs := heapSparseContext heapMpl h
    let prog := heapPC11.rebase heapPl11.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "rlp_decode_vec_u64")
      (alloyRlpHeapMultiLib.withCodeLoaded heapMpl
        (heapCallSpec heapMpl hs (decoderArgs bytes) bytes initial 8 (decodeVecU64Result bytes))) := by
  dsimp only
  let hs := heapSparseContext heapMpl h
  change subroutine_ok _ _ (alloyRlpHeapMultiLib.withCodeLoaded heapMpl
    (heapCallSpec heapMpl hs (decoderArgs bytes) bytes initial 8 (decodeVecU64Result bytes)))
  rw [heapVecU64_header_error_model bytes payload e header off ho hl hp he]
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
  have hg := heapVecU64_header_growing_error h hAlloc s0 bytes payload e he header off
    a.input a.output ho hl hp (heap_request_length_bound _ hfit.1) hfit.1
    (by assumption) (by
      have hs0 : heapScratchBytes ≤ a.sp.toNat := by assumption
      simpa only [hsp0] using hs0)
    (by wp_norm_lhs) (by assumption) (by assumption) hx0 hx1 hx2 (by assumption)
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
    have hpost := heap_word_error_post_budget hs heapMpl a bytes initial e.code he0 b hbudget hret hproc
    apply Satisfies.mono (sepConj_mono_left (Entails.trans ?_ hpost)) hm
    apply Entails.trans (sepConj_mono_left hQ)
    dsimp only [hs, heapSparseContext, heapIfaceAtBase, MallocngPostEnv, MallocngEnv]
    rw [hsp0, heap_data]
    sep_entail

/-- All input bytes at the sparse record, with only the named allocator
premise. Header errors and empty lists use their already verified paths. -/
theorem heapVecU64_sparse_placed [RlpHeapPlaced] (h : HeapContext)
    (hAlloc : AllocatorContract h.iface heapMpl) (bytes initial : List UInt8) :
    let hs := heapSparseContext heapMpl h
    let prog := heapPC11.rebase heapPl11.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "rlp_decode_vec_u64")
      (alloyRlpHeapMultiLib.withCodeLoaded heapMpl
        (heapCallSpec heapMpl hs (decoderArgs bytes) bytes initial 8 (decodeVecU64Result bytes))) := by
  classical
  dsimp only
  by_cases hn : HeapVecU64HeaderOnly bytes
  · exact heapVecU64_headerOnly_placed (heapSparseContext heapMpl h) bytes initial hn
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
    let payload := (bytes.drop off).take header.payloadLength
    cases hi : decodeUIntItems 8 payload.length payload with
    | ok values =>
      have hv : values ≠ [] := by
        intro hz
        subst values
        have hn := heap_items_empty_success 8 payload hi
        have hb := decodeHeader_bounds bytes header off hd
        have hlen := congrArg List.length hn
        simp only [payload, List.length_take, List.length_drop, List.length_nil] at hlen
        omega
      exact heapVecU64_sparse_success h hAlloc bytes initial payload values header off hd hl hv rfl hi
    | error e =>
      exact heapVecU64_sparse_error h hAlloc bytes initial payload e header off hd hl rfl hi

theorem heapVecU64_sparse (h : HeapContext)
    (hAlloc : ∀ mpl, alloyRlpHeapMultiLib.Placeable mpl → AllocatorContract h.iface mpl) (bytes initial : List UInt8) :
    alloyRlpHeapMultiLib.subroutineOk "rlp_decode_vec_u64"
      (fun mpl => heapCallSpec mpl (heapSparseContext mpl h)
        (decoderArgs bytes) bytes initial 8 (decodeVecU64Result bytes)) := by
  refine ⟨by decide, 11, 0, by decide, fun mpl hpl => ?_⟩
  letI : RlpHeapPlaced := ⟨mpl, hpl⟩
  have ht := heapVecU64_sparse_placed h (hAlloc mpl hpl) bytes initial
  have hf : alloyRlpHeapMultiLib.fnAddr mpl "rlp_decode_vec_u64" = heapPl11.base := by
    have hlook : lookupBlockSym "rlp_decode_vec_u64" alloyRlpHeapMultiLib.blocks = some (11, 0) := by decide
    simp only [MultiPlacedLib.fnAddr, hlook, heapPl11, MultiPlacedLib.blockPlacement, BitVec.add_zero]
    rfl
  rw [hf]
  change subroutine_ok (heapPC11.rebase heapPl11.base (fun _ => none)) heapPl11.base
    (alloyRlpHeapMultiLib.withCodeLoaded heapMpl
      (heapCallSpec heapMpl (heapSparseContext heapMpl h)
        (decoderArgs bytes) bytes initial 8 (decodeVecU64Result bytes)))
  simpa only [Program.fnAddr_rebase, heapPC11_fnOff_0x0, BitVec.add_zero] using ht

end CaseStudies.AlloyRlp.Proofs
