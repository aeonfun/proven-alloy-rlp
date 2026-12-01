module

public import CaseStudies.AlloyRlp.Proofs.HeapVecU8Cleanup

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Canonical earlier items do not mask an error in a later child. The fuel
is always the actual remaining wire length, as in the reviewed specification. -/
theorem heapU8WireList_decode_append (values rest : List UInt8) :
    decodeUIntItems 1 (heapU8WireList values ++ rest).length (heapU8WireList values ++ rest) =
      (decodeUIntItems 1 rest.length rest).map (values.map UInt8.toNat ++ ·) := by
  induction values with
  | nil =>
    simp only [heapU8WireList_nil, List.nil_append, List.map_nil]
    cases decodeUIntItems 1 rest.length rest <;> rfl
  | cons value values ih =>
    have hv := heapU8Wire_length value
    cases hw : heapU8Wire value with
    | nil => simp [hw] at hv
    | cons first tail =>
      rw [heapU8WireList_cons, hw, List.append_assoc, List.cons_append, heap_items_cons]
      have hd := heapU8Wire_decode value (heapU8WireList values ++ rest)
      rw [hw, List.cons_append] at hd
      simp only [hd, Except.bind, Bind.bind]
      have hdrop : (first :: (tail ++ (heapU8WireList values ++ rest))).drop
          (first :: tail).length = heapU8WireList values ++ rest := List.drop_left
      rw [hdrop, ih]
      cases decodeUIntItems 1 rest.length rest <;> simp [Except.map]

theorem heapU8WireList_error_append (values rest : List UInt8) (e : DecodeError)
    (he : decodeUIntItems 1 rest.length rest = .error e) :
    decodeUIntItems 1 (heapU8WireList values ++ rest).length
      (heapU8WireList values ++ rest) = .error e := by
  rw [heapU8WireList_decode_append, he]
  rfl

theorem heapVecU8_result_of_payload_error (bytes payload : List UInt8)
    (consumed : Nat) (e : DecodeError)
    (ho : decodeBytesList bytes = .ok (payload, consumed))
    (he : decodeUIntItems 1 payload.length payload = .error e) :
    decodeVecU8Result bytes = { error := e.code } := by
  simp [decodeVecU8Result, decodeVecU8, decodeUIntList, ho, he,
    Except.bind, Bind.bind, Except.map, heapByteResult]

/-- Execute any number of nongrowing successful pushes while a nonempty
suffix remains inside the enclosing list. Stops before decoding that suffix,
so it also applies to malformed later children and partly initialized vectors. -/
theorem heapVecU8_prefix [RlpHeapPlaced] (values rest : List UInt8)
    (p data : BitVec 64) (capacity length : Nat) (s0 : State)
    (hne : rest ≠ []) (hroom : length + values.length ≤ capacity)
    (hcap : capacity < 2^64) (hb : (heapU8WireList values ++ rest).length < 2^64)
    (hpc : s0.pc = heapPl12.base + 380#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hcl : alloyRlpHeapMultiLib.CodeLoaded heapMpl s0.mem)
    (hx8 : s0.readReg64 .x8 = BitVec.ofNat 64 (heapU8WireList values ++ rest).length)
    (hx21 : s0.readReg64 .x21 = BitVec.ofNat 64 length) :
    SepWP (heapPC12.rebase heapPl12.base (fun _ => none)) (heapPl12.base + 380#64) s0
      (heapU8LoopLocals s0.sp p data capacity length (heapU8WireList values ++ rest).length ∗
        pointsToBytesRO p ((heapU8WireList values ++ rest).map UInt8.toBitVec) ∗
        memRegion (data + BitVec.ofNat 64 length) values.length)
      (sepPost (fun sf =>
        sf.readReg64 .x8 = BitVec.ofNat 64 rest.length ∧
        sf.readReg64 .x21 = BitVec.ofNat 64 (length + values.length) ∧
        heapU8ItemStable s0 sf)
        (heapU8LoopLocals s0.sp (p + BitVec.ofNat 64 (heapU8WireList values).length)
          data capacity (length + values.length) rest.length ∗
          pointsToBytesRO p ((heapU8WireList values ++ rest).map UInt8.toBitVec) ∗
          pointsToBytes (data + BitVec.ofNat 64 length) (values.map UInt8.toBitVec))) := by
  induction values generalizing p length s0 with
  | nil =>
    simp only [heapU8WireList_nil, List.nil_append, List.length_nil, List.map_nil,
      Nat.add_zero, BitVec.add_zero, memRegion_zero, pointsToBytes_nil,
      sepConj_emp] at *
    unfold heapU8ItemStable MallocngProcPreserved
    wp_done
  | cons value values ih =>
    have hroom' : length < capacity := by simp only [List.length_cons] at hroom; omega
    have htail : length + 1 + values.length ≤ capacity := by
      simp only [List.length_cons] at hroom; omega
    have hbound : 1 + values.length ≤ 2^64 := by
      simp only [List.length_cons] at hroom; omega
    have hnz : (heapU8WireList values ++ rest).length ≠ 0 := by
      have hp := List.length_pos_iff.mpr hne
      simp only [List.length_append]
      omega
    wp_conv_pre =>
      rw [List.length_cons, show values.length + 1 = 1 + values.length by omega,
        memRegion_split (data + BitVec.ofNat 64 length) 1 values.length hbound]
    apply MultiPlacedLib.seq_codeLoaded (mid := heapPl12.base + 380#64) hcl
    refine SepWP.bind_sepPost
      (by simpa only [hnz, ↓reduceIte] using
        (heapVecU8_item value (heapU8WireList values ++ rest) p data capacity length s0
          hroom' hcap (by simpa only [heapU8WireList_cons, List.append_assoc] using hb)
          hpc hrun hsp
          (by simpa only [heapU8WireList_cons, List.append_assoc] using hx8) hx21))
      (F := memRegion (data + BitVec.ofNat 64 length + 1#64) values.length)
      (by simp only [heapU8WireList_cons, List.append_assoc]; sep_frame) ?_
    intro sm hpcm hrunm hregs
    rcases hregs with ⟨hx8m, hx21m, hstable⟩
    apply SepWP.done hpcm hrunm
    intro hclm
    have hspm := hstable.1
    have hbt : (heapU8WireList values ++ rest).length < 2^64 := by
      simp only [heapU8WireList_cons, List.length_append] at hb ⊢
      omega
    have hdata : data + BitVec.ofNat 64 length + 1#64 =
        data + BitVec.ofNat 64 (length + 1) := by bv_arith
    refine SepWP.done_sepPost
      (ih (p + BitVec.ofNat 64 (heapU8Wire value).length) (length + 1) sm
        htail hbt hpcm hrunm (by simpa only [State.spAligned, hspm] using hsp)
        hclm hx8m hx21m)
      (F := pointsToBytesRO p ((heapU8Wire value).map UInt8.toBitVec) ∗
        pointsToBytes (data + BitVec.ofNat 64 length) [value.toBitVec])
      (by rw [hspm, ← hdata, List.map_append, pointsToBytesRO_append]
          simp only [List.length_map]
          sep_frame) ?_ ?_
    · intro sf _ _ hsf
      rcases hsf with ⟨hremaining, hcount, hstable'⟩
      exact ⟨hremaining,
        by simpa only [List.length_cons, Nat.add_assoc, Nat.add_comm 1] using hcount,
        heapU8ItemStable_trans hstable hstable'⟩
    · simp only [heapU8WireList_cons, List.append_assoc, List.length_append,
        List.map_append, pointsToBytesRO_append, List.length_map, hspm,
        List.map_cons, pointsToBytes_cons, List.length_cons, pointsToBytes_nil, sepConj_emp]
      have hc : (p + BitVec.ofNat 64 (heapU8Wire value).length) +
          BitVec.ofNat 64 (heapU8WireList values).length =
            p + BitVec.ofNat 64 ((heapU8Wire value).length +
              (heapU8WireList values).length) := by bv_arith
      rw [hc, show length + 1 + values.length = length + (values.length + 1) by omega]
      rw [← hdata]
      sep_entail

/-- Actual later-child zero failure after any nongrowing valid prefix. Only
the prefix is appended; the malformed child and all remaining wire bytes stay
unconsumed. The live allocation is retained for the real cleanup call. -/
theorem heapVecU8_prefix_zero_error [RlpHeapPlaced] (values rest : List UInt8)
    (p data : BitVec 64) (capacity length : Nat) (s0 : State)
    (hroom : length + values.length ≤ capacity) (hcap : capacity < 2^64)
    (hb : (heapU8WireList values ++ 0 :: rest).length < 2^64)
    (hpc : s0.pc = heapPl12.base + 380#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hcl : alloyRlpHeapMultiLib.CodeLoaded heapMpl s0.mem)
    (hx8 : s0.readReg64 .x8 = BitVec.ofNat 64 (heapU8WireList values ++ 0 :: rest).length)
    (hx21 : s0.readReg64 .x21 = BitVec.ofNat 64 length) :
    SepWP (heapPC12.rebase heapPl12.base (fun _ => none)) (heapPl12.base + 708#64) s0
      (heapU8LoopLocals s0.sp p data capacity length (heapU8WireList values ++ 0 :: rest).length ∗
        pointsToBytesRO p ((heapU8WireList values ++ 0 :: rest).map UInt8.toBitVec) ∗
        memRegion (data + BitVec.ofNat 64 length) values.length)
      (sepPost (fun sf =>
        sf.readReg64 .x19 = s0.readReg64 .x19 ∧ heapU8CleanupStable s0 sf)
        (heapU8LoopLocals s0.sp (p + BitVec.ofNat 64 (heapU8WireList values).length)
          data capacity (length + values.length) (0 :: rest).length ∗
          pointsToBytesRO p ((heapU8WireList values ++ 0 :: rest).map UInt8.toBitVec) ∗
          pointsToBytes (data + BitVec.ofNat 64 length) (values.map UInt8.toBitVec))) := by
  apply MultiPlacedLib.seq_codeLoaded (mid := heapPl12.base + 380#64) hcl
  refine SepWP.bind_sepPost
    (heapVecU8_prefix values (0 :: rest) p data capacity length s0 (by simp)
      hroom hcap hb hpc hrun hsp hcl hx8 hx21) (F := emp) (by sep_frame) ?_
  intro sm hpcm hrunm hm
  rcases hm with ⟨_, _, hstable⟩
  have hspm := hstable.1
  have h19 := hstable.2.2.2.2.1
  apply SepWP.done hpcm hrunm
  intro _
  refine SepWP.done_sepPost
    (heapVecU8_item_zero_error sm (p + BitVec.ofNat 64 (heapU8WireList values).length)
      data capacity (length + values.length) rest hpcm hrunm
      (by simpa only [State.spAligned, hspm] using hsp))
    (F := pointsToBytesRO p ((heapU8WireList values).map UInt8.toBitVec) ∗
      pointsToBytes (data + BitVec.ofNat 64 length) (values.map UInt8.toBitVec))
    (by rw [hspm, List.map_append, pointsToBytesRO_append]
        simp only [List.length_map]
        sep_frame) ?_ ?_
  · intro sf _ _ hf
    exact ⟨hf.1.trans h19,
      heapU8CleanupStable_trans (heapU8CleanupStable_of_item hstable) hf.2⟩
  · simp only [hspm, List.map_append, pointsToBytesRO_append, List.length_map]
    sep_entail

end CaseStudies.AlloyRlp.Proofs
