module

public import CaseStudies.AlloyRlp.Proofs.NestedChildItem

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

theorem nestedChildItemStable_trans {s0 sm sf : State}
    (hm : nestedChildItemStable s0 sm) (hf : nestedChildItemStable sm sf) :
    nestedChildItemStable s0 sf := by
  unfold nestedChildItemStable MallocngProcPreserved at *
  simp_all

/-- Successful nonempty item loop in the real decoder, when the current
allocation has room for the entire remaining payload. Existing initialized
bytes, spare bytes and the allocator token may all be kept in the frame. -/
theorem nestedChild_loop [RlpTierCHeapPlaced] (values : List UInt8)
    (p data : BitVec 64) (capacity length : Nat) (s0 : State)
    (hne : values ≠ []) (hroom : length + values.length ≤ capacity)
    (hcap : capacity < 2^64) (hb : (heapU8WireList values).length < 2^64)
    (hpc : s0.pc = nestedChildPl10.base + 400#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem)
    (hx8 : s0.readReg64 .x8 = BitVec.ofNat 64 (heapU8WireList values).length)
    (hx22 : s0.readReg64 .x22 = BitVec.ofNat 64 length) :
    SepWP (nestedChildPC10.rebase nestedChildPl10.base (fun _ => none)) (nestedChildPl10.base + 596#64) s0
      (heapU8LoopLocals s0.sp p data capacity length (heapU8WireList values).length ∗
        pointsToBytesRO p ((heapU8WireList values).map UInt8.toBitVec) ∗
        memRegion (data + BitVec.ofNat 64 length) values.length)
      (sepPost (fun sf =>
        sf.readReg64 .x22 = BitVec.ofNat 64 (length + values.length) ∧ nestedChildItemStable s0 sf)
        (heapU8LoopLocals s0.sp (p + BitVec.ofNat 64 (heapU8WireList values).length)
          data capacity (length + values.length) 0 ∗
          pointsToBytesRO p ((heapU8WireList values).map UInt8.toBitVec) ∗
          pointsToBytes (data + BitVec.ofNat 64 length) (values.map UInt8.toBitVec))) := by
  induction values generalizing p length s0 with
  | nil => exact False.elim (hne rfl)
  | cons value values ih =>
    have hroom' : length < capacity := by simp only [List.length_cons] at hroom; omega
    have htail : length + 1 + values.length ≤ capacity := by
      simp only [List.length_cons] at hroom; omega
    have hbound : 1 + values.length ≤ 2^64 := by
      simp only [List.length_cons] at hroom; omega
    wp_conv_pre =>
      rw [List.length_cons, show values.length + 1 = 1 + values.length by omega,
        memRegion_split (data + BitVec.ofNat 64 length)
        1 values.length hbound]
    apply MultiPlacedLib.seq_codeLoaded
      (mid := nestedChildPl10.base + (if (heapU8WireList values).length = 0 then 596#64 else 400#64)) hcl
    refine SepWP.bind_sepPost
      (nestedChild_item value (heapU8WireList values) p data capacity length s0 hroom' hcap
        (by simpa only [heapU8WireList_cons] using hb) hpc hrun hsp
        (by simpa only [heapU8WireList_cons] using hx8) hx22)
      (F := memRegion (data + BitVec.ofNat 64 length + 1#64) values.length)
      (by simp only [heapU8WireList_cons]; sep_frame) ?_
    intro sm hpcm hrunm hregs
    rcases hregs with ⟨hx8m, hx22m, hstable⟩
    apply SepWP.done hpcm hrunm
    intro hclm
    have hspm := hstable.1
    by_cases ht : values = []
    · subst values
      simp only [heapU8WireList_nil, List.length_nil, ↓reduceIte] at hpcm
      rcases hstable with ⟨hspm', h0, h1, h2, h19, h21, h23, h24,
        h25, h26, h27, h28, hfp, hlr, hv, hproc⟩
      unfold MallocngProcPreserved at hproc
      rcases hproc with ⟨hfs, htrace, htp, hstart, horacle, hsym, hsignal⟩
      simp only [heapU8WireList_cons, heapU8WireList_nil, List.append_nil,
        List.length_cons, List.length_nil, List.map_cons, List.map_nil,
        memRegion_zero, sepConj_emp]
      wp_done
    · have hnz : (heapU8WireList values).length ≠ 0 := by
        have hl := (heapU8WireList_length values).1
        have hp : 0 < values.length := List.length_pos_iff.mpr ht
        omega
      have hbt : (heapU8WireList values).length < 2^64 := by
        simp only [heapU8WireList_cons, List.length_append] at hb
        omega
      have hdata : data + BitVec.ofNat 64 length + 1#64 =
          data + BitVec.ofNat 64 (length + 1) := by bv_arith
      simp only [hnz, ↓reduceIte] at hpcm
      refine SepWP.done_sepPost
        (ih (p + BitVec.ofNat 64 (heapU8Wire value).length) (length + 1) sm
          ht htail hbt hpcm hrunm (by simpa only [State.spAligned, hspm] using hsp)
          hclm hx8m hx22m)
        (F := pointsToBytesRO p ((heapU8Wire value).map UInt8.toBitVec) ∗
          pointsToBytes (data + BitVec.ofNat 64 length) [value.toBitVec])
        (by rw [hspm, ← hdata, List.map_append, pointsToBytesRO_append]
            simp only [List.length_map]
            sep_frame) ?_ ?_
      · intro sf _ _ hsf
        rcases hsf with ⟨hcount, hstable'⟩
        exact ⟨by simpa only [List.length_cons, Nat.add_assoc, Nat.add_comm 1] using hcount,
          nestedChildItemStable_trans hstable hstable'⟩
      · simp only [heapU8WireList_cons, List.length_append, List.map_append,
          pointsToBytesRO_append, List.length_map, hspm, List.map_cons, pointsToBytes_cons,
          List.length_cons, pointsToBytes_nil, sepConj_emp]
        have hc : (p + BitVec.ofNat 64 (heapU8Wire value).length) +
            BitVec.ofNat 64 (heapU8WireList values).length =
              p + BitVec.ofNat 64 ((heapU8Wire value).length +
                (heapU8WireList values).length) := by bv_arith
        rw [hc, show length + 1 + values.length = length + (values.length + 1) by omega]
        rw [← hdata]
        sep_entail

theorem nestedChild_loop_of_decode [RlpTierCHeapPlaced] (bytes values : List UInt8)
    (p data : BitVec 64) (capacity length : Nat) (s0 : State)
    (ho : decodeUIntItems 1 bytes.length bytes = .ok (values.map UInt8.toNat))
    (hne : values ≠ []) (hroom : length + values.length ≤ capacity)
    (hcap : capacity < 2^64) (hb : bytes.length < 2^64)
    (hpc : s0.pc = nestedChildPl10.base + 400#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem)
    (hx8 : s0.readReg64 .x8 = BitVec.ofNat 64 bytes.length)
    (hx22 : s0.readReg64 .x22 = BitVec.ofNat 64 length) :
    SepWP (nestedChildPC10.rebase nestedChildPl10.base (fun _ => none)) (nestedChildPl10.base + 596#64) s0
      (heapU8LoopLocals s0.sp p data capacity length bytes.length ∗
        pointsToBytesRO p (bytes.map UInt8.toBitVec) ∗
        memRegion (data + BitVec.ofNat 64 length) values.length)
      (sepPost (fun sf =>
        sf.readReg64 .x22 = BitVec.ofNat 64 (length + values.length) ∧ nestedChildItemStable s0 sf)
        (heapU8LoopLocals s0.sp (p + BitVec.ofNat 64 bytes.length)
          data capacity (length + values.length) 0 ∗
          pointsToBytesRO p (bytes.map UInt8.toBitVec) ∗
          pointsToBytes (data + BitVec.ofNat 64 length) (values.map UInt8.toBitVec))) := by
  have he := heap_u8_items_canonical bytes values ho
  subst bytes
  exact nestedChild_loop values p data capacity length s0 hne hroom hcap hb hpc hrun hsp hcl hx8 hx22

end CaseStudies.AlloyRlp.Proofs
