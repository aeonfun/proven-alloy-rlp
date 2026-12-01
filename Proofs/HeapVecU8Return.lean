module

public import CaseStudies.AlloyRlp.Proofs.HeapVecU8Canonical

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

theorem heap_record_success (out data : BitVec 64) (capacity length consumed : Nat)
    (payload : List UInt8) :
    pointsToBytes out ((heapRecord data.toNat capacity
      ⟨payload, length, consumed, 0⟩).map UInt8.toBitVec) =
      (out ↦₆₄ data) ∗ ((out + 8#64) ↦₆₄ BitVec.ofNat 64 length) ∗
      ((out + 16#64) ↦₆₄ BitVec.ofNat 64 capacity) ∗
      ((out + 24#64) ↦₆₄ BitVec.ofNat 64 consumed) ∗ ((out + 32#64) ↦₆₄ 0#64) := by
  simp only [heapRecord, ↓reduceIte, List.map_append, pointsToBytes_append,
    List.length_append, List.length_map, wordLE_length]
  simp only [wordLE_bytes, ← pointsTo64_eq_pointsToBytes, BitVec.ofNat_toNat,
    Nat.reduceAdd]
  ac_rfl

/-- The eight words actually saved by the block-12 prologue. -/
def heapU8SavedRegs (sp : BitVec 64) (entry : State) : SepProp :=
  ((sp + 64#64) ↦₆₄ entry.readReg64 .fp) ∗
    ((sp + 72#64) ↦₆₄ entry.readReg64 .lr) ∗
    ((sp + 80#64) ↦₆₄ entry.readReg64 .x24) ∗
    ((sp + 88#64) ↦₆₄ entry.readReg64 .x23) ∗
    ((sp + 96#64) ↦₆₄ entry.readReg64 .x22) ∗
    ((sp + 104#64) ↦₆₄ entry.readReg64 .x21) ∗
    ((sp + 112#64) ↦₆₄ entry.readReg64 .x20) ∗
    ((sp + 120#64) ↦₆₄ entry.readReg64 .x19)

/-- Actual success epilogue, starting at the item loop's existing PC576
cutpoint. The allocation, initialized bytes and allocator environment remain
in the caller's frame; this theorem only transfers the raw parts to HeapOut
and recovers the entire 128-byte stack frame and the saved ABI registers. -/
theorem heapVecU8_return [RlpHeapPlaced] (entry s0 : State)
    (out cursor data : BitVec 64) (capacity length total suffix : Nat)
    (payload : List UInt8) (hcap : capacity < 2^63) (hcount : suffix ≤ total)
    (hpc : s0.pc = heapPl12.base + 576#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hx1 : s0.readReg64 .x1 = BitVec.ofNat 64 total)
    (hx2 : s0.readReg64 .x2 = out)
    (hx20 : s0.readReg64 .x20 = BitVec.ofNat 64 suffix)
    (hx21 : s0.readReg64 .x21 = BitVec.ofNat 64 length)
    (hx25 : s0.readReg64 .x25 = entry.readReg64 .x25)
    (hx26 : s0.readReg64 .x26 = entry.readReg64 .x26)
    (hx27 : s0.readReg64 .x27 = entry.readReg64 .x27)
    (hx28 : s0.readReg64 .x28 = entry.readReg64 .x28)
    (hv : calleeSavedVRegs s0 = calleeSavedVRegs entry) :
    SepWP (heapPC12.rebase heapPl12.base (fun _ => none)) (entry.readReg64 .lr) s0
      (heapU8LoopLocals s0.sp cursor data capacity length 0 ∗
        memRegion (s0.sp + 40#64) 24 ∗ heapU8SavedRegs s0.sp entry ∗ memRegion out 40)
      (sepPost (fun sf =>
        sf.readReg64 .x0 = 0#64 ∧ sf.sp = s0.sp + 128#64 ∧
          CalleeSavedPreserved entry sf ∧ MallocngProcPreserved s0 sf)
        (memRegion s0.sp 128 ∗
          pointsToBytes out ((heapRecord data.toNat capacity
            ⟨payload, length, total - suffix, 0⟩).map UInt8.toBitVec))) := by
  have hsentinel : BitVec.ofNat 64 capacity + 1#64 ≠ 0#64 := by bv_arith
  have hconsumed : BitVec.ofNat 64 total - BitVec.ofNat 64 suffix =
      BitVec.ofNat 64 (total - suffix) := by bv_arith
  simp only [Reg.x1, Reg.x2, Reg.x20, Reg.x21, Reg.x25, Reg.x26, Reg.x27, Reg.x28]
    at hx1 hx2 hx20 hx21 hx25 hx26 hx27 hx28
  wp_conv_pre =>
    rw [memRegion_split out 8 32 (by decide),
      memRegion_split (out + 8#64) 8 24 (by decide),
      memRegion_split (out + 8#64 + 8#64) 8 16 (by decide),
      memRegion_split (out + 8#64 + 8#64 + 8#64) 8 8 (by decide)]
  simp only [memRegion_eight, sepExists_sepConj_left, sepExists_sepConj_right]
  repeat' (apply SepWP.exists_elim; intro)
  unfold heapU8LoopLocals heapU8SavedRegs
  wp_steps
  rw [heap_record_success,
    memRegion_split s0.sp 8 120 (by decide),
    memRegion_split (s0.sp + 8#64) 8 112 (by decide),
    memRegion_split (s0.sp + 8#64 + 8#64) 8 104 (by decide),
    memRegion_split (s0.sp + 8#64 + 8#64 + 8#64) 8 96 (by decide),
    memRegion_split (s0.sp + 8#64 + 8#64 + 8#64 + 8#64) 8 88 (by decide)]
  unfold CalleeSavedPreserved MallocngProcPreserved
  wp_done

/-- Close the previously verified non-growing loop through the real return.
The old initialized prefix and all unused capacity survive. An allocation
ownership token can be framed without inspecting or replacing the allocator. -/
theorem heapVecU8_loop_return [RlpHeapPlaced] (entry s0 : State)
    (bytes values existing : List UInt8) (p out data : BitVec 64)
    (capacity total suffix : Nat)
    (ho : decodeUIntItems 1 bytes.length bytes = .ok (values.map UInt8.toNat))
    (hne : values ≠ []) (hroom : existing.length + values.length ≤ capacity)
    (hcap : capacity < 2^63) (hb : bytes.length < 2^64) (hcount : suffix ≤ total)
    (hpc : s0.pc = heapPl12.base + 380#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hcl : alloyRlpHeapMultiLib.CodeLoaded heapMpl s0.mem)
    (hx1 : s0.readReg64 .x1 = BitVec.ofNat 64 total)
    (hx2 : s0.readReg64 .x2 = out)
    (hx8 : s0.readReg64 .x8 = BitVec.ofNat 64 bytes.length)
    (hx20 : s0.readReg64 .x20 = BitVec.ofNat 64 suffix)
    (hx21 : s0.readReg64 .x21 = BitVec.ofNat 64 existing.length)
    (hx25 : s0.readReg64 .x25 = entry.readReg64 .x25)
    (hx26 : s0.readReg64 .x26 = entry.readReg64 .x26)
    (hx27 : s0.readReg64 .x27 = entry.readReg64 .x27)
    (hx28 : s0.readReg64 .x28 = entry.readReg64 .x28)
    (hv : calleeSavedVRegs s0 = calleeSavedVRegs entry) :
    SepWP (heapPC12.rebase heapPl12.base (fun _ => none)) (entry.readReg64 .lr) s0
      (heapU8LoopLocals s0.sp p data capacity existing.length bytes.length ∗
        pointsToBytesRO p (bytes.map UInt8.toBitVec) ∗
        pointsToBytes data (existing.map UInt8.toBitVec) ∗
        memRegion (data + BitVec.ofNat 64 existing.length) (capacity - existing.length) ∗
        memRegion (s0.sp + 40#64) 24 ∗ heapU8SavedRegs s0.sp entry ∗ memRegion out 40)
      (sepPost (fun sf =>
        sf.readReg64 .x0 = 0#64 ∧ sf.sp = s0.sp + 128#64 ∧
          CalleeSavedPreserved entry sf ∧ MallocngProcPreserved s0 sf)
        (memRegion s0.sp 128 ∗
          pointsToBytesRO p (bytes.map UInt8.toBitVec) ∗
          pointsToBytes data ((existing ++ values).map UInt8.toBitVec) ∗
          memRegion (data + BitVec.ofNat 64 (existing.length + values.length))
            (capacity - (existing.length + values.length)) ∗
          pointsToBytes out ((heapRecord data.toNat capacity
            ⟨existing ++ values, existing.length + values.length,
              total - suffix, 0⟩).map UInt8.toBitVec))) := by
  have hsplit : capacity - existing.length =
      values.length + (capacity - (existing.length + values.length)) := by omega
  wp_conv_pre =>
    rw [hsplit, memRegion_split (data + BitVec.ofNat 64 existing.length)
      values.length (capacity - (existing.length + values.length)) (by omega)]
  apply MultiPlacedLib.seq_codeLoaded (mid := heapPl12.base + 576#64) hcl
  refine SepWP.bind_sepPost
    (heapVecU8_loop_of_decode bytes values p data capacity existing.length s0 ho hne hroom
      (by omega) hb hpc hrun hsp hcl hx8 hx21)
    (F := pointsToBytes data (existing.map UInt8.toBitVec) ∗
      memRegion (data + BitVec.ofNat 64 existing.length + BitVec.ofNat 64 values.length)
        (capacity - (existing.length + values.length)) ∗
      memRegion (s0.sp + 40#64) 24 ∗ heapU8SavedRegs s0.sp entry ∗ memRegion out 40)
    (by sep_frame) ?_
  intro sm hpcm hrunm hregs
  rcases hregs with ⟨hx21m, hstable⟩
  apply SepWP.done hpcm hrunm
  intro _
  rcases hstable with ⟨hspm, h0, h1, h2, h19, h20, h22, h23,
    h25, h26, h27, h28, hfp, hlr, hvm, hproc⟩
  refine SepWP.done_sepPost
    (heapVecU8_return entry sm out (p + BitVec.ofNat 64 bytes.length) data capacity
      (existing.length + values.length) total suffix (existing ++ values) hcap hcount
      hpcm hrunm (by simpa only [State.spAligned, hspm] using hsp)
      (h1.trans hx1) (h2.trans hx2) (h20.trans hx20) hx21m
      (h25.trans hx25) (h26.trans hx26) (h27.trans hx27) (h28.trans hx28)
      (hvm.trans hv))
    (F := pointsToBytesRO p (bytes.map UInt8.toBitVec) ∗
      pointsToBytes data (existing.map UInt8.toBitVec) ∗
      pointsToBytes (data + BitVec.ofNat 64 existing.length) (values.map UInt8.toBitVec) ∗
      memRegion (data + BitVec.ofNat 64 existing.length + BitVec.ofNat 64 values.length)
        (capacity - (existing.length + values.length)))
    (by rw [hspm]; sep_frame) ?_ ?_
  · intro sf _ _ hf
    rcases hf with ⟨hret, hsp', hcs, hproc'⟩
    refine ⟨hret, by simpa only [hspm] using hsp', hcs, ?_⟩
    unfold MallocngProcPreserved at *
    simp_all
  · simp only [hspm, List.map_append, pointsToBytes_append, List.length_map]
    have hadd : data + BitVec.ofNat 64 existing.length + BitVec.ofNat 64 values.length =
        data + BitVec.ofNat 64 (existing.length + values.length) := by bv_arith
    rw [hadd]
    sep_entail

end CaseStudies.AlloyRlp.Proofs
