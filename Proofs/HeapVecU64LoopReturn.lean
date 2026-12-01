module

public import CaseStudies.AlloyRlp.Proofs.HeapVecU64Loop
public import CaseStudies.AlloyRlp.Proofs.HeapVecU64Return

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

theorem heapU64_words_payload (p : BitVec 64) (values : List Nat) :
    pointsToWords64 p (values.map (BitVec.ofNat 64)) =
      pointsToBytes p (((values.map wordLE).flatten).map UInt8.toBitVec) := by
  induction values generalizing p with
  | nil => simp [pointsToWords64_nil]
  | cons value values ih =>
    simp only [List.map_cons, List.flatten_cons, List.map_append, pointsToBytes_append,
      List.length_map, wordLE_length, pointsToWords64_cons, ih, wordLE_bytes,
      ← pointsTo64_eq_pointsToBytes, unpack64_length]

/-- The full non-growing successful continuation, for arbitrary accepted u64
items and initialized prefix: all real item instructions, exact little-endian
storage, HeapOut transfer, complete stack restoration and RET. -/
theorem heapVecU64_loop_return [RlpHeapPlaced] (entry s0 : State)
    (bytes : List UInt8) (values existing : List Nat) (p out data : BitVec 64)
    (capacity total suffix : Nat)
    (ho : decodeUIntItems 8 bytes.length bytes = .ok values)
    (hne : values ≠ []) (hroom : existing.length + values.length ≤ capacity)
    (hcap : 8 * capacity < 2^64) (hb : bytes.length < 2^64) (hcount : suffix ≤ total)
    (hpc : s0.pc = heapPl11.base + 420#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hx1 : s0.readReg64 .x1 = BitVec.ofNat 64 total)
    (hx8 : s0.readReg64 .x8 = BitVec.ofNat 64 bytes.length)
    (hx19 : s0.readReg64 .x19 = out)
    (hx21 : s0.readReg64 .x21 = BitVec.ofNat 64 suffix)
    (hx22 : s0.readReg64 .x22 = BitVec.ofNat 64 existing.length)
    (hx24 : s0.readReg64 .x24 = data)
    (hx26 : s0.readReg64 .x26 = entry.readReg64 .x26)
    (hx27 : s0.readReg64 .x27 = entry.readReg64 .x27)
    (hx28 : s0.readReg64 .x28 = entry.readReg64 .x28)
    (hv : calleeSavedVRegs s0 = calleeSavedVRegs entry) :
    SepWP (heapPC11.rebase heapPl11.base (fun _ => none)) (entry.readReg64 .lr) s0
      (heapU64LoopLocals s0.sp p data capacity existing.length bytes.length ∗ inputBytes p bytes ∗
        pointsToWords64 data (existing.map (BitVec.ofNat 64)) ∗
        memRegion (data + BitVec.ofNat 64 (8 * existing.length)) (8 * (capacity - existing.length)) ∗
        memRegion (s0.sp + 40#64) 24 ∗ heapU64SavedRegs s0.sp entry ∗ memRegion out 40)
      (sepPost (fun sf =>
        sf.readReg64 .x0 = 0#64 ∧ sf.sp = s0.sp + 144#64 ∧
          CalleeSavedPreserved entry sf ∧ MallocngProcPreserved s0 sf)
        (memRegion s0.sp 144 ∗ inputBytes p bytes ∗
          pointsToBytes data ((((existing ++ values).map wordLE).flatten).map UInt8.toBitVec) ∗
          memRegion (data + BitVec.ofNat 64 (8 * (existing.length + values.length)))
            (8 * (capacity - (existing.length + values.length))) ∗
          pointsToBytes out ((heapRecord data.toNat capacity
            ⟨((existing ++ values).map wordLE).flatten, existing.length + values.length,
              total - suffix, 0⟩).map UInt8.toBitVec))) := by
  have hsplit : 8 * (capacity - existing.length) =
      8 * values.length + 8 * (capacity - (existing.length + values.length)) := by omega
  have hdata : data + BitVec.ofNat 64 (8 * existing.length) + BitVec.ofNat 64 (8 * values.length) =
      data + BitVec.ofNat 64 (8 * (existing.length + values.length)) := by bv_arith
  wp_conv_pre => rw [hsplit, memRegion_split _ (8 * values.length)
    (8 * (capacity - (existing.length + values.length))) (by omega)]
  refine SepWP.bind_sepPost
    (heapVecU64_loop bytes values p data capacity existing.length s0 ho hne hroom hcap hb
      hpc hrun hsp hx8 hx22 hx24)
    (F := pointsToWords64 data (existing.map (BitVec.ofNat 64)) ∗
      memRegion (data + BitVec.ofNat 64 (8 * existing.length) + BitVec.ofNat 64 (8 * values.length))
        (8 * (capacity - (existing.length + values.length))) ∗
      memRegion (s0.sp + 40#64) 24 ∗ heapU64SavedRegs s0.sp entry ∗ memRegion out 40)
    (by sep_frame) ?_
  intro sm hpcm hrunm hm
  rcases hm with ⟨h22m, hstable⟩
  rcases hstable with ⟨hspm, h0m, h1m, h2m, h19m, h20m, h21m, h23m, h24m,
    h26m, h27m, h28m, hfpm, hlrm, hvm, hprocm⟩
  refine SepWP.done_sepPost
    (heapVecU64_return entry sm out (p + BitVec.ofNat 64 bytes.length) data capacity
      (existing.length + values.length) total suffix ((existing ++ values).map wordLE).flatten
      (by omega) hcount hpcm hrunm (by simpa only [State.spAligned, hspm] using hsp)
      (h1m.trans hx1) (h19m.trans hx19) (h21m.trans hx21) h22m
      (h26m.trans hx26) (h27m.trans hx27) (h28m.trans hx28) (hvm.trans hv))
    (F := inputBytes p bytes ∗ pointsToWords64 data (existing.map (BitVec.ofNat 64)) ∗
      pointsToWords64 (data + BitVec.ofNat 64 (8 * existing.length)) (values.map (BitVec.ofNat 64)) ∗
      memRegion (data + BitVec.ofNat 64 (8 * (existing.length + values.length)))
        (8 * (capacity - (existing.length + values.length))))
    (by rw [hspm, hdata]; sep_frame) ?_ ?_
  · intro sf _ _ hf
    refine ⟨hf.1, by simpa only [hspm] using hf.2.1, hf.2.2.1, ?_⟩
    unfold MallocngProcPreserved at *
    simp_all
  · rw [hspm, ← heapU64_words_payload]
    simp only [List.map_append, pointsToWords64_append, List.length_map]
    sep_entail

end CaseStudies.AlloyRlp.Proofs
