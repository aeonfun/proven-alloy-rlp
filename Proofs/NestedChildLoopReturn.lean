module

public import CaseStudies.AlloyRlp.Proofs.NestedChildReturn

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Arbitrary successful child payload through the real Rust ABI return,
within existing capacity. Storage tokens, cursor and outside bytes can stay
framed; canonical input shape follows from the reviewed decoder. -/
theorem nestedChild_loop_return [RlpTierCHeapPlaced] (entry s0 : State)
    (bytes values existing : List UInt8) (p out data : BitVec 64)
    (capacity : Nat)
    (ho : decodeUIntItems 1 bytes.length bytes = .ok (values.map UInt8.toNat))
    (hne : values ≠ []) (hroom : existing.length + values.length ≤ capacity)
    (hcap : capacity < 2^63) (hb : bytes.length < 2^64)
    (hpc : s0.pc = nestedChildPl10.base + 400#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem)
    (hx0 : s0.readReg64 .x0 = out)
    (hx8 : s0.readReg64 .x8 = BitVec.ofNat 64 bytes.length)
    (hx22 : s0.readReg64 .x22 = BitVec.ofNat 64 existing.length)
    (hx23 : s0.readReg64 .x23 = entry.readReg64 .x23)
    (hx24 : s0.readReg64 .x24 = entry.readReg64 .x24)
    (hx25 : s0.readReg64 .x25 = entry.readReg64 .x25)
    (hx26 : s0.readReg64 .x26 = entry.readReg64 .x26)
    (hx27 : s0.readReg64 .x27 = entry.readReg64 .x27)
    (hx28 : s0.readReg64 .x28 = entry.readReg64 .x28)
    (hv : calleeSavedVRegs s0 = calleeSavedVRegs entry) :
    SepWP (nestedChildPC10.rebase nestedChildPl10.base (fun _ => none)) (entry.readReg64 .lr) s0
      (heapU8LoopLocals s0.sp p data capacity existing.length bytes.length ∗
        pointsToBytesRO p (bytes.map UInt8.toBitVec) ∗
        pointsToBytes data (existing.map UInt8.toBitVec) ∗
        memRegion (data + BitVec.ofNat 64 existing.length) (capacity - existing.length) ∗
        memRegion (s0.sp + 40#64) 40 ∗ nestedChildSaved s0.sp entry ∗ memRegion out 32)
      (sepPost (fun sf =>
        sf.sp = s0.sp + 128#64 ∧
          CalleeSavedPreserved entry sf ∧ MallocngProcPreserved s0 sf)
        (memRegion s0.sp 128 ∗
          pointsToBytesRO p (bytes.map UInt8.toBitVec) ∗
          pointsToBytes data ((existing ++ values).map UInt8.toBitVec) ∗
          memRegion (data + BitVec.ofNat 64 (existing.length + values.length))
            (capacity - (existing.length + values.length)) ∗
          nestedChildOk out data capacity (existing.length + values.length))) := by
  have hsplit : capacity - existing.length =
      values.length + (capacity - (existing.length + values.length)) := by omega
  wp_conv_pre =>
    rw [hsplit, memRegion_split (data + BitVec.ofNat 64 existing.length)
      values.length (capacity - (existing.length + values.length)) (by omega)]
  apply MultiPlacedLib.seq_codeLoaded (mid := nestedChildPl10.base + 596#64) hcl
  refine SepWP.bind_sepPost
    (nestedChild_loop_of_decode bytes values p data capacity existing.length s0 ho hne hroom
      (by omega) hb hpc hrun hsp hcl hx8 hx22)
    (F := pointsToBytes data (existing.map UInt8.toBitVec) ∗
      memRegion (data + BitVec.ofNat 64 existing.length + BitVec.ofNat 64 values.length)
        (capacity - (existing.length + values.length)) ∗
      memRegion (s0.sp + 40#64) 40 ∗ nestedChildSaved s0.sp entry ∗ memRegion out 32)
    (by sep_frame) ?_
  intro sm hpcm hrunm hregs
  rcases hregs with ⟨hx22m, hstable⟩
  apply SepWP.done hpcm hrunm
  intro _
  rcases hstable with ⟨hspm, h0, h1, h2, h19, h21, h23, h24,
    h25, h26, h27, h28, hfp, hlr, hvm, hproc⟩
  refine SepWP.done_sepPost
    (nestedChild_return entry sm out (p + BitVec.ofNat 64 bytes.length) data capacity
      (existing.length + values.length) hpcm hrunm
      (by simpa only [State.spAligned, hspm] using hsp) (h0.trans hx0)
      (h23.trans hx23) (h24.trans hx24) (h25.trans hx25) (h26.trans hx26)
      (h27.trans hx27) (h28.trans hx28) (hvm.trans hv))
    (F := pointsToBytesRO p (bytes.map UInt8.toBitVec) ∗
      pointsToBytes data (existing.map UInt8.toBitVec) ∗
      pointsToBytes (data + BitVec.ofNat 64 existing.length) (values.map UInt8.toBitVec) ∗
      memRegion (data + BitVec.ofNat 64 existing.length + BitVec.ofNat 64 values.length)
        (capacity - (existing.length + values.length)))
    (by rw [hspm]; sep_frame) ?_ ?_
  · intro sf _ _ hf
    rcases hf with ⟨hsp', hcs, hproc'⟩
    refine ⟨by simpa only [hspm] using hsp', hcs, ?_⟩
    unfold MallocngProcPreserved at *
    simp_all
  · simp only [hspm, List.map_append, pointsToBytes_append, List.length_map]
    have hadd : data + BitVec.ofNat 64 existing.length + BitVec.ofNat 64 values.length =
        data + BitVec.ofNat 64 (existing.length + values.length) := by bv_arith
    rw [hadd]
    sep_entail


end CaseStudies.AlloyRlp.Proofs
