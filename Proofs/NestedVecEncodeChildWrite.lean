module

public import CaseStudies.AlloyRlp.Proofs.NestedVecEncodeChildSize

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

set_option maxHeartbeats 8000000
set_option Elab.async false

theorem encodeVecU8_payload (values : List UInt8) :
    encodeVecU8 values = encodeHeader ⟨true, byteListPayloadLength values⟩ ++ byteListPayload values := by
  change encodeHeader ⟨true, (byteListPayload values).length⟩ ++ byteListPayload values = _
  rw [byteListPayload_length]

/-- Complete actual nonempty child output: canonical list header, real
stock long-header memcpy where needed, then arbitrary-byte integer payload.
No child-length or wire-shape restriction is assumed. -/
theorem nestedVec_encode_child_write [RlpTierCHeapPlaced] (s0 : State)
    (values : List UInt8) (p data : BitVec 64) (capacity used : Nat)
    (hne : values ≠ []) (hb : values.length < 2^64)
    (hpay : byteListPayloadLength values < 2^64) (hcap : capacity < 2^64)
    (hfit : used + (encodeVecU8 values).length ≤ capacity)
    (hpc : s0.pc = nestedPl15.base + 672#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hfp : s0.readReg64 .fp = s0.sp + 80#64)
    (hx20 : s0.readReg64 .x20 = p) (hx21 : s0.readReg64 .x21 = BitVec.ofNat 64 used)
    (hx22 : s0.readReg64 .x22 = BitVec.ofNat 64 (byteListPayloadLength values))
    (hx27 : s0.readReg64 .x27 = 129#64)
    (hx28 : s0.readReg64 .x28 = BitVec.ofNat 64 values.length)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem) :
    SepWP (nestedPC15.rebase nestedPl15.base (fun _ => none)) (nestedPl15.base + 612#64) s0
      (pointsToBytes p (values.map UInt8.toBitVec) ∗
        ((s0.sp + 48#64) ↦₆₄ BitVec.ofNat 64 capacity) ∗ ((s0.sp + 56#64) ↦₆₄ data) ∗
        ((s0.sp + 64#64) ↦₆₄ BitVec.ofNat 64 used) ∗ memRegion (s0.sp + 72#64) 8 ∗
        memRegion (data + BitVec.ofNat 64 used) (encodeVecU8 values).length)
      (sepPost (fun sf => ProofLib.NonSyscallPreserved s0 sf ∧
        sf.readReg64 .x21 = BitVec.ofNat 64 (used + (encodeVecU8 values).length) ∧
        nestedEncodeChildStable s0 sf)
        (pointsToBytes p (values.map UInt8.toBitVec) ∗
          ((s0.sp + 48#64) ↦₆₄ BitVec.ofNat 64 capacity) ∗ ((s0.sp + 56#64) ↦₆₄ data) ∗
          ((s0.sp + 64#64) ↦₆₄ BitVec.ofNat 64 (used + (encodeVecU8 values).length)) ∗
          memRegion (s0.sp + 72#64) 8 ∗
          pointsToBytes (data + BitVec.ofNat 64 used) ((encodeVecU8 values).map UInt8.toBitVec))) := by
  have hheader := nestedVec_encode_child_header s0 data (byteListPayloadLength values) capacity used
    hpay hcap (by rw [encodeVecU8_length] at hfit; omega) hpc hrun hsp hfp hx21 hx22 hcl
  refine SepWP.bind_sepPost hheader
    (F := pointsToBytes p (values.map UInt8.toBitVec) ∗
      memRegion (data + BitVec.ofNat 64 (used + headerLength ⟨true, byteListPayloadLength values⟩))
        (byteListPayloadLength values)) ?_ ?_
  · rw [encodeVecU8_length,
      memRegion_split (data + BitVec.ofNat 64 used) (headerLength ⟨true, byteListPayloadLength values⟩)
        (byteListPayloadLength values) (by rw [encodeVecU8_length] at hfit; omega)]
    have ha : data + BitVec.ofNat 64 used + BitVec.ofNat 64 (headerLength ⟨true, byteListPayloadLength values⟩) =
        data + BitVec.ofNat 64 (used + headerLength ⟨true, byteListPayloadLength values⟩) := by bv_arith
    rw [ha]
    sep_entail
  · intro sm hpcm hrunm hm
    rcases hm with ⟨hvm, h21m, hstablem⟩
    have hspm : sm.sp = s0.sp := hstablem.2.2.1
    have hbytes := nestedEncode_lift_pure
      (pure_nestedVec_encode_bytes sm values p data capacity
        (used + headerLength ⟨true, byteListPayloadLength values⟩) hne hb hcap
        (by rw [encodeVecU8_length] at hfit; omega) hpcm hrunm
        (by simpa only [State.spAligned, hspm] using hsp)
        (by unfold nestedEncodeChildHeaderStable nestedEncodeChildStable at hstablem; simp_all)
        (hstablem.1.trans hx20) h21m
        (by unfold nestedEncodeChildHeaderStable nestedEncodeChildStable at hstablem; simp_all)
        (hstablem.2.1.trans hx28))
    refine SepWP.done_sepPost hbytes
      (F := memRegion (s0.sp + 72#64) 8 ∗
        pointsToBytes (data + BitVec.ofNat 64 used)
          ((encodeHeader ⟨true, byteListPayloadLength values⟩).map UInt8.toBitVec)) ?_ ?_ ?_
    · rw [hspm]
      sep_entail
    · intro sf _ _ hf
      rcases hf with ⟨hvf, _, _, h21f, hstablef⟩
      refine ⟨hvm.trans hvf, ?_, ?_⟩
      · rw [encodeVecU8_length]
        simpa only [Nat.add_assoc] using h21f
      · unfold nestedEncodeChildHeaderStable nestedEncodeChildStable nestedEncodeByteStable
          MallocngProcPreserved at *
        simp_all
    · rw [hspm, encodeVecU8_payload, List.map_append, pointsToBytes_append, List.length_map]
      rw [← headerLength]
      have ha : data + BitVec.ofNat 64 used + BitVec.ofNat 64 (headerLength ⟨true, byteListPayloadLength values⟩) =
          data + BitVec.ofNat 64 (used + headerLength ⟨true, byteListPayloadLength values⟩) := by bv_arith
      rw [ha, List.length_append, byteListPayload_length]
      have hhl : (encodeHeader ⟨true, byteListPayloadLength values⟩).length =
          headerLength ⟨true, byteListPayloadLength values⟩ := rfl
      simp only [hhl]
      have hs : used + headerLength ⟨true, byteListPayloadLength values⟩ + byteListPayloadLength values =
          used + (headerLength ⟨true, byteListPayloadLength values⟩ + byteListPayloadLength values) := by omega
      rw [hs]
      sep_entail

end CaseStudies.AlloyRlp.Proofs
