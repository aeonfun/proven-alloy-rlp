module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawScanStart

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 12000000
set_option Elab.async false

/-- Exact three-way borrowing split: outer header, validated outer payload,
and ignored outside suffix. -/
theorem raw_input_split (input : BitVec 64) (bytes : List UInt8) (off len : Nat)
    (hb : off + len ≤ bytes.length) :
    inputBytes input bytes =
      inputBytes input (bytes.take off) ∗
      inputBytes (input + BitVec.ofNat 64 off) ((bytes.drop off).take len) ∗
      inputBytes (input + BitVec.ofNat 64 (off + len)) ((bytes.drop off).drop len) := by
  have hp : (bytes.take off).length = off := by simp only [List.length_take]; omega
  have hl : ((bytes.drop off).take len).length = len := by
    simp only [List.length_take, List.length_drop]; omega
  have hnext : input + BitVec.ofNat 64 off + BitVec.ofNat 64 len =
      input + BitVec.ofNat 64 (off + len) := by bv_arith
  conv => lhs; rw [← List.take_append_drop off bytes]
  simp only [inputBytes, List.map_append, pointsToBytesRO_append, List.length_map, hp]
  conv => lhs; rhs; rw [← List.take_append_drop len (bytes.drop off)]
  simp only [List.map_append, pointsToBytesRO_append, List.length_map, hl, hnext]

/-- Entire nonempty-list prefix through the exact first-pass item count and
cache, without allocator assumptions. -/
theorem raw_list_scan_success [RlpRawPlaced] (s0 : State) (bytes : List UInt8)
    (header : Header) (off : Nat) (spans : List (Nat × Nat))
    (ho : decodeHeader bytes = .ok (header, off)) (hl : header.list = true)
    (hn : 0 < header.payloadLength)
    (hs : rawItemSpans header.payloadLength off
      ((bytes.drop off).take header.payloadLength) = .ok spans)
    (hb : bytes.length < 2^64)
    (hx1 : s0.readReg64 .x1 = BitVec.ofNat 64 bytes.length)
    (hsp : (s0.sp &&& 15#64 == 0#64) = true)
    (hpc : s0.pc = rawPl16.base) (hrun : s0.status = .Running) :
    SepWP (rawPurePC16.rebase rawPl16.base (fun _ => none)) (rawPl16.base + 900#64) s0
      (inputBytes (s0.readReg64 .x0) bytes ∗ memRegion (s0.sp - 656#64) 656)
      (sepPost (fun sf => rawOuterRegs s0 sf bytes off header.payloadLength ∧
        sf.readReg64 .x22 = BitVec.ofNat 64 spans.length)
        (inputBytes (s0.readReg64 .x0) bytes ∗ memRegion (s0.sp - 656#64) 16 ∗
          rawScanCachePost (s0.sp - 640#64) (s0.readReg64 .x0) 0 spans ∗
          memRegion (s0.sp - 128#64) 32 ∗ rawSavedRegs (s0.sp - 96#64) s0)) := by
  have hbounds := decodeHeader_bounds bytes header off ho
  have hlen : ((bytes.drop off).take header.payloadLength).length = header.payloadLength := by
    simp only [List.length_take, List.length_drop]; omega
  have hne : (bytes.drop off).take header.payloadLength ≠ [] := by
    intro hz; rw [hz] at hlen; simp at hlen; omega
  refine SepWP.bind_sepPost (raw_scan_start s0 bytes header off ho hl hn hb hx1 hsp hpc hrun)
    (F := emp) (by sep_entail) ?_
  intro sm hpcm hrunm hm
  have h8m : sm.readReg64 .x8 = BitVec.ofNat 64 header.payloadLength := hm.2.2.1
  have h10m : sm.readReg64 .x10 = s0.sp - 640#64 := hm.2.2.2.1
  have h13m : sm.readReg64 .x13 = s0.readReg64 .x0 + BitVec.ofNat 64 off := hm.2.2.2.2.1
  have h11m : sm.readReg64 .x11 = 4294967223#64 := hm.2.2.2.2.2.1
  have h12m : sm.readReg64 .x12 = 4294967287#64 := hm.2.2.2.2.2.2
  have h22m : sm.readReg64 .x22 = BitVec.ofNat 64 0 := hm.2.1
  have hspm : (sm.sp &&& 15#64 == 0#64) = true := by
    have hsm := hm.1.1; rw [hsm]; bv_bits
  have hborrow := raw_input_split (s0.readReg64 .x0) bytes off header.payloadLength hbounds
  refine SepWP.done_sepPost
    (raw_scan_loop ((bytes.drop off).take header.payloadLength) off 0 spans
      (s0.readReg64 .x0) (s0.sp - 640#64) sm hne (by simpa only [hlen] using hs)
      (by rw [hlen]; omega) (by simpa only [hlen] using h8m) h10m h11m h12m h13m h22m hspm hpcm hrunm)
    (F := inputBytes (s0.readReg64 .x0) (bytes.take off) ∗
      inputBytes (s0.readReg64 .x0 + BitVec.ofNat 64 (off + header.payloadLength))
        ((bytes.drop off).drop header.payloadLength) ∗
      memRegion (s0.sp - 656#64) 16 ∗ memRegion (s0.sp - 128#64) 32 ∗
      rawSavedRegs (s0.sp - 96#64) s0) ?_ ?_ ?_
  · unfold rawScanStartMemory
    rw [hborrow]
    simp only [rawScanCacheTail, Nat.reduceLT, ↓reduceIte, Nat.sub_zero,
      Nat.mul_zero, BitVec.add_zero, Nat.reduceMul, sepConj_emp]
    sep_entail
  · intro sf _ _ ⟨hst, _, _, h22⟩
    refine ⟨?_, by simpa only [Nat.zero_add] using h22⟩
    unfold rawScanStartRegs rawOuterRegs rawScanCallerStable MallocngProcPreserved at *
    simp_all
  · rw [hborrow]
    sep_entail

/-- Entire nonempty-list prefix through the exact first-pass item count and
cache, without allocator assumptions. -/
theorem raw_list_scan_error [RlpRawPlaced] (s0 : State) (bytes : List UInt8)
    (header : Header) (off : Nat) (e : RlpError)
    (ho : decodeHeader bytes = .ok (header, off)) (hl : header.list = true)
    (hn : 0 < header.payloadLength)
    (hs : rawItemSpans header.payloadLength off
      ((bytes.drop off).take header.payloadLength) = .error (.header e))
    (hb : bytes.length < 2^64)
    (hx1 : s0.readReg64 .x1 = BitVec.ofNat 64 bytes.length)
    (hsp : (s0.sp &&& 15#64 == 0#64) = true)
    (hpc : s0.pc = rawPl16.base) (hrun : s0.status = .Running) :
    SepWP (rawPurePC16.rebase rawPl16.base (fun _ => none)) (rawPl16.base + rawScanErrorPC e) s0
      (inputBytes (s0.readReg64 .x0) bytes ∗ memRegion (s0.sp - 656#64) 656)
      (sepPost (fun sf => rawOuterRegs s0 sf bytes off header.payloadLength)
        (inputBytes (s0.readReg64 .x0) bytes ∗ memRegion (s0.sp - 656#64) 16 ∗
          rawScanCacheTail (s0.sp - 640#64) 0 ∗
          memRegion (s0.sp - 128#64) 32 ∗ rawSavedRegs (s0.sp - 96#64) s0)) := by
  have hbounds := decodeHeader_bounds bytes header off ho
  have hlen : ((bytes.drop off).take header.payloadLength).length = header.payloadLength := by
    simp only [List.length_take, List.length_drop]; omega
  have hne : (bytes.drop off).take header.payloadLength ≠ [] := by
    intro hz; rw [hz] at hlen; simp at hlen; omega
  refine SepWP.bind_sepPost (raw_scan_start s0 bytes header off ho hl hn hb hx1 hsp hpc hrun)
    (F := emp) (by sep_entail) ?_
  intro sm hpcm hrunm hm
  have h8m : sm.readReg64 .x8 = BitVec.ofNat 64 header.payloadLength := hm.2.2.1
  have h10m : sm.readReg64 .x10 = s0.sp - 640#64 := hm.2.2.2.1
  have h13m : sm.readReg64 .x13 = s0.readReg64 .x0 + BitVec.ofNat 64 off := hm.2.2.2.2.1
  have h11m : sm.readReg64 .x11 = 4294967223#64 := hm.2.2.2.2.2.1
  have h12m : sm.readReg64 .x12 = 4294967287#64 := hm.2.2.2.2.2.2
  have h22m : sm.readReg64 .x22 = BitVec.ofNat 64 0 := hm.2.1
  have hspm : (sm.sp &&& 15#64 == 0#64) = true := by
    have hsm := hm.1.1; rw [hsm]; bv_bits
  have hborrow := raw_input_split (s0.readReg64 .x0) bytes off header.payloadLength hbounds
  refine SepWP.done_sepPost
    (raw_scan_loop_error ((bytes.drop off).take header.payloadLength) off 0 e
      (s0.readReg64 .x0) (s0.sp - 640#64) sm hne (by simpa only [hlen] using hs)
      (by rw [hlen]; omega) (by simpa only [hlen] using h8m) h10m h11m h12m h13m h22m hspm hpcm hrunm)
    (F := inputBytes (s0.readReg64 .x0) (bytes.take off) ∗
      inputBytes (s0.readReg64 .x0 + BitVec.ofNat 64 (off + header.payloadLength))
        ((bytes.drop off).drop header.payloadLength) ∗
      memRegion (s0.sp - 656#64) 16 ∗ memRegion (s0.sp - 128#64) 32 ∗
      rawSavedRegs (s0.sp - 96#64) s0) ?_ ?_ ?_
  · unfold rawScanStartMemory
    rw [hborrow]
    simp only [rawScanCacheTail, Nat.reduceLT, ↓reduceIte, Nat.sub_zero,
      Nat.mul_zero, BitVec.add_zero, Nat.reduceMul, sepConj_emp]
    sep_entail
  · intro sf _ _ hst
    unfold rawScanStartRegs rawOuterRegs rawScanCallerStable MallocngProcPreserved at *
    simp_all
  · rw [hborrow]
    sep_entail

end CaseStudies.AlloyRlp.Proofs.Raw
