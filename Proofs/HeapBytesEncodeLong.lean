module

public import CaseStudies.AlloyRlp.Proofs.HeapBytesEncodeWrite

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 12000000
set_option Elab.async false

/-- All long length widths. Both the header and payload memcpy calls are
proved over the stock machine code; exact capacity excludes both reserves. -/
theorem heapBytesEncode_pure_write_long [RlpHeapPlaced] (s0 : State)
    (bytes : List UInt8) (p data : BitVec 64)
    (hs : 56 ≤ bytes.length) (hb : bytes.length < 2^59)
    (hne : data ≠ 0#64)
    (hpc : s0.pc = heapPl13.base + 104#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hfp : s0.readReg64 .fp = s0.sp + 32#64)
    (hcl : alloyRlpHeapMultiLib.CodeLoaded heapMpl s0.mem)
    (hx0 : s0.readReg64 .x0 = data)
    (hx20 : s0.readReg64 .x20 = BitVec.ofNat 64 bytes.length)
    (hx21 : s0.readReg64 .x21 = p)
    (hx22 : s0.readReg64 .x22 = BitVec.ofNat 64 (encodeBytes bytes).length) :
    SepWP (heapPurePC13.rebase heapPl13.base (fun _ => none))
      (heapPl13.base + 196#64) s0
      (inputBytes p bytes ∗ memRegion data (encodeBytes bytes).length ∗
        memRegion s0.sp 32 ∗ memRegion (s0.sp + 56#64) 8)
      (sepPost (fun sf => heapBytesEncodeWritten s0 sf data
          ((encodeBytes bytes).length - bytes.length))
        (inputBytes p bytes ∗ pointsToBytes data ((encodeBytes bytes).map UInt8.toBitVec) ∗
          memRegion s0.sp 32 ∗ memRegion (s0.sp + 56#64) 8)) := by
  let size := BitVec.ofNat 64 bytes.length
  have hv : size.toNat = bytes.length := by dsimp only [size]; bv_arith
  have hn : size.toNat ≠ 0 := by omega
  have hl : bytes.length.log2 < 64 := (Nat.log2_lt (by omega)).2 (by omega)
  let k := 7 - bytes.length.log2 / 8
  have hk : k ≤ 7 := by omega
  have hshift : size.clz >>> 3 = BitVec.ofNat 64 k := by
    simpa only [hv] using clz_bytes size hn
  dsimp only [size] at hshift
  have hwidth : bytes.length.log2 / 8 + 1 = 8 - k := by dsimp only [k]; omega
  have hlength : (encodeBytes bytes).length = 9 - k + bytes.length := by
    rw [encodeBytes_not_one bytes (by omega), List.length_append]
    change headerLength _ + _ = _
    rw [headerLength_long false bytes.length hs]
    omega
  have hmodel : (encodeBytes bytes).map UInt8.toBitVec =
      BitVec.ofNat 8 (183 + (8 - k)) ::
        ((unpack64 (rev64 size)).drop k ++ bytes.map UInt8.toBitVec) := by
    rw [encodeBytes_not_one bytes (by omega), List.map_append]
    have hm := encodeHeader_long_bytes false size (by omega)
    simp only [Bool.false_eq_true, ↓reduceIte, hv, hwidth] at hm
    rw [hm]
    rfl
  have hcmp : (56#64).ule (BitVec.ofNat 64 bytes.length) = true := by bv_arith
  have hfithead : (8#64 - BitVec.ofNat 64 k).ule
      (BitVec.ofNat 64 (9 - k + bytes.length) - 1#64) = true := by bv_arith
  have hfitbody : (BitVec.ofNat 64 bytes.length).ule
      (BitVec.ofNat 64 (9 - k + bytes.length) - (1#64 + (8#64 - BitVec.ofNat 64 k))) =
      true := by bv_arith
  simp only [Reg.x0, Reg.x20, Reg.x21, Reg.x22, Reg.fp] at hx0 hx20 hx21 hx22 hfp
  unfold heapBytesEncodeWritten heapBytesEncodeStable MallocngProcPreserved
  simp only [inputBytes]
  simp only [hlength] at *
  wp_conv_pre => rw [show 9 - k + bytes.length = 1 + (8 - k + bytes.length) by omega,
    memRegion_split data 1 (8 - k + bytes.length) (by omega),
    memRegion_split (data + 1#64) (8 - k) bytes.length (by omega)]
  wp_cut_codeLoaded
  wp_steps
  repeat' (wp_step; wp_steps)
  apply SepWP.done
  · wp_norm_lhs
  · wp_norm_lhs
  intro hcl_header
  have hsrclen : (unpack64 (rev64 size)).length = 8 := rfl
  have hdl : ((unpack64 (rev64 size)).drop k).length = 8 - k := by
    rw [List.length_drop, hsrclen]
  have hsource := pointsToBytes_take_drop (s0.sp + 56#64) k (unpack64 (rev64 size))
    (by rw [hsrclen]; omega)
  wp_conv_pre => rw [pointsTo64_eq_pointsToBytes (s0.sp + 56#64) (rev64 size), hsource]
  apply MultiPlacedLib.seq_codeLoaded (mid := heapPl13.base + 352#64) hcl_header
  wp_call heapBytesEncode_pure_memcpy
    (data + 1#64, s0.sp + 56#64 + BitVec.ofNat 64 k, (unpack64 (rev64 size)).drop k)
  simp only [ProofLib.StdStartup.StdStatePreserved] at *
  apply SepWP.done
  · wp_norm_lhs
  · wp_norm_lhs
  intro hcl_payload
  wp_cut_codeLoaded
  wp_steps
  repeat' (wp_step; wp_steps)
  apply SepWP.done
  · wp_norm_lhs
  · wp_norm_lhs
  intro hcl_body
  apply SepWP.bytes_join (s0.sp + 56#64) (s0.sp + 56#64 + BitVec.ofNat 64 k)
    (unpack64 (rev64 size))
    (xs := (unpack64 (rev64 size)).take k) (ys := (unpack64 (rev64 size)).drop k)
    (hb := by simp only [List.length_take, hsrclen]; congr 2; omega)
    (heq := List.take_append_drop k (unpack64 (rev64 size)))
  apply SepWP.bytes_memRegion (s0.sp + 56#64) 8 (hn := hsrclen)
  have hbl : (bytes.map UInt8.toBitVec).length = bytes.length := by simp
  wp_call heapBytesEncode_pure_memcpyRO
    (data + 1#64 + BitVec.ofNat 64 (8 - k), p, bytes.map UInt8.toBitVec)
  simp only [ProofLib.StdStartup.StdStatePreserved] at *
  wp_conv_pre => rw [bytes_long_prefix k hk]
  simp only [hmodel, pointsToBytes_cons, pointsToBytes_append, hdl, inputBytes,
    hlength, BitVec.ofNat_add]
  rw [memRegion_split s0.sp 8 24 (by decide),
    memRegion_split (s0.sp + 8#64) 8 16 (by decide),
    memRegion_split (s0.sp + 8#64 + 8#64) 8 8 (by decide)]
  wp_done

end CaseStudies.AlloyRlp.Proofs
