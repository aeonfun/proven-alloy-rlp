module

public import CaseStudies.AlloyRlp.Proofs.HeapBytesEncodeReturn

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 12000000
set_option Elab.async false

def heapBytesEncodeWritten (s0 sf : State) (data : BitVec 64) (header : Nat) : Prop :=
  sf.sp = s0.sp ∧ sf.readReg64 .fp = s0.readReg64 .fp ∧
  sf.readReg64 .x19 = s0.readReg64 .x19 ∧
  sf.readReg64 .x20 = s0.readReg64 .x20 ∧
  sf.readReg64 .x21 = s0.readReg64 .x21 ∧
  sf.readReg64 .x22 = s0.readReg64 .x22 ∧
  sf.readReg64 .x23 = data ∧ sf.readReg64 .x24 = BitVec.ofNat 64 header ∧
  heapBytesEncodeStable s0 sf

/-- Literal and short-header writing uses the real read-only-source memcpy.
The reserve call is excluded by the exact allocation request. -/
theorem heapBytesEncode_pure_write_short [RlpHeapPlaced] (s0 : State)
    (bytes : List UInt8) (p data : BitVec 64) (hs : bytes.length < 56)
    (hne : data ≠ 0#64)
    (hpc : s0.pc = heapPl13.base + 104#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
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
  simp only [Reg.x0, Reg.x20, Reg.x21, Reg.x22] at hx0 hx20 hx21 hx22
  unfold heapBytesEncodeWritten heapBytesEncodeStable MallocngProcPreserved
  simp only [inputBytes]
  by_cases hn : bytes.length = 1
  · obtain ⟨b, rfl⟩ := List.length_eq_one_iff.mp hn
    by_cases hl : b.toNat < 128
    · have hmodel : encodeBytes [b] = [b] := by simp [encodeBytes, hl]
      simp only [hmodel, inputBytes, List.map_cons, List.map_nil,
        pointsToBytesRO_cons, pointsToBytesRO_nil, sepConj_emp, List.length_cons,
        List.length_nil] at *
      wp_cut_codeLoaded
      wp_steps
      repeat' (wp_step; wp_steps)
      apply SepWP.done
      · wp_norm_lhs
      · wp_norm_lhs
      intro hcl_copy
      have hbl : [b.toBitVec].length = 1 := rfl
      wp_call heapBytesEncode_pure_memcpyRO (data, p, [b.toBitVec])
      simp only [ProofLib.StdStartup.StdStatePreserved] at *
      rw [memRegion_split s0.sp 8 24 (by decide),
        memRegion_split (s0.sp + 8#64) 8 16 (by decide),
        memRegion_split (s0.sp + 8#64 + 8#64) 8 8 (by decide)]
      wp_done
    · have hmodel : encodeBytes [b] = [129, b] := by simp [encodeBytes, hl, encodeHeader]
      simp only [hmodel, inputBytes, List.map_cons, List.map_nil,
        pointsToBytesRO_cons, pointsToBytesRO_nil, sepConj_emp, List.length_cons,
        List.length_nil] at *
      wp_conv_pre => rw [memRegion_split data 1 1 (by decide)]
      wp_cut_codeLoaded
      wp_steps
      repeat' (wp_step; wp_steps)
      apply SepWP.done
      · wp_norm_lhs
      · wp_norm_lhs
      intro hcl_copy
      have hbl : [b.toBitVec].length = 1 := rfl
      wp_call heapBytesEncode_pure_memcpyRO (data + 1#64, p, [b.toBitVec])
      simp only [ProofLib.StdStartup.StdStatePreserved] at *
      simp only [pointsToBytes_cons, pointsToBytes_nil, sepConj_emp]
      rw [memRegion_split s0.sp 8 24 (by decide),
        memRegion_split (s0.sp + 8#64) 8 16 (by decide),
        memRegion_split (s0.sp + 8#64 + 8#64) 8 8 (by decide)]
      wp_done
  · have hmodel := encodeBytes_short bytes hn hs
    have hlength : (encodeBytes bytes).length = bytes.length + 1 := by simp [hmodel]
    have hcmp : (56#64).ule (BitVec.ofNat 64 bytes.length) = false := by bv_arith
    simp only [hlength] at *
    wp_conv_pre => rw [show bytes.length + 1 = 1 + bytes.length by omega,
      memRegion_split data 1 bytes.length (by omega)]
    by_cases hz : bytes.length = 0
    · have hb0 : bytes = [] := List.eq_nil_of_length_eq_zero hz
      subst bytes
      simp only [List.length_nil] at *
      simp only [inputBytes, List.map_nil, pointsToBytesRO_nil, hmodel, List.map_cons,
        pointsToBytes_cons, pointsToBytes_nil, sepConj_emp]
      rw [memRegion_split s0.sp 8 24 (by decide),
        memRegion_split (s0.sp + 8#64) 8 16 (by decide),
        memRegion_split (s0.sp + 8#64 + 8#64) 8 8 (by decide)]
      simp only [encode_byte_ofNat, memRegion_zero, sepConj_emp]
      repeat' (first | wp_done | wp_step)
    · wp_cut_codeLoaded
      wp_steps
      repeat' (wp_step; wp_steps)
      apply SepWP.done
      · wp_norm_lhs
      · wp_norm_lhs
      intro hcl_copy
      have hbl : (bytes.map UInt8.toBitVec).length = bytes.length := by simp
      wp_call heapBytesEncode_pure_memcpyRO (data + 1#64, p, bytes.map UInt8.toBitVec)
      simp only [ProofLib.StdStartup.StdStatePreserved] at *
      simp only [hmodel, List.map_cons, pointsToBytes_cons, inputBytes]
      wp_conv_pre => rw [bytes_short_prefix bytes.length hs]
      rw [memRegion_split s0.sp 8 24 (by decide),
        memRegion_split (s0.sp + 8#64) 8 16 (by decide),
        memRegion_split (s0.sp + 8#64 + 8#64) 8 8 (by decide)]
      wp_done

end CaseStudies.AlloyRlp.Proofs
