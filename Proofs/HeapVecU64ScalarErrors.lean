module

public import CaseStudies.AlloyRlp.Proofs.HeapVecU64ScalarModel
public import CaseStudies.AlloyRlp.Proofs.HeapVecU64Cleanup
public import CaseStudies.AlloyRlp.Proofs.HeapU64SlowPure

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Exhaustive malformed u64 classification from the independent reviewed
model: fallback, literal zero, noncanonical singleton, or leading zero. -/
theorem heap_u64_error_cases (first : UInt8) (tail : List UInt8) (e : DecodeError)
    (he : decodeUInt 8 (first :: tail) = .error e) :
    ScalarFallback 8 (first :: tail) ∨
      (first = 0 ∧ e = .header .leadingZero) ∨
      (∃ second rest, first = 129 ∧ tail = second :: rest ∧ second.toNat < 128 ∧
        e = .header .nonCanonicalSingleByte) ∨
      (∃ rest, tail = 0 :: rest ∧ 130 ≤ first.toNat ∧ first.toNat ≤ 136 ∧
        first.toNat - 128 ≤ rest.length + 1 ∧ e = .header .leadingZero) := by
  by_cases hf : ScalarFallback 8 (first :: tail)
  · exact Or.inl hf
  right
  have hsmall : first.toNat ≤ 136 := by unfold ScalarFallback at hf; omega
  have hfit (hlo : 129 ≤ first.toNat) : first.toNat - 128 ≤ tail.length := by
    unfold ScalarFallback at hf
    omega
  by_cases hz : first = 0
  · subst first
    have herr : e = .header .leadingZero := by
      simpa [decodeUInt, decodeBytes, decodeHeader, Except.mapError, Except.bind, Bind.bind]
        using he.symm
    exact Or.inl ⟨rfl, herr⟩
  right
  by_cases hl : first.toNat ≤ 128
  · have hn : 0 < first.toNat := by
      have : first.toNat ≠ 0 := fun h => hz (UInt8.toNat_inj.mp h)
      omega
    rw [heapU64_inline_one_model first tail ⟨hn, hl⟩] at he
    cases he
  have hlo : 129 ≤ first.toNat := by omega
  have hfits := hfit hlo
  cases tail with
  | nil => simp at hfits; omega
  | cons second rest =>
    by_cases hone : first.toNat = 129
    · have heq : first = 129 := UInt8.toNat_inj.mp hone
      subst first
      by_cases hs : second.toNat < 128
      · have herr : e = .header .nonCanonicalSingleByte := by
          simpa [decodeUInt, decodeBytes, decodeHeader, hs,
            Except.mapError, Except.bind, Bind.bind] using he.symm
        exact Or.inl ⟨second, rest, rfl, rfl, hs, herr⟩
      · have hz : second ≠ 0 := by intro heq; subst second; simp at hs
        have hd := heapU64_payload_model 129 [second] rest (by simp) rfl
          (by simpa using hz) (by intro b heq; have := (List.cons.inj heq).1; subst b; omega)
        simp only [List.cons_append, List.nil_append] at hd
        rw [hd] at he
        cases he
    · have hw : 130 ≤ first.toNat := by omega
      have hn : first.toNat - 128 ≠ 1 := by omega
      have hh : decodeHeader (first :: second :: rest) =
          .ok (⟨false, first.toNat - 128⟩, 1) := by
        simp [decodeHeader, show ¬first.toNat < 128 by omega,
          show first.toNat ≤ 183 by omega, hn, explicitHeader,
          show 1 + (first.toNat - 128) ≤ (first :: second :: rest).length by
            simp only [List.length_cons] at *; omega]
        all_goals simp only [List.length_cons] at hfits; omega
      have ht : ((second :: rest).take (first.toNat - 128)).head? = some second := by
        rw [List.take_cons (by omega)]; rfl
      have hlen : ((second :: rest).take (first.toNat - 128)).length ≤ 8 := by
        simp only [List.length_take]; omega
      have hle : ¬8 < min (first.toNat - 128) (rest.length + 1) := by omega
      by_cases hs : second = 0
      · subst second
        have herr : e = .header .leadingZero := by
          simpa [decodeUInt, decodeBytes, hh, ht, hle,
            Except.mapError, Except.bind, Bind.bind] using he.symm
        exact Or.inr ⟨rest, rfl, hw, hsmall, by simpa using hfits, herr⟩
      · simp [decodeUInt, decodeBytes, hh, ht, hs, hle,
          Except.mapError, Except.bind, Bind.bind] at he

/-- Literal zero reaches cleanup before any cursor update or push. -/
theorem heapVecU64_zero_error [RlpHeapPlaced] (s0 : State)
    (p data : BitVec 64) (capacity length : Nat) (rest : List UInt8)
    (hpc : s0.pc = heapPl11.base + 420#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) :
    SepWP (heapPurePC11.rebase heapPl11.base (fun _ => none)) (heapPl11.base + 268#64) s0
      (heapU64LoopLocals s0.sp p data capacity length (0 :: rest).length ∗
        inputBytes p (0 :: rest))
      (sepPost (fun sf => sf.readReg64 .x20 = s0.readReg64 .x20 ∧ heapU64CleanupStable s0 sf)
        (heapU64LoopLocals s0.sp p data capacity length (0 :: rest).length ∗
          inputBytes p (0 :: rest))) := by
  unfold heapU64LoopLocals heapU64CleanupStable MallocngProcPreserved inputBytes
  simp only [List.map_cons, pointsToBytesRO_cons]
  wp_steps
  wp_done

/-- The noncanonical 0x81 child reaches the real error cleanup branch. -/
theorem heapVecU64_besu_error [RlpHeapPlaced] (s0 : State)
    (p data : BitVec 64) (capacity length : Nat) (second : UInt8) (rest : List UInt8)
    (hs : second.toNat < 128) (hb : (129 :: second :: rest).length < 2^64)
    (hpc : s0.pc = heapPl11.base + 420#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hx8 : s0.readReg64 .x8 = BitVec.ofNat 64 (129 :: second :: rest).length) :
    SepWP (heapPurePC11.rebase heapPl11.base (fun _ => none)) (heapPl11.base + 268#64) s0
      (heapU64LoopLocals s0.sp p data capacity length (129 :: second :: rest).length ∗
        inputBytes p (129 :: second :: rest))
      (sepPost (fun sf => sf.readReg64 .x20 = 3#64 ∧ heapU64CleanupStable s0 sf)
        (heapU64LoopLocals s0.sp p data capacity length (129 :: second :: rest).length ∗
          inputBytes p (129 :: second :: rest))) := by
  have hv : second.toBitVec.toNat = second.toNat := rfl
  have hsign : (BitVec.signExtend 32 second.toBitVec).getLsbD 31 = false := by bv_bits
  have hfit : (BitVec.ofNat 64 (129 :: second :: rest).length).ule 1#64 = false := by
    simp only [List.length_cons] at *; bv_arith
  have hfitActual : (BitVec.ofNat 64 (129 :: second :: rest).length).ule
      (BitVec.zeroExtend 64 (UInt8.toBitVec 129) &&& 127#64) = false := by
    simpa using hfit
  simp only [Reg.x8] at hx8
  unfold heapU64LoopLocals heapU64CleanupStable MallocngProcPreserved inputBytes
  simp only [List.map_cons, pointsToBytesRO_cons]
  wp_steps
  wp_done

/-- Leading-zero rejection for every complete payload width two through
eight, with arbitrary existing capacity and initialized prefix. -/
theorem heapVecU64_leading_zero_error [RlpHeapPlaced] (s0 : State)
    (first : UInt8) (rest : List UInt8) (p data : BitVec 64) (capacity length : Nat)
    (hp : 130 ≤ first.toNat ∧ first.toNat ≤ 136)
    (hf : first.toNat - 128 ≤ rest.length + 1)
    (hb : (first :: 0 :: rest).length < 2^64)
    (hpc : s0.pc = heapPl11.base + 420#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hx8 : s0.readReg64 .x8 = BitVec.ofNat 64 (first :: 0 :: rest).length) :
    SepWP (heapPurePC11.rebase heapPl11.base (fun _ => none)) (heapPl11.base + 268#64) s0
      (heapU64LoopLocals s0.sp p data capacity length (first :: 0 :: rest).length ∗
        inputBytes p (first :: 0 :: rest))
      (sepPost (fun sf => sf.readReg64 .x20 = s0.readReg64 .x20 ∧ heapU64CleanupStable s0 sf)
        (heapU64LoopLocals s0.sp p data capacity length (first :: 0 :: rest).length ∗
          inputBytes p (first :: 0 :: rest))) := by
  have hv : first.toBitVec.toNat = first.toNat := rfl
  have hsign : (BitVec.signExtend 32 first.toBitVec).getLsbD 31 = true := by bv_bits
  have hbyte : BitVec.zeroExtend 64 (BitVec.signExtend 32 first.toBitVec) &&& 255#64 =
      BitVec.ofNat 64 first.toNat := by bv_bits
  have hlow : BitVec.truncate 32 (BitVec.ofNat 64 first.toNat) &&& 127#32 =
      BitVec.ofNat 32 (first.toNat - 128) := by bv_bits
  have hnz : BitVec.ofNat 32 (first.toNat - 128) ≠ 0#32 := by bv_arith
  have hbig : (8#32).ult (BitVec.ofNat 32 (first.toNat - 128)) = false := by bv_arith
  have hfit : (BitVec.ofNat 64 (first :: 0 :: rest).length).ule
      (BitVec.ofNat 64 (first.toNat - 128)) = false := by
    simp only [List.length_cons] at *; bv_arith
  have hone : BitVec.ofNat 32 (first.toNat - 128) ≠ 1#32 := by bv_arith
  have hlow64 : BitVec.zeroExtend 64 first.toBitVec &&& 127#64 =
      BitVec.ofNat 64 (first.toNat - 128) := by bv_bits
  have hbigActual : (8#64).ult (BitVec.zeroExtend 64 first.toBitVec &&& 127#64) = false := by
    rw [hlow64]; bv_arith
  have hfitActual : (BitVec.ofNat 64 (first :: 0 :: rest).length).ule
      (BitVec.zeroExtend 64 first.toBitVec &&& 127#64) = false := by
    rw [hlow64]; exact hfit
  simp only [Reg.x8] at hx8
  unfold heapU64LoopLocals heapU64CleanupStable MallocngProcPreserved inputBytes
  simp only [List.map_cons, pointsToBytesRO_cons]
  wp_steps
  wp_done

end CaseStudies.AlloyRlp.Proofs
