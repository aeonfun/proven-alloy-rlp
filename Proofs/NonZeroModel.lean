module

public import CaseStudies.AlloyRlp.Proofs.NonZeroPlaced
public import CaseStudies.AlloyRlp.Proofs.U64Model

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 ProofLib

@[simp, arm64_norm, wp_norm] theorem nz_sign31 (b : BitVec 8) :
    (BitVec.truncate 32 (BitVec.signExtend 64 b)).getLsbD 31 = b.getLsbD 7 := by
  bv_bits

@[simp, arm64_norm, wp_norm] theorem nz_sign31_ext (b : BitVec 8) :
    (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.signExtend 64 b))).getLsbD 31 =
      b.getLsbD 7 := by
  bv_bits

@[simp, arm64_norm, wp_norm] theorem nz_sign_ff (b : BitVec 8) :
    BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.signExtend 64 b)) &&& 255#64 =
      BitVec.zeroExtend 64 b := by
  bv_bits

def nonZeroDecodeSpec (mpl : Obj.MultiPlacement) (bytes initial : List UInt8) : Spec CallMemory :=
  tierCCallSpec mpl (decoderArgs bytes) bytes initial
    (fun _ => ((nonZeroFields bytes).2.2.2, fourWords (nonZeroFields bytes)))
    (initial.length = 32) 1 8

def nonZeroScalarValue {bytes : List UInt8} {value consumed error : Nat}
    (_ : scalarFields (decodeU64 bytes) = (value, 0, consumed, error)) : Nat := value

theorem nonZeroScalarValue_lt {bytes : List UInt8} {value consumed error : Nat}
    (h : scalarFields (decodeU64 bytes) = (value, 0, consumed, error)) :
    nonZeroScalarValue h < 2^64 := by
  cases hd : decodeU64 bytes with
  | error e => simp only [hd, scalarFields, Prod.mk.injEq] at h; dsimp [nonZeroScalarValue]; omega
  | ok result =>
    rcases result with ⟨n, c⟩
    simp only [hd, scalarFields, Prod.mk.injEq] at h
    have hb : n % 2^64 < 2^64 := Nat.mod_lt _ (by decide)
    dsimp [nonZeroScalarValue]
    omega

/-- Reuse the scalar wire lemmas, not a machine-code surrogate for this export.
The high word being zero bounds the value, so the machine zero test is exact. -/
theorem nonZeroFields_of_scalar {bytes : List UInt8} {value consumed error : Nat}
    (h : scalarFields (decodeU64 bytes) = (value, 0, consumed, error)) :
    nonZeroFields bytes =
      if error = 0 ∧ BitVec.ofNat 64 value = 0#64 then (0, 0, 0, 13)
      else (value, 0, consumed, error) := by
  cases hd : decodeU64 bytes with
  | error e =>
    simp only [hd, scalarFields, Prod.mk.injEq] at h
    rcases h with ⟨rfl, _, rfl, rfl⟩
    have he : e.code ≠ 0 := by
      cases e <;> simp only [DecodeError.code, RlpError.code]
      all_goals first | decide | (split <;> decide)
    simp [nonZeroFields, decodeNonZeroU64, hd, Except.mapError,
      Bind.bind, Except.bind, NonZeroError.code, he]
  | ok result =>
    rcases result with ⟨n, c⟩
    simp only [hd, scalarFields, Prod.mk.injEq] at h
    rcases h with ⟨hv, hh, rfl, rfl⟩
    have hb : n < 2^64 := (Nat.div_eq_zero_iff.mp hh).resolve_left (by decide)
    have hn : n = value := by simpa [Nat.mod_eq_of_lt hb] using hv
    rw [← hn]
    have hz : BitVec.ofNat 64 n = 0#64 ↔ n = 0 := by
      constructor
      · intro he
        have ht := congrArg BitVec.toNat he
        simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb] using ht
      · rintro rfl; rfl
    by_cases hzero : n = 0 <;>
      simp [nonZeroFields, decodeNonZeroU64, hd, Except.mapError,
        Bind.bind, Except.bind, NonZeroError.code, hz, hzero]

end CaseStudies.AlloyRlp.Proofs
