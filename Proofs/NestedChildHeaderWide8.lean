module

public import CaseStudies.AlloyRlp.Proofs.NestedChildHeaderWideTactic

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 40000000
set_option Elab.async false

/-- Every actual 8-byte long length field, followed by payload truncation
or a valid string, returns the corresponding reviewed Rust error. -/
theorem pure_nestedChild_header_long_8_error [RlpTierCHeapPlaced] (s0 : State)
    (first d0 d1 d2 d3 d4 d5 d6 d7 : UInt8) (tail : List UInt8)
    (hprefix : first.toNat = 191 ∨ first.toNat = 255) (hz : d0 ≠ 0)
    (he : first.toNat < 248 ∨ tail.length < bigEndian [d0, d1, d2, d3, d4, d5, d6, d7])
    (p out slice : BitVec 64) (hb : (first :: ([d0, d1, d2, d3, d4, d5, d6, d7] ++ tail)).length < 2^64)
    (hpc : s0.pc = nestedChildPl10.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx0 : s0.readReg64 .x0 = out)
    (hx1 : s0.readReg64 .x1 = slice) :
    SepWP (nestedChildPurePC10.rebase nestedChildPl10.base (fun _ => none)) (s0.readReg64 .lr) s0
      (inputBytes p (first :: ([d0, d1, d2, d3, d4, d5, d6, d7] ++ tail)) ∗ memRegion (s0.sp - 128#64) 128 ∗ memRegion out 32 ∗
        (slice ↦₆₄ p) ∗ ((slice + 8#64) ↦₆₄ BitVec.ofNat 64 (first :: ([d0, d1, d2, d3, d4, d5, d6, d7] ++ tail)).length))
      (sepPost (fun sf => sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧ MallocngProcPreserved s0 sf)
        (inputBytes p (first :: ([d0, d1, d2, d3, d4, d5, d6, d7] ++ tail)) ∗ memRegion (s0.sp - 128#64) 128 ∗
          nestedChildErr out (if bigEndian [d0, d1, d2, d3, d4, d5, d6, d7] ≤ tail.length then 6#64 else 2#64) ∗ memRegion slice 16)) := by
  have hd0 : 0 < d0.toNat := by
    have hn : d0.toNat ≠ 0 := by
      intro heq
      apply hz
      apply UInt8.eq_iff_toBitVec_eq.mpr
      exact BitVec.eq_of_toNat_eq heq
    omega
  have hv : 56 ≤ bigEndian [d0, d1, d2, d3, d4, d5, d6, d7] := by
    simp only [bigEndian, List.foldl_cons, List.foldl_nil, Nat.mul_zero, Nat.zero_add]
    omega
  by_cases hf : bigEndian [d0, d1, d2, d3, d4, d5, d6, d7] ≤ tail.length
  · simp only [hf, ↓reduceIte]
    have hs : first.toNat < 248 := by omega
    nested_child_long_fields_error first, [d0, d1, d2, d3, d4, d5, d6, d7], tail, 8, 6
  · simp only [hf, ↓reduceIte]
    nested_child_long_fields_error first, [d0, d1, d2, d3, d4, d5, d6, d7], tail, 8, 2

end CaseStudies.AlloyRlp.Proofs
