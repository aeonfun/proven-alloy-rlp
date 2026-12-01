module

public import CaseStudies.AlloyRlp.Proofs.NestedChildHeaderWide2
public import CaseStudies.AlloyRlp.Proofs.NestedChildHeaderWide3
public import CaseStudies.AlloyRlp.Proofs.NestedChildHeaderWide4
public import CaseStudies.AlloyRlp.Proofs.NestedChildHeaderWide5
public import CaseStudies.AlloyRlp.Proofs.NestedChildHeaderWide6
public import CaseStudies.AlloyRlp.Proofs.NestedChildHeaderWide7
public import CaseStudies.AlloyRlp.Proofs.NestedChildHeaderWide8

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

/-- All actual two-through-eight-byte long length fields return exactly the
reviewed truncation or list-kind error, preserving every byte and the ABI. -/
theorem pure_nestedChild_header_long_field_error [RlpTierCHeapPlaced] (s0 : State)
    (first : UInt8) (field tail : List UInt8)
    (hw : 2 ≤ field.length ∧ field.length ≤ 8)
    (hp : first.toNat = 183 + field.length ∨ first.toNat = 247 + field.length)
    (hz : field.head? ≠ some 0)
    (he : first.toNat < 248 ∨ tail.length < bigEndian field)
    (p out slice : BitVec 64) (hb : (first :: (field ++ tail)).length < 2^64)
    (hpc : s0.pc = nestedChildPl10.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx0 : s0.readReg64 .x0 = out)
    (hx1 : s0.readReg64 .x1 = slice) :
    SepWP (nestedChildPurePC10.rebase nestedChildPl10.base (fun _ => none)) (s0.readReg64 .lr) s0
      (inputBytes p (first :: (field ++ tail)) ∗ memRegion (s0.sp - 128#64) 128 ∗ memRegion out 32 ∗
        (slice ↦₆₄ p) ∗ ((slice + 8#64) ↦₆₄ BitVec.ofNat 64 (first :: (field ++ tail)).length))
      (sepPost (fun sf => sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧ MallocngProcPreserved s0 sf)
        (inputBytes p (first :: (field ++ tail)) ∗ memRegion (s0.sp - 128#64) 128 ∗
          nestedChildErr out (if bigEndian field ≤ tail.length then 6#64 else 2#64) ∗ memRegion slice 16)) := by
  cases field with
  | nil =>
    simp at hw
  | cons d0 f1 =>
    cases f1 with
    | nil =>
      simp at hw
    | cons d1 f2 =>
      cases f2 with
      | nil =>
        exact pure_nestedChild_header_long_2_error s0 first d0 d1 tail
          (by simpa using hp) (by simpa using hz) he p out slice hb hpc hrun hsp hx0 hx1
      | cons d2 f3 =>
        cases f3 with
        | nil =>
          exact pure_nestedChild_header_long_3_error s0 first d0 d1 d2 tail
            (by simpa using hp) (by simpa using hz) he p out slice hb hpc hrun hsp hx0 hx1
        | cons d3 f4 =>
          cases f4 with
          | nil =>
            exact pure_nestedChild_header_long_4_error s0 first d0 d1 d2 d3 tail
              (by simpa using hp) (by simpa using hz) he p out slice hb hpc hrun hsp hx0 hx1
          | cons d4 f5 =>
            cases f5 with
            | nil =>
              exact pure_nestedChild_header_long_5_error s0 first d0 d1 d2 d3 d4 tail
                (by simpa using hp) (by simpa using hz) he p out slice hb hpc hrun hsp hx0 hx1
            | cons d5 f6 =>
              cases f6 with
              | nil =>
                exact pure_nestedChild_header_long_6_error s0 first d0 d1 d2 d3 d4 d5 tail
                  (by simpa using hp) (by simpa using hz) he p out slice hb hpc hrun hsp hx0 hx1
              | cons d6 f7 =>
                cases f7 with
                | nil =>
                  exact pure_nestedChild_header_long_7_error s0 first d0 d1 d2 d3 d4 d5 d6 tail
                    (by simpa using hp) (by simpa using hz) he p out slice hb hpc hrun hsp hx0 hx1
                | cons d7 f8 =>
                  cases f8 with
                  | nil =>
                    exact pure_nestedChild_header_long_8_error s0 first d0 d1 d2 d3 d4 d5 d6 d7 tail
                      (by simpa using hp) (by simpa using hz) he p out slice hb hpc hrun hsp hx0 hx1
                  | cons d8 f9 =>
                    simp only [List.length_cons] at hw; omega


end CaseStudies.AlloyRlp.Proofs
