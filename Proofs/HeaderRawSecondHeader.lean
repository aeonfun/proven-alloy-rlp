module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawSecondFields

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 12000000
set_option Elab.async false

/-- Every canonical long child header, with arbitrary shallow payload and suffix. -/
theorem raw_second_long_field [RlpRawPlaced] (s0 : State)
    (first : UInt8) (field tail : List UInt8)
    (hw : 1 ≤ field.length ∧ field.length ≤ 8)
    (hp : first.toNat = 183 + field.length ∨ first.toNat = 247 + field.length)
    (hz : field.head? ≠ some 0) (hv : 56 ≤ bigEndian field)
    (hf : bigEndian field ≤ tail.length)
    (hb : (first :: (field ++ tail)).length < 2^64)
    (hx8 : s0.readReg64 .x24 = BitVec.ofNat 64 (first :: (field ++ tail)).length)
    (hx11 : s0.readReg64 .x15 = 4294967223#64)
    (hx12 : s0.readReg64 .x16 = 4294967287#64)
    (hpc : s0.pc = rawPl16.base + 1248#64) (hrun : s0.status = .Running) :
    SepWP (rawPurePC16.rebase rawPl16.base (fun _ => none))
      (rawPl16.base + 1488#64) s0 (inputBytes (s0.readReg64 .x19) (first :: (field ++ tail)))
      (fun sf => rawSecondHeaderPost s0 sf (first :: (field ++ tail))
        ⟨decide (248 ≤ first.toNat), bigEndian field⟩ (1 + field.length)) := by
  cases field with
  | nil =>
    simp at hw
  | cons d0 f1 =>
    cases f1 with
    | nil =>
      exact raw_second_long_one s0 first d0 tail (by simpa using hp) (by simpa [bigEndian] using hv) (by simpa [bigEndian] using hf) (by simpa using hb) (by simpa using hx8) hx11 hx12 hpc hrun
    | cons d1 f2 =>
      cases f2 with
      | nil =>
        exact raw_second_long_two s0 first d0 d1 tail (by simpa using hp) (by simpa using hz) (by simpa using hf) (by simpa using hb) (by simpa using hx8) hx11 hx12 hpc hrun
      | cons d2 f3 =>
        cases f3 with
        | nil =>
          exact raw_second_long_three s0 first d0 d1 d2 tail (by simpa using hp) (by simpa using hz) (by simpa using hf) (by simpa using hb) (by simpa using hx8) hx11 hx12 hpc hrun
        | cons d3 f4 =>
          cases f4 with
          | nil =>
            exact raw_second_long_four s0 first d0 d1 d2 d3 tail (by simpa using hp) (by simpa using hz) (by simpa using hf) (by simpa using hb) (by simpa using hx8) hx11 hx12 hpc hrun
          | cons d4 f5 =>
            cases f5 with
            | nil =>
              exact raw_second_long_five s0 first d0 d1 d2 d3 d4 tail (by simpa using hp) (by simpa using hz) (by simpa using hf) (by simpa using hb) (by simpa using hx8) hx11 hx12 hpc hrun
            | cons d5 f6 =>
              cases f6 with
              | nil =>
                exact raw_second_long_six s0 first d0 d1 d2 d3 d4 d5 tail (by simpa using hp) (by simpa using hz) (by simpa using hf) (by simpa using hb) (by simpa using hx8) hx11 hx12 hpc hrun
              | cons d6 f7 =>
                cases f7 with
                | nil =>
                  exact raw_second_long_seven s0 first d0 d1 d2 d3 d4 d5 d6 tail (by simpa using hp) (by simpa using hz) (by simpa using hf) (by simpa using hb) (by simpa using hx8) hx11 hx12 hpc hrun
                | cons d7 f8 =>
                  cases f8 with
                  | nil =>
                    exact raw_second_long_eight s0 first d0 d1 d2 d3 d4 d5 d6 d7 tail (by simpa using hp) (by simpa using hz) (by simpa using hf) (by simpa using hb) (by simpa using hx8) hx11 hx12 hpc hrun
                  | cons d8 f9 =>
                    simp only [List.length_cons] at hw; omega

/-- Uniform first-pass success for every decoded child header. The borrowed
slice is the remaining outer payload, so no outside suffix is inspected. -/
theorem raw_second_header [RlpRawPlaced] (s0 : State)
    (first : UInt8) (tail : List UInt8) (header : Header) (off : Nat)
    (ho : decodeHeader (first :: tail) = .ok (header, off))
    (hb : (first :: tail).length < 2^64)
    (hx8 : s0.readReg64 .x24 = BitVec.ofNat 64 (first :: tail).length)
    (hx11 : s0.readReg64 .x15 = 4294967223#64)
    (hx12 : s0.readReg64 .x16 = 4294967287#64)
    (hpc : s0.pc = rawPl16.base + 1248#64) (hrun : s0.status = .Running) :
    SepWP (rawPurePC16.rebase rawPl16.base (fun _ => none))
      (rawPl16.base + 1488#64) s0 (inputBytes (s0.readReg64 .x19) (first :: tail))
      (fun sf => rawSecondHeaderPost s0 sf (first :: tail) header off) := by
  by_cases hlit : first.toNat < 128
  · have he : header = ⟨false, 1⟩ ∧ off = 0 := by
      simpa [decodeHeader, hlit] using ho.symm
    rcases he with ⟨rfl, rfl⟩
    refine SepWP.mono (raw_second_literal_header s0 first tail hlit hpc hrun) ?_
    intro sf Q _ _ ⟨hst, h9, h15, h14, hQ⟩
    exact ⟨hst, by simpa [hx8] using h9, by simpa using h15, h14, hQ⟩
  · by_cases hs : first.toNat ≤ 183
    · by_cases h81 : first.toNat = 129
      · have heq : first = 129 := UInt8.eq_iff_toBitVec_eq.mpr (BitVec.eq_of_toNat_eq h81)
        subst first
        cases tail with
        | nil => simp [decodeHeader, explicitHeader] at ho
        | cons second rest =>
          by_cases hsecond : second.toNat < 128
          · simp [decodeHeader, hsecond] at ho
          · have he : header = ⟨false, 1⟩ ∧ off = 1 := by
              simpa [decodeHeader, hsecond, explicitHeader] using ho.symm
            rcases he with ⟨rfl, rfl⟩
            exact raw_second_81 s0 second rest (by omega) hb hx8 hpc hrun
      · have hsize : first.toNat - 128 ≠ 1 := by omega
        have hm : explicitHeader (first :: tail) false (first.toNat - 128) 1 =
            .ok (header, off) := by simpa [decodeHeader, hlit, hs, hsize] using ho
        unfold explicitHeader at hm
        split at hm
        · rename_i hfit
          have he : header = ⟨false, first.toNat - 128⟩ ∧ off = 1 := by
            simpa only [Except.ok.injEq, Prod.mk.injEq] using hm.symm
          rcases he with ⟨rfl, rfl⟩
          exact raw_second_short_string s0 first tail ⟨by omega, hs⟩ h81 hb
            (by simp only [List.length_cons] at hfit; omega) hx8 hpc hrun
        · contradiction
    · by_cases hl : 192 ≤ first.toNat ∧ first.toNat ≤ 247
      · have hm : explicitHeader (first :: tail) true (first.toNat - 192) 1 =
            .ok (header, off) := by simpa [decodeHeader, hlit, hs, hl] using ho
        unfold explicitHeader at hm
        split at hm
        · rename_i hfit
          have he : header = ⟨true, first.toNat - 192⟩ ∧ off = 1 := by
            simpa only [Except.ok.injEq, Prod.mk.injEq] using hm.symm
          rcases he with ⟨rfl, rfl⟩
          exact raw_second_short_list s0 first tail hl hb
            (by simp only [List.length_cons] at hfit; omega) hx8 hpc hrun
        · contradiction
      · have hp : (184 ≤ first.toNat ∧ first.toNat ≤ 191) ∨ 248 ≤ first.toNat := by omega
        have hw := rawLongWidth_bounds first hp
        have hm := ho
        simp only [decodeHeader, hlit, hs, hl, ↓reduceIte] at hm
        change (if (tail.take (rawLongWidth first)).length < rawLongWidth first then .error .inputTooShort
          else if (tail.take (rawLongWidth first)).head? = some 0 then .error .leadingZero
          else if 2^64 ≤ bigEndian (tail.take (rawLongWidth first)) then .error .inputTooBig
          else if bigEndian (tail.take (rawLongWidth first)) ≤ 55 then .error .nonCanonicalSize
          else explicitHeader (first :: tail) (decide (248 ≤ first.toNat))
            (bigEndian (tail.take (rawLongWidth first))) (1 + rawLongWidth first)) = .ok (header, off) at hm
        split at hm
        · contradiction
        · rename_i hfield
          split at hm
          · contradiction
          · rename_i hzero
            split at hm
            · contradiction
            · split at hm
              · contradiction
              · rename_i hlarge
                unfold explicitHeader at hm
                split at hm
                · rename_i hfit
                  have he : header = ⟨decide (248 ≤ first.toNat),
                      bigEndian (tail.take (rawLongWidth first))⟩ ∧
                      off = 1 + rawLongWidth first := by
                    simpa only [Except.ok.injEq, Prod.mk.injEq] using hm.symm
                  rcases he with ⟨rfl, rfl⟩
                  have hfieldlen : (tail.take (rawLongWidth first)).length = rawLongWidth first := by
                    simp only [List.length_take] at hfield ⊢; omega
                  have hwidthfit : rawLongWidth first ≤ tail.length := by
                    simp only [List.length_take] at hfield; omega
                  have hprefix : first.toNat = 183 + (tail.take (rawLongWidth first)).length ∨
                      first.toNat = 247 + (tail.take (rawLongWidth first)).length := by
                    rw [hfieldlen]; unfold rawLongWidth; split <;> omega
                  have ht := raw_second_long_field s0 first (tail.take (rawLongWidth first))
                    (tail.drop (rawLongWidth first)) (by omega) hprefix hzero (by omega)
                    (by simp only [List.length_drop, List.length_cons] at *; omega)
                    (by simpa using hb) (by simpa using hx8) hx11 hx12 hpc hrun
                  simpa only [List.take_append_drop, hfieldlen] using ht
                · contradiction

end CaseStudies.AlloyRlp.Proofs.Raw
