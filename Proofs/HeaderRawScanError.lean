module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawScanReject

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 ProofLib VerifiedLibraries.Mallocng

/-- Shared first-pass rejection entries in the actual wrapper. `inputTooBig`
is unreachable for an at-most-eight-byte length field. -/
def rawScanErrorPC : RlpError → BitVec 64
  | .inputTooShort => 324#64
  | .nonCanonicalSingleByte => 140#64
  | .leadingZero => 868#64
  | .nonCanonicalSize => 1104#64
  | .inputTooBig => 0#64

theorem raw_scan_long_error [RlpRawPlaced] (s0 : State)
    (first : UInt8) (tail : List UInt8) (e : RlpError)
    (hp : (184 ≤ first.toNat ∧ first.toNat ≤ 191) ∨ 248 ≤ first.toNat)
    (he : decodeHeader (first :: tail) = .error e)
    (hb : (first :: tail).length < 2^64)
    (hx8 : s0.readReg64 .x8 = BitVec.ofNat 64 (first :: tail).length)
    (hx11 : s0.readReg64 .x11 = 4294967223#64)
    (hx12 : s0.readReg64 .x12 = 4294967287#64)
    (hpc : s0.pc = rawPl16.base + 592#64) (hrun : s0.status = .Running) :
    SepWP (rawPurePC16.rebase rawPl16.base (fun _ => none))
      (rawPl16.base + rawScanErrorPC e) s0 (inputBytes (s0.readReg64 .x13) (first :: tail))
      (fun sf => rawScanRejectPost s0 sf (first :: tail)) := by
  have hw := rawLongWidth_bounds first hp
  have hneg : ¬first.toNat < 128 := by omega
  have hstr : ¬first.toNat ≤ 183 := by omega
  have hl : ¬(192 ≤ first.toNat ∧ first.toNat ≤ 247) := by omega
  have hm := he
  simp only [decodeHeader, hneg, hstr, hl, ↓reduceIte] at hm
  change (if (tail.take (rawLongWidth first)).length < rawLongWidth first then .error .inputTooShort
    else if (tail.take (rawLongWidth first)).head? = some 0 then .error .leadingZero
    else if 2^64 ≤ bigEndian (tail.take (rawLongWidth first)) then .error .inputTooBig
    else if bigEndian (tail.take (rawLongWidth first)) ≤ 55 then .error .nonCanonicalSize
    else explicitHeader (first :: tail) (decide (248 ≤ first.toNat))
      (bigEndian (tail.take (rawLongWidth first))) (1 + rawLongWidth first)) = .error e at hm
  split at hm
  · rename_i hmissing
    have heq : e = .inputTooShort := Except.error.inj hm.symm
    subst e
    exact raw_scan_long_missing_field s0 first tail hp
      (by simp only [List.length_take] at hmissing; omega) hb hx8 hx11 hx12 hpc hrun
  · rename_i hfield
    have hfieldlen : (tail.take (rawLongWidth first)).length = rawLongWidth first := by
      simp only [List.length_take] at hfield ⊢; omega
    have hwidthfit : rawLongWidth first ≤ tail.length := by
      simp only [List.length_take] at hfield; omega
    have hbound := bigEndian_fits (tail.take (rawLongWidth first)) (by omega)
    split at hm
    · rename_i hzero
      have heq : e = .leadingZero := Except.error.inj hm.symm
      subst e
      cases tail with
      | nil => simp at hwidthfit; omega
      | cons d0 rest =>
        have hd0 : d0 = 0 := by
          cases hn : rawLongWidth first with
          | zero => omega
          | succ n => simpa only [hn, List.take_succ_cons, List.head?_cons, Option.some.injEq] using hzero
        subst d0
        exact raw_scan_long_leading_zero s0 first rest hp hwidthfit hb hx8 hx11 hx12 hpc hrun
    · rename_i hzero
      split at hm
      · omega
      · split at hm
        · rename_i hsmall
          have heq : e = .nonCanonicalSize := Except.error.inj hm.symm
          subst e
          have hw1 : rawLongWidth first = 1 := by
            by_cases hne : rawLongWidth first = 1
            · exact hne
            have hlarge := heap_be_long_large (tail.take (rawLongWidth first)) (by omega) hzero
            omega
          have hprefix : first.toNat = 184 ∨ first.toNat = 248 := by
            unfold rawLongWidth at hw1; split at hw1 <;> omega
          cases tail with
          | nil => simp at hwidthfit; omega
          | cons d0 rest =>
            have hd0nz : d0 ≠ 0 := by
              simpa only [hw1, List.take_succ_cons, List.take_zero, List.head?_cons,
                Option.some.injEq] using hzero
            have hd0pos : 0 < d0.toNat := by
              have hn : d0.toNat ≠ 0 := by
                intro hn; apply hd0nz
                exact UInt8.eq_iff_toBitVec_eq.mpr (BitVec.eq_of_toNat_eq hn)
              omega
            have hd0small : d0.toNat < 56 := by
              simpa only [hw1, List.take_succ_cons, List.take_zero, bigEndian,
                List.foldl_cons, List.foldl_nil, Nat.mul_zero, Nat.zero_add] using Nat.lt_succ_of_le hsmall
            exact raw_scan_long_small s0 first d0 rest hprefix ⟨hd0pos, hd0small⟩ hb hx8 hx11 hx12 hpc hrun
        · rename_i hlarge
          unfold explicitHeader at hm
          split at hm
          · contradiction
          · rename_i hfit
            have heq : e = .inputTooShort := Except.error.inj hm.symm
            subst e
            have hprefix : first.toNat = 183 + (tail.take (rawLongWidth first)).length ∨
                first.toNat = 247 + (tail.take (rawLongWidth first)).length := by
              rw [hfieldlen]; unfold rawLongWidth; split <;> omega
            have ht := raw_scan_long_field_truncated s0 first (tail.take (rawLongWidth first))
              (tail.drop (rawLongWidth first)) (by omega) hprefix hzero (by omega)
              (by simp only [List.length_drop, List.length_cons] at *; omega)
              (by simpa using hb) (by simpa using hx8) hx11 hx12 hpc hrun
            simp only [List.take_append_drop, hfieldlen] at ht
            refine SepWP.mono ht ?_
            intro sf Q _ _ ⟨hst, _, _, _, hQ⟩
            exact ⟨hst, hQ⟩

/-- All malformed immediate-child headers reach their exact first-pass error
entry without reading descendants or any bytes beyond the remaining payload. -/
theorem raw_scan_error [RlpRawPlaced] (s0 : State)
    (first : UInt8) (tail : List UInt8) (e : RlpError)
    (he : decodeHeader (first :: tail) = .error e)
    (hb : (first :: tail).length < 2^64)
    (hx8 : s0.readReg64 .x8 = BitVec.ofNat 64 (first :: tail).length)
    (hx11 : s0.readReg64 .x11 = 4294967223#64)
    (hx12 : s0.readReg64 .x12 = 4294967287#64)
    (hpc : s0.pc = rawPl16.base + 592#64) (hrun : s0.status = .Running) :
    SepWP (rawPurePC16.rebase rawPl16.base (fun _ => none))
      (rawPl16.base + rawScanErrorPC e) s0 (inputBytes (s0.readReg64 .x13) (first :: tail))
      (fun sf => rawScanRejectPost s0 sf (first :: tail)) := by
  by_cases hlit : first.toNat < 128
  · simp [decodeHeader, hlit] at he
  · by_cases hs : first.toNat ≤ 183
    · by_cases h81 : first.toNat = 129
      · have heq : first = 129 := UInt8.eq_iff_toBitVec_eq.mpr (BitVec.eq_of_toNat_eq h81)
        subst first
        cases tail with
        | nil =>
          have heq : e = .inputTooShort := by simpa [decodeHeader, explicitHeader] using he.symm
          subst e
          exact raw_scan_81_empty s0 hx8 hpc hrun
        | cons second rest =>
          by_cases hsecond : second.toNat < 128
          · have heq : e = .nonCanonicalSingleByte := by simpa [decodeHeader, hsecond] using he.symm
            subst e
            exact raw_scan_81_noncanonical s0 second rest hsecond hb hx8 hpc hrun
          · simp [decodeHeader, hsecond, explicitHeader] at he
      · have hsize : first.toNat - 128 ≠ 1 := by omega
        have hm : explicitHeader (first :: tail) false (first.toNat - 128) 1 =
            .error e := by simpa [decodeHeader, hlit, hs, hsize] using he
        unfold explicitHeader at hm
        split at hm
        · contradiction
        · rename_i hfit
          have heq : e = .inputTooShort := Except.error.inj hm.symm
          subst e
          exact raw_scan_short_string_truncated s0 first tail ⟨by omega, hs⟩ h81 hb
            (by simp only [List.length_cons] at hfit; omega) hx8 hpc hrun
    · by_cases hl : 192 ≤ first.toNat ∧ first.toNat ≤ 247
      · have hm : explicitHeader (first :: tail) true (first.toNat - 192) 1 =
            .error e := by simpa [decodeHeader, hlit, hs, hl] using he
        unfold explicitHeader at hm
        split at hm
        · contradiction
        · rename_i hfit
          have heq : e = .inputTooShort := Except.error.inj hm.symm
          subst e
          exact raw_scan_short_list_truncated s0 first tail hl hb
            (by simp only [List.length_cons] at hfit; omega) hx8 hpc hrun
      · exact raw_scan_long_error s0 first tail e (by omega) he hb hx8 hx11 hx12 hpc hrun

end CaseStudies.AlloyRlp.Proofs.Raw
