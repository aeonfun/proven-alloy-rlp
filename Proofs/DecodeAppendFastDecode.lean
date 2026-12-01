module

public import CaseStudies.AlloyRlp.Proofs.DecodeAppendFastPrefix
public import CaseStudies.AlloyRlp.Proofs.DecodeAppendIntegerDecode

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 ProofLib VerifiedLibraries.Mallocng

/-- Decode all checked digit widths at the actual common cutpoint. The wide
load uses the borrowed suffix when present; the narrow loop reads exactly the
digits. Both branches retain every byte and produce the same mathematical value. -/
theorem appendCore_digits_decode [RlpTierCHeapPlaced] (s0 : State) (p : BitVec 64)
    (digits suffix : List UInt8) (remaining : Nat)
    (hw : 1 ≤ digits.length ∧ digits.length ≤ 8)
    (hlen : remaining = 1 + (digits ++ suffix).length) (hb : remaining < 2^64)
    (hpc : s0.pc = tchPl0.base + 616#64) (hrun : s0.status = .Running)
    (hx8 : s0.readReg64 .x8 = BitVec.ofNat 64 remaining)
    (hx10 : s0.readReg64 .x10 = BitVec.ofNat 64 digits.length)
    (hx11 : s0.readReg64 .x11 = p) :
    SepWP (tchPC0.rebase tchPl0.base (fun _ => none)) (tchPl0.base + 672#64) s0
      (inputBytes p (digits ++ suffix))
      (sepPost (fun sf => sf.readReg64 .x20 = BitVec.ofNat 64 (bigEndian digits) ∧
        appendFoldStable s0 sf) (inputBytes p (digits ++ suffix))) := by
  by_cases hn : remaining ≤ 8
  · refine SepWP.done_sepPost
      (appendCore_narrow_decode s0 p digits remaining
        (by intro he; simp [he] at hw) hn
        (by simp only [List.length_append] at hlen; omega) hpc hrun hx8 hx10 hx11)
      (F := inputBytes (p + BitVec.ofNat 64 digits.length) suffix) ?_ ?_ ?_
    · simp only [inputBytes, List.map_append, pointsToBytesRO_append, List.length_map]
      exact Entails.refl _
    · intro sf _ _ hf; exact hf
    · simp only [inputBytes, List.map_append, pointsToBytesRO_append, List.length_map]
      exact Entails.refl _
  · have htake : (digits ++ suffix).take digits.length = digits := by simp
    have hs := appendCore_wide_list s0 p (digits ++ suffix) digits.length remaining hw
      ⟨by omega, hb⟩ (by omega) hpc hrun hx8 hx10 hx11
    simpa only [htake] using hs

theorem appendItemStable_trans {s0 sm sf : State}
    (hm : appendItemStable s0 sm) (hf : appendItemStable sm sf) : appendItemStable s0 sf := by
  unfold appendItemStable MallocngProcPreserved at *
  simp_all

/-- Validate and decode an arbitrary canonical short-string integer through
both actual load branches. The following payload remains unrestricted. -/
theorem appendCore_integer_decode [RlpTierCHeapPlaced] (s0 : State)
    (first digit : UInt8) (digits suffix : List UInt8) (p : BitVec 64)
    (hp : first.toNat = 129 + digits.length) (hw : digits.length ≤ 7)
    (hz : digit.toNat ≠ 0) (hc : digits = [] → 128 ≤ digit.toNat)
    (hb : (first :: digit :: (digits ++ suffix)).length < 2^64)
    (hpc : s0.pc = tchPl0.base + 340#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hx8 : s0.readReg64 .x8 = BitVec.ofNat 64 (first :: digit :: (digits ++ suffix)).length) :
    SepWP (tchPC0.rebase tchPl0.base (fun _ => none)) (tchPl0.base + 672#64) s0
      (((s0.sp + 8#64) ↦₆₄ p) ∗ inputBytes p (first :: digit :: (digits ++ suffix)))
      (sepPost (fun sf =>
        sf.readReg64 .x8 = BitVec.ofNat 64 (first :: digit :: (digits ++ suffix)).length ∧
        sf.readReg64 .x9 = p ∧ sf.readReg64 .x10 = BitVec.ofNat 64 (digit :: digits).length ∧
        sf.readReg64 .x20 = BitVec.ofNat 64 (bigEndian (digit :: digits)) ∧
        appendItemStable s0 sf)
        (((s0.sp + 8#64) ↦₆₄ p) ∗ inputBytes p (first :: digit :: (digits ++ suffix)))) := by
  have hwidth : first.toNat - 128 = (digit :: digits).length := by
    simp only [List.length_cons]; omega
  have hprefix := appendCore_integer_prefix s0 first digit (digits ++ suffix) p
    ⟨by omega, by omega⟩ (by simp only [List.length_cons, List.length_append]; omega)
    hz (by intro he; apply hc; apply List.eq_nil_of_length_eq_zero; omega)
    hb hpc hrun hsp hx8
  refine SepWP.bind_sepPost hprefix (F := emp)
    (by rw [sepConj_emp]; exact Entails.refl _) ?_
  intro sm hpcm hrunm hm
  rcases hm with ⟨h8, h9, h10, h11, hstable⟩
  have hs : sm.sp = s0.sp := hstable.1
  rw [hwidth] at h10
  refine SepWP.done_sepPost
    (appendCore_digits_decode sm (p + 1#64) (digit :: digits) suffix
      (first :: digit :: (digits ++ suffix)).length
      (by simp only [List.length_cons]; omega)
      (by simp only [List.cons_append, List.length_cons]; omega) hb hpcm hrunm h8 h10 h11)
    (F := ((s0.sp + 8#64) ↦₆₄ p) ∗ (p ↦₈ᵣ first.toBitVec)) ?_ ?_ ?_
  · simp only [sepConj_emp, List.cons_append, inputBytes, List.map_cons, pointsToBytesRO_cons]
    sep_frame
  · intro sf _ _ hf
    rcases hf with ⟨hvalue, hfold⟩
    exact ⟨hfold.2.1.trans h8, hfold.2.2.1.trans h9, hfold.2.2.2.trans h10,
      hvalue, appendItemStable_trans hstable hfold.1⟩
  · simp only [List.cons_append, inputBytes, List.map_cons, pointsToBytesRO_cons]
    sep_entail

end CaseStudies.AlloyRlp.Proofs
