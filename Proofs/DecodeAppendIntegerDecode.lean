module

public import CaseStudies.AlloyRlp.Proofs.DecodeAppendInteger

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Read the actual wide path from an arbitrary borrowed slice, deriving its
8-byte load ownership from the checked extent. Bytes after the integer are
retained and do not affect the value. -/
theorem appendCore_wide_list [RlpTierCHeapPlaced] (s0 : State) (p : BitVec 64)
    (bytes : List UInt8) (width remaining : Nat)
    (hw : 1 ≤ width ∧ width ≤ 8) (hr : 8 < remaining ∧ remaining < 2^64)
    (hbytes : 8 ≤ bytes.length)
    (hpc : s0.pc = tchPl0.base + 616#64) (hrun : s0.status = .Running)
    (hx8 : s0.readReg64 .x8 = BitVec.ofNat 64 remaining)
    (hx10 : s0.readReg64 .x10 = BitVec.ofNat 64 width)
    (hx11 : s0.readReg64 .x11 = p) :
    SepWP (tchPC0.rebase tchPl0.base (fun _ => none)) (tchPl0.base + 672#64) s0
      (inputBytes p bytes)
      (sepPost (fun sf =>
        sf.readReg64 .x20 = BitVec.ofNat 64 (bigEndian (bytes.take width)) ∧
        appendFoldStable s0 sf) (inputBytes p bytes)) := by
  rcases bytes with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ |
    ⟨f, _ | ⟨g, _ | ⟨h, rest⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals try (simp only [List.length_cons, List.length_nil] at hbytes; omega)
  have htake : (a :: b :: c :: d :: e :: f :: g :: h :: rest).take width =
      ([a,b,c,d,e,f,g,h] : List UInt8).take width := by
    have heq : (a :: b :: c :: d :: e :: f :: g :: h :: rest) =
        [a,b,c,d,e,f,g,h] ++ rest := rfl
    rw [heq, List.take_append_of_le_length (by simpa using hw.2)]
  refine SepWP.done_sepPost
    (appendCore_wide_decode s0 p a b c d e f g h width remaining hw hr hpc hrun hx8 hx10 hx11)
    (F := inputBytes (p + 8#64) rest) ?_ ?_ ?_
  · simp only [inputBytes, List.map_cons, pointsToBytesRO_cons]
    rw [scalar_ro8_frame]
    exact Entails.refl _
  · intro sf _ _ hf
    simpa only [htake] using hf
  · simp only [inputBytes, List.map_cons, pointsToBytesRO_cons]
    rw [scalar_ro8_frame]
    exact Entails.refl _

/-- Complete narrow integer decoding at the real validated-width cutpoint.
The induction reads precisely the integer digits while retaining any suffix
in the separating frame. -/
theorem appendCore_narrow_decode [RlpTierCHeapPlaced] (s0 : State) (p : BitVec 64)
    (digits : List UInt8) (remaining : Nat)
    (hn : digits ≠ []) (hb : remaining ≤ 8) (hw : digits.length ≤ remaining)
    (hpc : s0.pc = tchPl0.base + 616#64) (hrun : s0.status = .Running)
    (hx8 : s0.readReg64 .x8 = BitVec.ofNat 64 remaining)
    (hx10 : s0.readReg64 .x10 = BitVec.ofNat 64 digits.length)
    (hx11 : s0.readReg64 .x11 = p) :
    SepWP (tchPC0.rebase tchPl0.base (fun _ => none)) (tchPl0.base + 672#64) s0
      (inputBytes p digits)
      (sepPost (fun sf =>
        sf.readReg64 .x20 = BitVec.ofNat 64 (bigEndian digits) ∧
        appendFoldStable s0 sf) (inputBytes p digits)) := by
  refine SepWP.bind_sepPost
    (appendCore_narrow_enter s0 digits.length remaining hb hpc hrun hx8 hx10)
    (F := inputBytes p digits) (by simp only [emp_sepConj]; exact Entails.refl _) ?_
  intro sm hpcm hrunm hm
  rcases hm with ⟨h20m, h12m, h11m, hstable⟩
  refine SepWP.done_sepPost
    (appendCore_be_loop digits sm p 0 hn (by omega) hpcm hrunm
      (h11m.trans hx11) h12m h20m)
    (F := emp) (by simp only [sepConj_emp, emp_sepConj]; exact Entails.refl _) ?_ ?_
  · intro sf _ _ hf
    exact ⟨hf.2.2.1, appendFoldStable_trans hstable hf.2.2.2⟩
  · simp only [sepConj_emp]
    exact Entails.refl _

end CaseStudies.AlloyRlp.Proofs
