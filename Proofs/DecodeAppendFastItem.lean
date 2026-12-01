module

public import CaseStudies.AlloyRlp.Proofs.DecodeAppendAdvancePush

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 ProofLib VerifiedLibraries.Mallocng

/-- One entire canonical multi-byte integer iteration with spare capacity:
validate, decode, advance, initialize the next word, update length and branch.
All suffix bytes, caller values and spare capacity can remain framed. -/
theorem appendCore_integer_item [RlpTierCHeapPlaced] (s0 : State)
    (first digit : UInt8) (digits suffix : List UInt8) (p vec data : BitVec 64)
    (capacity length : Nat)
    (hp : first.toNat = 129 + digits.length) (hw : digits.length ≤ 7)
    (hz : digit.toNat ≠ 0) (hc : digits = [] → 128 ≤ digit.toNat)
    (hroom : length < capacity) (hcap : capacity < 2^64)
    (hb : (first :: digit :: (digits ++ suffix)).length < 2^64)
    (hpc : s0.pc = tchPl0.base + 340#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx2 : s0.readReg64 .x2 = vec)
    (hx8 : s0.readReg64 .x8 = BitVec.ofNat 64 (first :: digit :: (digits ++ suffix)).length) :
    SepWP (tchPC0.rebase tchPl0.base (fun _ => none))
      (tchPl0.base + (if suffix.length = 0 then 708#64 else 340#64)) s0
      (((s0.sp + 8#64) ↦₆₄ p) ∗ inputBytes p (first :: digit :: (digits ++ suffix)) ∗
        appendRawVec vec data capacity length ∗
        ((s0.sp + 16#64) ↦₆₄ BitVec.ofNat 64 (first :: digit :: (digits ++ suffix)).length) ∗
        memRegion (data + BitVec.ofNat 64 (8 * length)) 8)
      (sepPost (fun sf => sf.readReg64 .x8 = BitVec.ofNat 64 suffix.length ∧ appendItemStable s0 sf)
        (appendRawVec vec data capacity (length + 1) ∗
          ((s0.sp + 8#64) ↦₆₄ (p + BitVec.ofNat 64 (2 + digits.length))) ∗
          ((s0.sp + 16#64) ↦₆₄ BitVec.ofNat 64 suffix.length) ∗
          inputBytes p (first :: digit :: (digits ++ suffix)) ∗
          ((data + BitVec.ofNat 64 (8 * length)) ↦₆₄ BitVec.ofNat 64 (bigEndian (digit :: digits))))) := by
  have hremaining : (first :: digit :: (digits ++ suffix)).length - ((digit :: digits).length + 1) =
      suffix.length := by simp only [List.length_cons, List.length_append]; omega
  have hwidth : (digit :: digits).length + 1 = 2 + digits.length := by simp only [List.length_cons]; omega
  refine SepWP.bind_sepPost
    (appendCore_integer_decode s0 first digit digits suffix p hp hw hz hc hb hpc hrun hsp hx8)
    (F := appendRawVec vec data capacity length ∗
      ((s0.sp + 16#64) ↦₆₄ BitVec.ofNat 64 (first :: digit :: (digits ++ suffix)).length) ∗
      memRegion (data + BitVec.ofNat 64 (8 * length)) 8) (by sep_frame) ?_
  intro sm hpcm hrunm hm
  rcases hm with ⟨h8, h9, h10, h20, hstable⟩
  have hspm : sm.sp = s0.sp := hstable.1
  have hx2m : sm.readReg64 .x2 = vec := hstable.2.2.2.1.trans hx2
  have ha := appendCore_advance_push sm p vec data capacity length (digit :: digits).length
    (first :: digit :: (digits ++ suffix)).length (bigEndian (digit :: digits)) hb
    (by simp only [List.length_cons, List.length_append]; omega) hroom hcap hpcm hrunm
    (by simpa only [State.spAligned, hspm] using hsp) hx2m h8 h9 h10 h20
  simp only [hremaining] at ha
  simp only [hwidth] at ha
  refine SepWP.done_sepPost ha (F := inputBytes p (first :: digit :: (digits ++ suffix))) ?_ ?_ ?_
  · simp only [hspm]; sep_frame
  · intro sf _ _ hf
    exact ⟨hf.1, appendItemStable_trans hstable hf.2⟩
  · simp only [hspm]; sep_frame

end CaseStudies.AlloyRlp.Proofs
