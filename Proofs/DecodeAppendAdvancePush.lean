module

public import CaseStudies.AlloyRlp.Proofs.DecodeAppendFastDecode
public import CaseStudies.AlloyRlp.Proofs.DecodeAppendPush

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 ProofLib VerifiedLibraries.Mallocng

/-- The actual integer cursor advance and spare-capacity push compose without
any growth assumption. Exactly the next slot and initialized length change. -/
theorem appendCore_advance_push [RlpTierCHeapPlaced] (s0 : State)
    (p vec data : BitVec 64) (capacity length width remaining value : Nat)
    (hb : remaining < 2^64) (hw : width + 1 ≤ remaining)
    (hroom : length < capacity) (hcap : capacity < 2^64)
    (hpc : s0.pc = tchPl0.base + 672#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx2 : s0.readReg64 .x2 = vec)
    (hx8 : s0.readReg64 .x8 = BitVec.ofNat 64 remaining)
    (hx9 : s0.readReg64 .x9 = p) (hx10 : s0.readReg64 .x10 = BitVec.ofNat 64 width)
    (hx20 : s0.readReg64 .x20 = BitVec.ofNat 64 value) :
    SepWP (tchPC0.rebase tchPl0.base (fun _ => none))
      (tchPl0.base + (if remaining - (width + 1) = 0 then 708#64 else 340#64)) s0
      (appendRawVec vec data capacity length ∗
        ((s0.sp + 8#64) ↦₆₄ p) ∗ ((s0.sp + 16#64) ↦₆₄ BitVec.ofNat 64 remaining) ∗
        memRegion (data + BitVec.ofNat 64 (8 * length)) 8)
      (sepPost (fun sf =>
        sf.readReg64 .x8 = BitVec.ofNat 64 (remaining - (width + 1)) ∧ appendItemStable s0 sf)
        (appendRawVec vec data capacity (length + 1) ∗
          ((s0.sp + 8#64) ↦₆₄ (p + BitVec.ofNat 64 (width + 1))) ∗
          ((s0.sp + 16#64) ↦₆₄ BitVec.ofNat 64 (remaining - (width + 1))) ∗
          ((data + BitVec.ofNat 64 (8 * length)) ↦₆₄ BitVec.ofNat 64 value))) := by
  have hne : length ≠ capacity := by omega
  have ha := appendCore_advance_to_push s0 p vec data capacity length width remaining
    hb hw hcap (by omega) hpc hrun hsp hx2 hx8 hx9 hx10
  simp only [hne, ↓reduceIte] at ha
  refine SepWP.bind_sepPost ha (F := memRegion (data + BitVec.ofNat 64 (8 * length)) 8)
    (by sep_frame) ?_
  intro sm hpcm hrunm hm
  rcases hm with ⟨h22, h20, hstable⟩
  have hspm : sm.sp = s0.sp := hstable.1
  have hx2m : sm.readReg64 .x2 = vec := by
    have hs := hstable.2.2.2.1
    exact hs.trans hx2
  refine SepWP.done_sepPost
    (appendCore_push false sm vec data (p + BitVec.ofNat 64 (width + 1)) capacity length
      (remaining - (width + 1)) value hpcm hrunm
      (by simpa only [State.spAligned, hspm] using hsp) (by omega) hx2m
      (by intro he; contradiction) h22 (h20.trans hx20))
    (F := emp) ?_ ?_ ?_
  · simp only [sepConj_emp, hspm]
    sep_frame
  · intro sf _ _ hf
    exact ⟨hf.1, appendItemStable_trans hstable hf.2⟩
  · simp only [sepConj_emp, hspm]
    exact Entails.refl _

end CaseStudies.AlloyRlp.Proofs
