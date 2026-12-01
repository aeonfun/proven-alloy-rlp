module

public import CaseStudies.AlloyRlp.Proofs.NestedVecEncodeOuterHeader

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Actual enclosing-header selection followed by its short path. -/
theorem pure_nestedVec_encode_outer_header_short_selected [RlpTierCHeapPlaced] (s0 : State)
    (data copy : BitVec 64) (payload capacity length : Nat)
    (hs : payload < 56) (hcap : capacity < 2^64) (hfit : 0 < capacity) (hb : length < 2^64)
    (hpc : s0.pc = nestedPl15.base + 412#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hfp : s0.readReg64 .fp = s0.sp + 80#64)
    (hx0 : s0.readReg64 .x0 = data) (hx8 : s0.readReg64 .x8 = BitVec.ofNat 64 payload)
    (hx21 : s0.readReg64 .x21 = BitVec.ofNat 64 capacity)
    (hx23 : s0.readReg64 .x23 = BitVec.ofNat 64 length) (hx25 : s0.readReg64 .x25 = copy) :
    SepWP (nestedPurePC15.rebase nestedPl15.base (fun _ => none))
      (nestedPl15.base + (if length = 0 then 1068#64 else 624#64)) s0
      (memRegion data (headerLength ⟨true, payload⟩) ∗ memRegion (s0.sp + 16#64) 8 ∗
        ((s0.sp + 64#64) ↦₆₄ 0#64))
      (sepPost (fun sf => sf.readReg64 .x21 = BitVec.ofNat 64 (headerLength ⟨true, payload⟩) ∧
        (length ≠ 0 → sf.readReg64 .x19 = copy ∧ sf.readReg64 .x26 = 1#64 ∧
          sf.readReg64 .x27 = 129#64) ∧ nestedEncodeOuterHeaderStable s0 sf)
        (pointsToBytes data ((encodeHeader ⟨true, payload⟩).map UInt8.toBitVec) ∗
          ((s0.sp + 16#64) ↦₆₄ copy) ∗
          ((s0.sp + 64#64) ↦₆₄ BitVec.ofNat 64 (headerLength ⟨true, payload⟩)))) := by
  have hselect := pure_nestedVec_encode_outer_header_select s0 payload (by omega) hpc hrun hx8
  simp only [hs, ↓reduceIte] at hselect
  refine SepWP.bind_sepPost hselect (F := _) (by simp only [emp_sepConj]; exact Entails.refl _) ?_
  intro sm hpcm hrunm hm
  rcases hm with ⟨hregs, hspm, hvecm, hprocm⟩
  have hfp' : sm.readReg64 .fp = sm.sp + 80#64 := by rw [hregs, hspm, hfp]
  have hleaf := pure_nestedVec_encode_outer_header_short sm data copy payload capacity length hs hcap hfit hb hpcm hrunm
    (by simpa only [State.spAligned, hspm] using hsp) hfp'
    ((hregs .x0).trans hx0) ((hregs .x8).trans hx8) ((hregs .x21).trans hx21) ((hregs .x23).trans hx23) ((hregs .x25).trans hx25)
  refine SepWP.done_sepPost hleaf (F := emp) ?_ ?_ ?_
  · simp only [hspm, sepConj_emp, emp_sepConj]
    exact Entails.refl _
  · intro sf _ _ hf
    unfold nestedEncodeOuterHeaderStable MallocngProcPreserved at *
    simp_all
  · simp only [hspm, sepConj_emp]
    exact Entails.refl _

/-- Actual enclosing-header selection followed by its wide request path. -/
theorem pure_nestedVec_encode_outer_header_wide_request_selected [RlpTierCHeapPlaced] (s0 : State)
    (data : BitVec 64) (payload capacity : Nat) (hs : 56 ≤ payload)
    (hb : payload < 2^64) (hcap : capacity < 2^64)
    (hfit : headerLength ⟨true, payload⟩ ≤ capacity)
    (hpc : s0.pc = nestedPl15.base + 412#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hfp : s0.readReg64 .fp = s0.sp + 80#64)
    (hx0 : s0.readReg64 .x0 = data) (hx8 : s0.readReg64 .x8 = BitVec.ofNat 64 payload)
    (hx21 : s0.readReg64 .x21 = BitVec.ofNat 64 capacity) :
    let k := 7 - payload.log2 / 8
    SepWP (nestedPurePC15.rebase nestedPl15.base (fun _ => none)) (nestedMpl.base 19) s0
      (memRegion data 1 ∗ memRegion (s0.sp + 72#64) 8 ∗
        ((s0.sp + 48#64) ↦₆₄ BitVec.ofNat 64 capacity) ∗ ((s0.sp + 56#64) ↦₆₄ data) ∗
        ((s0.sp + 64#64) ↦₆₄ 0#64))
      (sepPost (fun sf => sf.readReg64 .x0 = data + 1#64 ∧
        sf.readReg64 .x1 = s0.sp + 72#64 + BitVec.ofNat 64 k ∧
        sf.readReg64 .x2 = BitVec.ofNat 64 (8 - k) ∧
        sf.readReg64 .lr = nestedPl15.base + 560#64 ∧
        sf.readReg64 .x21 = 1#64 ∧ sf.readReg64 .x22 = BitVec.ofNat 64 (8 - k) ∧
        nestedEncodeOuterHeaderStable s0 sf)
        ((data ↦₈ (247#8 + BitVec.ofNat 8 (8 - k))) ∗
          ((s0.sp + 72#64) ↦₆₄ rev64 (BitVec.ofNat 64 payload)) ∗
          ((s0.sp + 48#64) ↦₆₄ BitVec.ofNat 64 capacity) ∗ ((s0.sp + 56#64) ↦₆₄ data) ∗
          ((s0.sp + 64#64) ↦₆₄ 1#64))) := by
  have hselect := pure_nestedVec_encode_outer_header_select s0 payload hb hpc hrun hx8
  simp only [show ¬ payload < 56 from by omega, ↓reduceIte] at hselect
  refine SepWP.bind_sepPost hselect (F := _) (by simp only [emp_sepConj]; exact Entails.refl _) ?_
  intro sm hpcm hrunm hm
  rcases hm with ⟨hregs, hspm, hvecm, hprocm⟩
  have hfp' : sm.readReg64 .fp = sm.sp + 80#64 := by rw [hregs, hspm, hfp]
  have hleaf := pure_nestedVec_encode_outer_header_wide_request sm data payload capacity hs hb hcap hfit hpcm hrunm
    (by simpa only [State.spAligned, hspm] using hsp) hfp'
    ((hregs .x0).trans hx0) ((hregs .x8).trans hx8) ((hregs .x21).trans hx21)
  refine SepWP.done_sepPost hleaf (F := emp) ?_ ?_ ?_
  · simp only [hspm, sepConj_emp, emp_sepConj]
    exact Entails.refl _
  · intro sf _ _ hf
    unfold nestedEncodeOuterHeaderStable MallocngProcPreserved at *
    simp_all
  · simp only [hspm, sepConj_emp]
    exact Entails.refl _

end CaseStudies.AlloyRlp.Proofs
