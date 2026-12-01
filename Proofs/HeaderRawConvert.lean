module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawSecondLoop

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 12000000
set_option Elab.async false

/-- Transferable ItemSpan descriptors use input-relative offsets. -/
def rawSpanDescriptors (data : BitVec 64) : List (Nat × Nat) → SepProp
  | [] => emp
  | span :: spans =>
    (data ↦₆₄ BitVec.ofNat 64 span.1) ∗
    ((data + 8#64) ↦₆₄ BitVec.ofNat 64 span.2) ∗
    rawSpanDescriptors (data + 16#64) spans

theorem rawSpanDescriptors_bytes (data : BitVec 64) (spans : List (Nat × Nat)) :
    rawSpanDescriptors data spans = pointsToBytes data ((rawSpanBytes spans).map UInt8.toBitVec) := by
  induction spans generalizing data with
  | nil => simp [rawSpanDescriptors, rawSpanBytes]
  | cons span spans ih =>
    have hp : data + 8#64 + 8#64 = data + 16#64 := by bv_arith
    simp only [rawSpanDescriptors, rawSpanBytes, List.map_cons, List.flatten_cons,
      List.map_append, pointsToBytes_append, List.length_map, List.length_append,
      wordLE_length, wordLE_bytes, ← pointsTo64_eq_pointsToBytes, Nat.reduceAdd]
    rw [ih]
    ac_rfl

def rawConvertStable (s0 sf : State) : Prop :=
  sf.sp = s0.sp ∧ sf.readReg64 .x0 = s0.readReg64 .x0 ∧
  sf.readReg64 .x1 = s0.readReg64 .x1 ∧ sf.readReg64 .x2 = s0.readReg64 .x2 ∧
  sf.readReg64 .x19 = s0.readReg64 .x19 ∧ sf.readReg64 .x20 = s0.readReg64 .x20 ∧
  sf.readReg64 .x21 = s0.readReg64 .x21 ∧ sf.readReg64 .x22 = s0.readReg64 .x22 ∧
  sf.readReg64 .x23 = s0.readReg64 .x23 ∧ sf.readReg64 .x24 = s0.readReg64 .x24 ∧
  sf.readReg64 .x25 = s0.readReg64 .x25 ∧ sf.readReg64 .x26 = s0.readReg64 .x26 ∧
  sf.readReg64 .x27 = s0.readReg64 .x27 ∧ sf.readReg64 .x28 = s0.readReg64 .x28 ∧
  sf.readReg64 .x29 = s0.readReg64 .x29 ∧ sf.readReg64 .lr = s0.readReg64 .lr ∧
  calleeSavedVRegs sf = calleeSavedVRegs s0 ∧ MallocngProcPreserved s0 sf

theorem rawConvertStable_trans {s0 sm sf : State}
    (hm : rawConvertStable s0 sm) (hf : rawConvertStable sm sf) : rawConvertStable s0 sf := by
  unfold rawConvertStable MallocngProcPreserved at *
  simp_all

/-- One real pointer-to-offset conversion iteration. -/
theorem raw_convert_item [RlpRawPlaced] (s0 : State) (input src dst : BitVec 64)
    (offset size remaining : Nat) (hb : remaining + 1 < 2^64)
    (hx8 : s0.readReg64 .x8 = dst + 8#64)
    (hx9 : s0.readReg64 .x9 = src + 8#64)
    (hx10 : s0.readReg64 .x10 = BitVec.ofNat 64 (remaining + 1))
    (hx25 : s0.readReg64 .x25 = input)
    (hpc : s0.pc = rawPl16.base + 1624#64) (hrun : s0.status = .Running) :
    SepWP (rawPurePC16.rebase rawPl16.base (fun _ => none))
      (rawPl16.base + (if remaining = 0 then 1652#64 else 1624#64)) s0
      ((src ↦₆₄ (input + BitVec.ofNat 64 offset)) ∗
        ((src + 8#64) ↦₆₄ BitVec.ofNat 64 size) ∗ memRegion dst 16)
      (sepPost (fun sf => rawConvertStable s0 sf ∧
        sf.readReg64 .x8 = dst + 24#64 ∧ sf.readReg64 .x9 = src + 24#64 ∧
        sf.readReg64 .x10 = BitVec.ofNat 64 remaining)
        ((src ↦₆₄ (input + BitVec.ofNat 64 offset)) ∗
          ((src + 8#64) ↦₆₄ BitVec.ofNat 64 size) ∗
          (dst ↦₆₄ BitVec.ofNat 64 offset) ∗ ((dst + 8#64) ↦₆₄ BitVec.ofNat 64 size))) := by
  have hsub : input + BitVec.ofNat 64 offset - input = BitVec.ofNat 64 offset := by bv_arith
  have hdec : BitVec.ofNat 64 (remaining + 1) - 1#64 = BitVec.ofNat 64 remaining := by bv_arith
  wp_conv_pre => rw [memRegion_split dst 8 8 (by decide)]
  simp only [memRegion_eight, sepExists_sepConj_left, sepExists_sepConj_right]
  repeat' (apply SepWP.exists_elim; intro)
  by_cases hz : remaining = 0
  · have hzero : BitVec.ofNat 64 remaining = 0#64 := by bv_arith
    iterate 7 wp_step
    unfold sepPost rawConvertStable MallocngProcPreserved
    simp only [hz, ↓reduceIte]
    wp_done
  · have hnz : BitVec.ofNat 64 remaining ≠ 0#64 := by bv_arith
    iterate 7 wp_step
    unfold sepPost rawConvertStable MallocngProcPreserved
    simp only [hz, ↓reduceIte]
    wp_done

/-- Complete actual descriptor conversion loop, preserving the temporary
borrowed-slice array and producing exactly the reviewed ItemSpan bytes. -/
theorem raw_convert_loop [RlpRawPlaced] (spans : List (Nat × Nat))
    (input src dst : BitVec 64) (s0 : State) (hne : spans ≠ [])
    (hb : 16 * spans.length < 2^64)
    (hx8 : s0.readReg64 .x8 = dst + 8#64)
    (hx9 : s0.readReg64 .x9 = src + 8#64)
    (hx10 : s0.readReg64 .x10 = BitVec.ofNat 64 spans.length)
    (hx25 : s0.readReg64 .x25 = input)
    (hpc : s0.pc = rawPl16.base + 1624#64) (hrun : s0.status = .Running) :
    SepWP (rawPurePC16.rebase rawPl16.base (fun _ => none)) (rawPl16.base + 1652#64) s0
      (rawSliceDescriptors src input spans ∗ memRegion dst (16 * spans.length))
      (sepPost (rawConvertStable s0)
        (rawSliceDescriptors src input spans ∗ rawSpanDescriptors dst spans)) := by
  induction spans generalizing src dst s0 with
  | nil => contradiction
  | cons span spans ih =>
    have hlen : 16 * (spans.length + 1) = 16 + 16 * spans.length := by omega
    wp_conv_pre => rw [rawSliceDescriptors, List.length_cons, hlen,
      memRegion_split dst 16 (16 * spans.length) (by simp only [List.length_cons] at hb; omega)]
    refine SepWP.bind_sepPost
      (raw_convert_item s0 input src dst span.1 span.2 spans.length
        (by simp only [List.length_cons] at hb; omega) hx8 hx9 hx10 hx25 hpc hrun)
      (F := rawSliceDescriptors (src + 16#64) input spans ∗
        memRegion (dst + 16#64) (16 * spans.length)) (by sep_entail) ?_
    intro sm hpcm hrunm ⟨hst, h8m, h9m, h10m⟩
    by_cases hz : spans = []
    · subst spans
      simp only [List.length_nil, ↓reduceIte] at hpcm
      apply SepWP.done hpcm hrunm
      unfold sepPost
      refine ⟨hst, ?_⟩
      simp only [rawSliceDescriptors, rawSpanDescriptors, List.length_nil,
        Nat.mul_zero, memRegion_zero, sepConj_emp]
      sep_entail
    · have hlenpos : spans.length ≠ 0 := by intro he; exact hz (List.eq_nil_of_length_eq_zero he)
      simp only [hlenpos, ↓reduceIte] at hpcm
      have h25m : sm.readReg64 .x25 = input := by unfold rawConvertStable at hst; simp_all
      have h8next : sm.readReg64 .x8 = (dst + 16#64) + 8#64 := by rw [h8m]; bv_arith
      have h9next : sm.readReg64 .x9 = (src + 16#64) + 8#64 := by rw [h9m]; bv_arith
      refine SepWP.done_sepPost
        (ih (src + 16#64) (dst + 16#64) sm hz
          (by simp only [List.length_cons] at hb; omega) h8next h9next h10m h25m hpcm hrunm)
        (F := (src ↦₆₄ (input + BitVec.ofNat 64 span.1)) ∗
          ((src + 8#64) ↦₆₄ BitVec.ofNat 64 span.2) ∗
          (dst ↦₆₄ BitVec.ofNat 64 span.1) ∗ ((dst + 8#64) ↦₆₄ BitVec.ofNat 64 span.2))
        (by sep_entail) (by intro sf _ _ hsf; exact rawConvertStable_trans hst hsf) ?_
      simp only [rawSliceDescriptors, rawSpanDescriptors]
      sep_entail

end CaseStudies.AlloyRlp.Proofs.Raw
