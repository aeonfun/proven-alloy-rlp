module

public import CaseStudies.AlloyRlp.Proofs.NestedVecEncodeChild

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

def nestedEncodeLoopStable (s0 sf : State) : Prop :=
  sf.sp = s0.sp ∧ sf.readReg64 .fp = s0.readReg64 .fp ∧
    sf.readReg64 .x23 = s0.readReg64 .x23 ∧ sf.readReg64 .x24 = s0.readReg64 .x24 ∧
    sf.readReg64 .x26 = s0.readReg64 .x26 ∧ sf.readReg64 .x27 = s0.readReg64 .x27 ∧
    calleeSavedVRegs sf = calleeSavedVRegs s0 ∧ MallocngProcPreserved s0 sf

theorem nestedEncodeLoopStable_trans {s0 sm sf : State}
    (hm : nestedEncodeLoopStable s0 sm) (hf : nestedEncodeLoopStable sm sf) :
    nestedEncodeLoopStable s0 sf := by
  unfold nestedEncodeLoopStable MallocngProcPreserved at *
  simp_all

/-- Actual descriptor advance and last-child branch after complete output. -/
theorem pure_nestedVec_encode_advance [RlpTierCHeapPlaced] (s0 : State)
    (record endPtr : BitVec 64) (last : Bool)
    (hlast : (record + 24#64 == endPtr) = last)
    (hpc : s0.pc = nestedPl15.base + 612#64) (hrun : s0.status = .Running)
    (hx19 : s0.readReg64 .x19 = record) (hx24 : s0.readReg64 .x24 = endPtr) :
    SepWP (nestedPurePC15.rebase nestedPl15.base (fun _ => none))
      (nestedPl15.base + (if last then 1068#64 else 624#64)) s0 emp
      (sepPost (fun sf => sf.readReg64 .x19 = record + 24#64 ∧
        sf.readReg64 .x21 = s0.readReg64 .x21 ∧ nestedEncodeLoopStable s0 sf) emp) := by
  simp only [Reg.x19, Reg.x24] at hx19 hx24
  unfold nestedEncodeLoopStable MallocngProcPreserved
  cases last <;> simp only [Bool.false_eq_true, ↓reduceIte] at *
  all_goals wp_steps; wp_done

/-- Complete arbitrary-child output and actual descriptor advance. -/
theorem nestedVec_encode_child_step [RlpTierCHeapPlaced] (s0 : State)
    (values : List UInt8) (record p endPtr data : BitVec 64) (capacity used : Nat) (last : Bool)
    (hb : values.length < 2^64) (hpay : byteListPayloadLength values < 2^64)
    (hcap : capacity < 2^64) (hfit : used + (encodeVecU8 values).length ≤ capacity)
    (hlast : (record + 24#64 == endPtr) = last)
    (hpc : s0.pc = nestedPl15.base + 624#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hfp : s0.readReg64 .fp = s0.sp + 80#64)
    (hx19 : s0.readReg64 .x19 = record) (hx21 : s0.readReg64 .x21 = BitVec.ofNat 64 used)
    (hx24 : s0.readReg64 .x24 = endPtr)
    (hx26 : s0.readReg64 .x26 = 1#64) (hx27 : s0.readReg64 .x27 = 129#64)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem) :
    SepWP (nestedPC15.rebase nestedPl15.base (fun _ => none))
      (nestedPl15.base + (if last then 1068#64 else 624#64)) s0
      (nestedLengthChild record p values ∗
        ((s0.sp + 48#64) ↦₆₄ BitVec.ofNat 64 capacity) ∗ ((s0.sp + 56#64) ↦₆₄ data) ∗
        ((s0.sp + 64#64) ↦₆₄ BitVec.ofNat 64 used) ∗ memRegion (s0.sp + 72#64) 8 ∗
        memRegion (data + BitVec.ofNat 64 used) (encodeVecU8 values).length)
      (sepPost (fun sf => ProofLib.NonSyscallPreserved s0 sf ∧
        sf.readReg64 .x19 = record + 24#64 ∧
        sf.readReg64 .x21 = BitVec.ofNat 64 (used + (encodeVecU8 values).length) ∧
        nestedEncodeLoopStable s0 sf)
        (nestedLengthChild record p values ∗
          ((s0.sp + 48#64) ↦₆₄ BitVec.ofNat 64 capacity) ∗ ((s0.sp + 56#64) ↦₆₄ data) ∗
          ((s0.sp + 64#64) ↦₆₄ BitVec.ofNat 64 (used + (encodeVecU8 values).length)) ∗
          memRegion (s0.sp + 72#64) 8 ∗
          pointsToBytes (data + BitVec.ofNat 64 used) ((encodeVecU8 values).map UInt8.toBitVec))) := by
  have hchild := nestedVec_encode_child s0 values record p data capacity used hb hpay hcap hfit
    hpc hrun hsp hfp hx19 hx21 hx26 hx27 hcl
  refine SepWP.bind_sepPost hchild (F := emp) (by simp only [sepConj_emp]; exact Entails.refl _) ?_
  intro sm hpcm hrunm hm
  rcases hm with ⟨hvm, h21m, hstablem⟩
  have hnext := nestedEncode_lift_pure (pure_nestedVec_encode_advance sm record endPtr last hlast
    hpcm hrunm (hstablem.2.2.1.trans hx19) (hstablem.2.2.2.2.1.trans hx24))
  refine SepWP.done_sepPost hnext (F := _) (by simp only [emp_sepConj]; exact Entails.refl _) ?_ ?_
  · intro sf _ _ hf
    rcases hf with ⟨hvf, h19f, h21f, hstablef⟩
    refine ⟨hvm.trans hvf, h19f, h21f.trans h21m, ?_⟩
    unfold nestedEncodeChildStable nestedEncodeLoopStable MallocngProcPreserved at *
    simp_all
  · simp only [emp_sepConj, sepConj_emp]
    exact Entails.refl _

end CaseStudies.AlloyRlp.Proofs
