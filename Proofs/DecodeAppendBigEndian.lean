module

public import CaseStudies.AlloyRlp.Proofs.DecodeAppendItem
public import CaseStudies.AlloyRlp.Proofs.Model

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

def appendFoldStable (s0 sf : State) : Prop :=
  appendItemStable s0 sf ∧ sf.readReg64 .x8 = s0.readReg64 .x8 ∧
    sf.readReg64 .x9 = s0.readReg64 .x9 ∧ sf.readReg64 .x10 = s0.readReg64 .x10

theorem appendFoldStable_trans {s0 sm sf : State}
    (hm : appendFoldStable s0 sm) (hf : appendFoldStable sm sf) : appendFoldStable s0 sf := by
  unfold appendFoldStable appendItemStable MallocngProcPreserved at *
  simp_all

/-- One iteration of the real narrow integer byte loop. The accumulator uses
machine-word modular arithmetic; no payload value is assumed or restricted. -/
theorem appendCore_be_step [RlpTierCHeapPlaced] (s0 : State) (p : BitVec 64)
    (digit : UInt8) (rest : List UInt8) (acc : Nat)
    (hb : (digit :: rest).length < 2^64)
    (hpc : s0.pc = tchPl0.base + 656#64) (hrun : s0.status = .Running)
    (hx11 : s0.readReg64 .x11 = p)
    (hx12 : s0.readReg64 .x12 = BitVec.ofNat 64 (digit :: rest).length)
    (hx20 : s0.readReg64 .x20 = BitVec.ofNat 64 acc) :
    SepWP (tchPC0.rebase tchPl0.base (fun _ => none))
      (tchPl0.base + (if rest.length = 0 then 672#64 else 656#64)) s0
      (inputBytes p (digit :: rest))
      (sepPost (fun sf =>
        sf.readReg64 .x11 = p + 1#64 ∧ sf.readReg64 .x12 = BitVec.ofNat 64 rest.length ∧
        sf.readReg64 .x20 = BitVec.ofNat 64 (256 * acc + digit.toNat) ∧ appendFoldStable s0 sf)
        (inputBytes p (digit :: rest))) := by
  have hrest : rest.length < 2^64 := by simp only [List.length_cons] at hb; omega
  have hcount : BitVec.ofNat 64 (digit :: rest).length - 1#64 =
      BitVec.ofNat 64 rest.length := by simp only [List.length_cons]; bv_arith
  have hv : digit.toBitVec.toNat = digit.toNat := rfl
  have hbyte : BitVec.zeroExtend 64 digit.toBitVec = BitVec.ofNat 64 digit.toNat := by bv_bits
  have hacc := fold_byte_nat acc digit
  by_cases hr : rest.length = 0
  all_goals
    have hguard : (BitVec.ofNat 64 rest.length == 0#64) = decide (rest.length = 0) := by
      by_cases hz : rest.length = 0
      · simp [hz]
      · have hne : BitVec.ofNat 64 rest.length ≠ 0#64 := by bv_arith
        simp [hz, hne]
    simp only [hr, decide_true, decide_false] at hguard
    simp only [hr, ↓reduceIte]
    simp only [Reg.x11, Reg.x12, Reg.x20] at hx11 hx12 hx20
    unfold appendFoldStable appendItemStable MallocngProcPreserved
    simp only [inputBytes, List.map_cons, pointsToBytesRO_cons]
    wp_steps 4
    wp_done

/-- The complete real narrow integer loop, proved by byte-count induction.
It reads exactly the supplied digits and retains all input ownership. -/
theorem appendCore_be_loop [RlpTierCHeapPlaced] (digits : List UInt8) (s0 : State)
    (p : BitVec 64) (acc : Nat) (hne : digits ≠ []) (hb : digits.length < 2^64)
    (hpc : s0.pc = tchPl0.base + 656#64) (hrun : s0.status = .Running)
    (hx11 : s0.readReg64 .x11 = p)
    (hx12 : s0.readReg64 .x12 = BitVec.ofNat 64 digits.length)
    (hx20 : s0.readReg64 .x20 = BitVec.ofNat 64 acc) :
    SepWP (tchPC0.rebase tchPl0.base (fun _ => none)) (tchPl0.base + 672#64) s0
      (inputBytes p digits)
      (sepPost (fun sf =>
        sf.readReg64 .x11 = p + BitVec.ofNat 64 digits.length ∧ sf.readReg64 .x12 = 0#64 ∧
        sf.readReg64 .x20 = BitVec.ofNat 64 (digits.foldl (fun n b => 256 * n + b.toNat) acc) ∧
        appendFoldStable s0 sf) (inputBytes p digits)) := by
  induction digits generalizing s0 p acc with
  | nil => exact False.elim (hne rfl)
  | cons digit rest ih =>
    have hs := appendCore_be_step s0 p digit rest acc hb hpc hrun hx11 hx12 hx20
    by_cases ht : rest = []
    · subst rest
      simpa only [List.length_nil, List.length_cons, ↓reduceIte, List.foldl_cons,
        List.foldl_nil] using hs
    · have hln : rest.length ≠ 0 := by
        have hp := List.length_pos_iff.mpr ht
        omega
      have hbt : rest.length < 2^64 := by simp only [List.length_cons] at hb; omega
      simp only [hln, ↓reduceIte] at hs
      refine SepWP.bind_sepPost hs (F := emp) (by rw [sepConj_emp]; exact Entails.refl _) ?_
      intro sm hpcm hrunm hregs
      rcases hregs with ⟨h11, h12, h20, hstable⟩
      refine SepWP.done_sepPost
        (ih sm (p + 1#64) (256 * acc + digit.toNat) ht hbt hpcm hrunm h11 h12 h20)
        (F := p ↦₈ᵣ digit.toBitVec)
        (by simp only [sepConj_emp, inputBytes, List.map_cons, pointsToBytesRO_cons]; sep_frame) ?_ ?_
      · intro sf _ _ hsf
        rcases hsf with ⟨hf11, hf12, hf20, hstable'⟩
        refine ⟨?_, hf12, ?_, appendFoldStable_trans hstable hstable'⟩
        · rw [hf11]
          simp only [List.length_cons]
          bv_arith
        · simpa only [List.foldl_cons] using hf20
      · simp only [inputBytes, List.map_cons, pointsToBytesRO_cons]
        sep_entail

end CaseStudies.AlloyRlp.Proofs
