module

public import CaseStudies.AlloyRlp.Proofs.DecodeAppendGrowPush
public import CaseStudies.AlloyRlp.Proofs.DecodeAppendChildSuccess

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- A canonical small child in a full vector reaches the actual growth call
setup with its value pending; no destination slot is accessed beforehand. -/
theorem appendCore_small_to_grow_pure [RlpTierCHeapPlaced] (s0 : State)
    (value : UInt8) (rest : List UInt8) (p vec data : BitVec 64) (capacity : Nat)
    (hv : value.toNat < 128) (hcap : capacity < 2^64)
    (hb : (appendSmallWire value ++ rest).length < 2^64)
    (hpc : s0.pc = tchPl0.base + 340#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx2 : s0.readReg64 .x2 = vec)
    (hx8 : s0.readReg64 .x8 = BitVec.ofNat 64 (appendSmallWire value ++ rest).length) :
    SepWP (tchPurePC0.rebase tchPl0.base (fun _ => none)) (tchPl0.base + 504#64) s0
      (appendRawVec vec data capacity capacity ∗ ((s0.sp + 8#64) ↦₆₄ p) ∗
        ((s0.sp + 16#64) ↦₆₄ BitVec.ofNat 64 (appendSmallWire value ++ rest).length) ∗
        inputBytes p (appendSmallWire value ++ rest))
      (sepPost (fun sf => sf.readReg64 .x22 = BitVec.ofNat 64 capacity ∧
        sf.readReg64 .x20 = BitVec.ofNat 64 value.toNat ∧ appendItemStable s0 sf)
        (appendRawVec vec data capacity capacity ∗
          ((s0.sp + 8#64) ↦₆₄ (p + 1#64)) ∗
          ((s0.sp + 16#64) ↦₆₄ BitVec.ofNat 64 rest.length) ∗
          inputBytes p (appendSmallWire value ++ rest))) := by
  have hvb : value.toBitVec.toNat = value.toNat := rfl
  have hcount : BitVec.ofNat 64 (rest.length + 1) - 1#64 = BitVec.ofNat 64 rest.length := by bv_arith
  simp only [Reg.x2, Reg.x8] at hx2 hx8
  unfold appendRawVec appendItemStable MallocngProcPreserved
  by_cases hz : value.toNat = 0
  · simp only [appendSmallWire, hz, ↓reduceIte, List.cons_append, List.nil_append,
      List.length_cons, inputBytes, List.map_cons, pointsToBytesRO_cons] at hx8 ⊢
    have he : BitVec.ofNat 64 value.toNat = 0#64 := by simp [hz]
    wp_steps 14
    wp_done
  · have hsign : (BitVec.signExtend 32 value.toBitVec).getLsbD 31 = false := by bv_bits
    have hnz : BitVec.zeroExtend 32 value.toBitVec ≠ 0#32 := by bv_arith
    have hval : BitVec.zeroExtend 64 value.toBitVec = BitVec.ofNat 64 value.toNat := by bv_bits
    simp only [appendSmallWire, hz, ↓reduceIte, List.cons_append, List.nil_append,
      List.length_cons, inputBytes, List.map_cons, pointsToBytesRO_cons] at hx8 ⊢
    wp_steps 14
    wp_done

/-- Canonical one-to-eight-digit decoding and cursor stores reach the same
actual growth cutpoint whenever the vector is full. -/
theorem appendCore_integer_to_grow_pure [RlpTierCHeapPlaced] (s0 : State)
    (first digit : UInt8) (digits suffix : List UInt8) (p vec data : BitVec 64) (capacity : Nat)
    (hp : first.toNat = 129 + digits.length) (hw : digits.length ≤ 7)
    (hz : digit.toNat ≠ 0) (hc : digits = [] → 128 ≤ digit.toNat)
    (hcap : capacity < 2^64) (hb : (first :: digit :: (digits ++ suffix)).length < 2^64)
    (hpc : s0.pc = tchPl0.base + 340#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx2 : s0.readReg64 .x2 = vec)
    (hx8 : s0.readReg64 .x8 = BitVec.ofNat 64 (first :: digit :: (digits ++ suffix)).length) :
    SepWP (tchPurePC0.rebase tchPl0.base (fun _ => none)) (tchPl0.base + 504#64) s0
      (((s0.sp + 8#64) ↦₆₄ p) ∗ inputBytes p (first :: digit :: (digits ++ suffix)) ∗
        appendRawVec vec data capacity capacity ∗
        ((s0.sp + 16#64) ↦₆₄ BitVec.ofNat 64 (first :: digit :: (digits ++ suffix)).length))
      (sepPost (fun sf => sf.readReg64 .x22 = BitVec.ofNat 64 capacity ∧
        sf.readReg64 .x20 = BitVec.ofNat 64 (bigEndian (digit :: digits)) ∧ appendItemStable s0 sf)
        (appendRawVec vec data capacity capacity ∗
          ((s0.sp + 8#64) ↦₆₄ (p + BitVec.ofNat 64 (2 + digits.length))) ∗
          ((s0.sp + 16#64) ↦₆₄ BitVec.ofNat 64 suffix.length) ∗
          inputBytes p (first :: digit :: (digits ++ suffix)))) := by
  have hremaining : (first :: digit :: (digits ++ suffix)).length - ((digit :: digits).length + 1) =
      suffix.length := by simp only [List.length_cons, List.length_append]; omega
  have hwidth : (digit :: digits).length + 1 = 2 + digits.length := by simp only [List.length_cons]; omega
  refine SepWP.bind_sepPost
    (appendCore_integer_decode_pure s0 first digit digits suffix p hp hw hz hc hb hpc hrun hsp hx8)
    (F := appendRawVec vec data capacity capacity ∗
      ((s0.sp + 16#64) ↦₆₄ BitVec.ofNat 64 (first :: digit :: (digits ++ suffix)).length))
    (by sep_frame) ?_
  intro sm hpcm hrunm hm
  rcases hm with ⟨h8, h9, h10, h20, hstable⟩
  have hspm : sm.sp = s0.sp := hstable.1
  have h2m : sm.readReg64 .x2 = vec := hstable.2.2.2.1.trans hx2
  have ha := appendCore_advance_to_push_pure sm p vec data capacity capacity (digit :: digits).length
    (first :: digit :: (digits ++ suffix)).length hb
    (by simp only [List.length_cons, List.length_append]; omega) hcap hcap hpcm hrunm
    (by simpa only [State.spAligned, hspm] using hsp) h2m h8 h9 h10
  simp only [↓reduceIte, hremaining, hwidth] at ha
  refine SepWP.done_sepPost ha (F := inputBytes p (first :: digit :: (digits ++ suffix))) ?_ ?_ ?_
  · simp only [hspm]; sep_frame
  · intro sf _ _ hf
    exact ⟨hf.1, hf.2.1.trans h20, appendItemStable_trans hstable hf.2.2⟩
  · simp only [hspm]; sep_frame

/-- The reviewed decoder result alone determines every successful full-vector
child's actual machine path to the growth call. -/
theorem appendCore_child_to_grow_pure [RlpTierCHeapPlaced] (s0 : State)
    (bytes : List UInt8) (value consumed : Nat) (p vec data : BitVec 64) (capacity : Nat)
    (hd : decodeU64 bytes = .ok (value, consumed)) (hcap : capacity < 2^64)
    (hb : bytes.length < 2^64) (hpc : s0.pc = tchPl0.base + 340#64)
    (hrun : s0.status = .Running) (hsp : s0.spAligned = true)
    (hx2 : s0.readReg64 .x2 = vec) (hx8 : s0.readReg64 .x8 = BitVec.ofNat 64 bytes.length) :
    SepWP (tchPurePC0.rebase tchPl0.base (fun _ => none)) (tchPl0.base + 504#64) s0
      (appendRawVec vec data capacity capacity ∗ ((s0.sp + 8#64) ↦₆₄ p) ∗
        ((s0.sp + 16#64) ↦₆₄ BitVec.ofNat 64 bytes.length) ∗ inputBytes p bytes)
      (sepPost (fun sf => sf.readReg64 .x22 = BitVec.ofNat 64 capacity ∧
        sf.readReg64 .x20 = BitVec.ofNat 64 value ∧ appendItemStable s0 sf)
        (appendRawVec vec data capacity capacity ∗
          ((s0.sp + 8#64) ↦₆₄ (p + BitVec.ofNat 64 consumed)) ∗
          ((s0.sp + 16#64) ↦₆₄ BitVec.ofNat 64 (bytes.drop consumed).length) ∗ inputBytes p bytes)) := by
  have hshape := appendU64SuccessShape_of_decode bytes value consumed hd
  cases hshape with
  | small value suffix hv =>
    have hdrop : (appendSmallWire value ++ suffix).drop 1 = suffix := by
      unfold appendSmallWire
      split <;> simp
    rw [hdrop]
    exact appendCore_small_to_grow_pure s0 value suffix p vec data capacity hv hcap hb hpc hrun hsp hx2 hx8
  | integer first digit digits suffix hp hw hz hc =>
    have hdrop : (first :: digit :: (digits ++ suffix)).drop (2 + digits.length) = suffix := by
      rw [show 2 + digits.length = (digits.length + 1) + 1 by omega]
      simp only [List.drop_succ_cons, List.drop_append, List.drop_length, List.nil_append,
        Nat.sub_self, List.drop_zero]
    rw [hdrop]
    refine SepWP.done_sepPost
      (appendCore_integer_to_grow_pure s0 first digit digits suffix p vec data capacity
        hp hw hz hc hcap hb hpc hrun hsp hx2 hx8)
      (F := emp) (by rw [sepConj_emp]; sep_frame) ?_ ?_
    · intro sf _ _ hf; exact hf
    · rw [sepConj_emp]; sep_frame

open Lean Meta Elab Command in
run_cmd do
  let ns := `CaseStudies.AlloyRlp.Proofs
  for name in ["appendCore_small_to_grow", "appendCore_integer_to_grow", "appendCore_child_to_grow"] do
    let source := ns ++ Name.mkSimple (name ++ "_pure")
    let target := ns ++ Name.mkSimple (name ++ "_preserved")
    liftTermElabM do
      let ci ← getConstInfo source
      forallTelescope ci.type fun xs _ => do
        let hno := mkApp (mkConst ``appendCore0_noHooks) xs[0]!
        let hsvc ← mkEqRefl (mkConst ``Syscall.standard)
        let hpure := mkAppN (mkConst source) xs
        let prf ← mkAppM ``append_segment_preserved #[hno, hsvc, hpure]
        let value ← mkLambdaFVars xs prf
        let type ← inferType value
        addDecl (.thmDecl { name := target, levelParams := ci.levelParams, type, value })

end CaseStudies.AlloyRlp.Proofs
