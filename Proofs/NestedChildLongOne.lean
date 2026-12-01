module

public import CaseStudies.AlloyRlp.Proofs.NestedChildEntry
public import CaseStudies.AlloyRlp.Proofs.HeapVecU8LongEntry

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/- Stop symbolic stepping at the declared cutpoint even when its spatial
post still needs normalization. This tactic only controls elaboration. -/
open Lean Meta Elab Tactic in
elab "nested_child_step_before_target" : tactic => withMainContext do
  let ty ← instantiateMVars (← getMainTarget)
  let args := ty.getAppArgs
  if ty.isAppOf ``SepWP && args.size ≥ 3 then
    let pc ← mkAppM ``State.pc #[args[2]!]
    if ← isDefEq (← whnf pc) args[1]! then throwError "at child cutpoint"
  evalTactic (← `(tactic| wp_step))

set_option hygiene false in
macro "nested_child_long_enter " field:term "," width:term : tactic =>
  `(tactic| (
    have hp : (184 ≤ first.toNat ∧ first.toNat ≤ 191) ∨ 248 ≤ first.toNat := by
      right; simp only [List.length_cons, List.length_nil] at hprefix; omega
    have hwidthNat : heapLongWidth first = $width := by
      simp only [List.length_cons, List.length_nil] at hprefix
      simp [heapLongWidth, hprefix]
    let rest : List UInt8 := $field ++ (payload ++ suffix)
    heap_long_entry first rest
    have hwidthExec : BitVec.zeroExtend 64
        (BitVec.zeroExtend 32 first.toBitVec -
          if (247#64).ult (BitVec.zeroExtend 64 first.toBitVec) = true then
            4294967287#32 else 4294967223#32) &&& 255#64 = BitVec.ofNat 64 $width := by
      simp only [List.length_cons, List.length_nil] at hprefix
      bv_bits
    have hcompare : (BitVec.ofNat 64 (heapLongWidth first)).ule
        (BitVec.ofNat 64 (first :: rest).length - 1#64) = true := by
      simp only [hwidthNat, rest, List.length_append, List.length_cons, List.length_nil] at *
      bv_arith
    have hd0v : d0.toBitVec.toNat = d0.toNat := rfl
    have hd0nz : BitVec.zeroExtend 64 d0.toBitVec ≠ 0#64 := by
      have hn : d0 ≠ 0 := by simpa using hzero
      have hnn : d0.toNat ≠ 0 := fun he => hn (UInt8.toNat_inj.mp he)
      bv_arith
    have hpayloadBound : payload.length < 2^64 := by
      simp only [rest, List.length_append, List.length_cons, List.length_nil] at hb
      omega
    have hpayloadNat : (BitVec.ofNat 64 payload.length).toNat = payload.length := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hpayloadBound]
    have hsmall : (BitVec.ofNat 64 (bigEndian $field)).ule 55#64 = false := by
      rw [← hsize]; bv_arith
    have hbody : (BitVec.ofNat 64 (bigEndian $field)).ule
        (BitVec.ofNat 64 (first :: rest).length - BitVec.ofNat 64 (1 + $width)) = true := by
      rw [← hsize]
      simp only [rest, List.length_append, List.length_cons, List.length_nil] at *
      bv_arith
    have hstring : (BitVec.zeroExtend 64 first.toBitVec).ult 248#64 = false := by
      simp only [List.length_cons, List.length_nil] at hprefix
      bv_arith
    have hrem : BitVec.ofNat 64 (first :: rest).length - BitVec.ofNat 64 (1 + $width) -
        BitVec.ofNat 64 payload.length = BitVec.ofNat 64 suffix.length := by
      simp only [rest, List.length_append, List.length_cons, List.length_nil]
      bv_arith
    have hbodyExec : (BitVec.ofNat 64 (first :: rest).length - BitVec.ofNat 64 (1 + $width)).ult
        (BitVec.ofNat 64 payload.length) = false := by
      simp only [rest, List.length_append, List.length_cons, List.length_nil] at *
      bv_arith
    have hstring32 : (BitVec.truncate 32 (BitVec.ofNat 64 first.toNat)).ult 248#32 = false := by
      simp only [List.length_cons, List.length_nil] at hprefix
      bv_bits
    have hlargeExec : (56#64).ule (BitVec.ofNat 64 payload.length) = true := by bv_arith
    have hwireSize := hsize.symm
    clear hsize
    unfold inputBytes nestedChildEntryRegs heapU8LoopLocals nestedChildSaved MallocngProcPreserved
    simp only [Reg.x0, Reg.x1] at hx0 hx1
    simp only [rest, List.append_cons, List.nil_append, List.map_cons, pointsToBytesRO_cons]
    simp only [rest, List.cons_append, List.nil_append] at *
    simp only [List.map_cons, pointsToBytesRO_cons]
    wp_steps
    repeat' (first | wp_done | (nested_child_step_before_target; wp_steps))
    all_goals
      try rw [← byte_zext d0]
      try simp only [pair_length]
      try simp only [pair_length, byte_zext, BitVec.or_zero, fold_byte_nat]
      try simp only [bigEndian, List.foldl_cons, List.foldl_nil, Nat.mul_zero, Nat.zero_add]
        at hwireSize hsmall hbody
      try simp only [hwireSize]
      wp_steps
      repeat' first
        | wp_done
        | (simp only [List.length_cons, List.length_append, List.length_nil, Nat.reduceAdd,
            pair_length, byte_zext, BitVec.or_zero, fold_byte_nat, hwireSize]
           wp_done)
        | (nested_child_step_before_target; wp_steps)
        | (simp only [List.length_cons, List.length_append, List.length_nil, Nat.reduceAdd,
            pair_length, byte_zext, BitVec.or_zero, fold_byte_nat, hwireSize]
           nested_child_step_before_target
           wp_steps)
      all_goals wp_done))

/-- A canonical one-byte long-list length enters the same first-item state.
The payload is opaque here, so this covers both future success and child-error
paths. Only the complete outer header is assumed. -/
theorem nestedChild_longList_one_enter [RlpTierCHeapPlaced] (s0 : State)
    (first : UInt8) (field payload suffix : List UInt8) (p out slice : BitVec 64)
    (hwidth : field.length = 1)
    (hprefix : first.toNat = 247 + field.length)
    (hzero : field.head? ≠ some 0)
    (hsize : payload.length = bigEndian field) (hlarge : 56 ≤ payload.length)
    (hb : (first :: (field ++ (payload ++ suffix))).length < 2^64)
    (hpc : s0.pc = nestedChildPl10.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hx0 : s0.readReg64 .x0 = out) (hx1 : s0.readReg64 .x1 = slice) :
    SepWP (nestedChildPC10.rebase nestedChildPl10.base (fun _ => none)) (nestedChildPl10.base + 400#64) s0
      (inputBytes p (first :: (field ++ (payload ++ suffix))) ∗
        memRegion (s0.sp - 128#64) 128 ∗ (slice ↦₆₄ p) ∗
        ((slice + 8#64) ↦₆₄ BitVec.ofNat 64 (first :: (field ++ (payload ++ suffix))).length))
      (sepPost (fun sf => nestedChildEntryRegs s0 sf out slice payload.length)
        (inputBytes p (first :: (field ++ (payload ++ suffix))) ∗
          (slice ↦₆₄ (p + BitVec.ofNat 64 (1 + field.length + payload.length))) ∗
          ((slice + 8#64) ↦₆₄ BitVec.ofNat 64 suffix.length) ∗
          heapU8LoopLocals (s0.sp - 128#64) (p + BitVec.ofNat 64 (1 + field.length))
            1#64 0 0 payload.length ∗
          memRegion (s0.sp - 88#64) 40 ∗ nestedChildSaved (s0.sp - 128#64) s0)) := by
  rcases field with _ | ⟨d0, tail⟩
  · simp at hwidth
  · have ht : tail = [] := by
      apply List.eq_nil_of_length_eq_zero
      simp only [List.length_cons] at hwidth
      omega
    subst tail
    nested_child_long_enter [d0], 1

end CaseStudies.AlloyRlp.Proofs
