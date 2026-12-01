module

public import CaseStudies.AlloyRlp.Proofs.HeapStringHeaderLong
public import CaseStudies.AlloyRlp.Proofs.HeapVecU8Entry

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

/-- Method frame after reading the complete long length, before checking the
size or the payload. The UTF-8 temporary is still uninitialized. -/
def heapDecodeStrSaved (sp : BitVec 64) (entry : State) : SepProp :=
  memRegion (sp - 64#64) 32 ∗ ((sp - 32#64) ↦₆₄ entry.readReg64 .fp) ∗
    ((sp - 24#64) ↦₆₄ entry.readReg64 .lr) ∗
    ((sp - 16#64) ↦₆₄ entry.readReg64 .x19) ∗ memRegion (sp - 8#64) 8

def heapDecodeStrFieldRegs (entry sf : State) (p cursor out : BitVec 64)
    (first : UInt8) (field tail : List UInt8) : Prop :=
  sf.sp = entry.sp - 64#64 ∧ sf.readReg64 .fp = entry.sp - 32#64 ∧
    sf.readReg64 .x0 = p ∧ sf.readReg64 .x1 = cursor ∧ sf.readReg64 .x19 = out ∧
    sf.readReg64 .x8 = BitVec.ofNat 64 tail.length ∧
    sf.readReg64 .x9 = BitVec.ofNat 64 (bigEndian field) ∧
    sf.readReg64 .x10 = BitVec.ofNat 64 first.toNat ∧
    sf.readReg64 .x11 = p + BitVec.ofNat 64 (1 + field.length) ∧
    sf.readReg64 .x20 = entry.readReg64 .x20 ∧ sf.readReg64 .x21 = entry.readReg64 .x21 ∧
    sf.readReg64 .x22 = entry.readReg64 .x22 ∧ sf.readReg64 .x23 = entry.readReg64 .x23 ∧
    sf.readReg64 .x24 = entry.readReg64 .x24 ∧ sf.readReg64 .x25 = entry.readReg64 .x25 ∧
    sf.readReg64 .x26 = entry.readReg64 .x26 ∧ sf.readReg64 .x27 = entry.readReg64 .x27 ∧
    sf.readReg64 .x28 = entry.readReg64 .x28 ∧ calleeSavedVRegs sf = calleeSavedVRegs entry ∧
    MallocngProcPreserved entry sf

theorem heapString_pair_length (a b : UInt8) :
    BitVec.zeroExtend 64
      (BitVec.truncate 32
        (BitVec.zeroExtend 64
            (BitVec.truncate 32
              (rev32_64
                (BitVec.zeroExtend 64
                  (BitVec.truncate 32
                    (BitVec.ofNat 64 a.toNat |||
                      BitVec.zeroExtend 64 (BitVec.zeroExtend 32 b.toBitVec <<< 8)))))) >>> 16)) =
      BitVec.ofNat 64 (256 * a.toNat + b.toNat) := by
  simpa only [byte_zext] using pair_length a b

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

open Lean Meta Elab Tactic in
elab "heap_str_field_steps" : tactic => do
  for _ in [:160] do
    let (_, off) ← ProofLib.getGoalEntryAndCurOff none
    if off == 476 then return
    evalTactic (← `(tactic| wp_step))
  throwError "long-field prefix exceeded instruction bound"

set_option hygiene false in
macro "heap_str_field " field:term "," width:term : tactic =>
  `(tactic| (
    have hv : first.toBitVec.toNat = first.toNat := rfl
    have hu : first.toNat < 256 := first.toBitVec.isLt
    have hsign : (BitVec.zeroExtend 64 (BitVec.truncate 32
      (BitVec.signExtend 64 first.toBitVec))).getLsbD 31 = true := by bv_bits
    have hge : (184#64).ule (BitVec.zeroExtend 64 first.toBitVec) = true := by bv_arith
    have hlist : (200#32).ule (BitVec.truncate 32
      (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 first.toBitVec + 8#32) &&& 255#64)) = false := by bv_bits
    have hwidthExec : BitVec.zeroExtend 64
      (BitVec.zeroExtend 32 first.toBitVec -
        if (247#64).ult (BitVec.zeroExtend 64 first.toBitVec) = true then
          4294967287#32 else 4294967223#32) &&& 255#64 = BitVec.ofNat 64 $width := by
      simp only [List.length_cons, List.length_nil] at hwidth
      unfold heapLongWidth at hwidth
      bv_bits
    have hnonzero : BitVec.ofNat 64 (first :: ($field ++ tail)).length ≠ 0#64 := by
      simp only [List.length_cons, List.length_append, List.length_nil] at *; bv_arith
    have hfield : (BitVec.ofNat 64 (first :: ($field ++ tail)).length - 1#64).ult
        (BitVec.ofNat 64 $width) = false := by
      simp only [List.length_cons, List.length_append, List.length_nil] at *; bv_arith
    have hd0nz : BitVec.zeroExtend 64 d0.toBitVec ≠ 0#64 := by
      have hn : d0 ≠ 0 := by simpa using hzero
      have hnn : d0.toNat ≠ 0 := fun he => hn (UInt8.toNat_inj.mp he)
      have hd0 : d0.toBitVec.toNat = d0.toNat := rfl
      bv_arith
    simp only [List.length_cons, List.length_append, List.length_nil] at hnonzero hfield hb
    unfold inputBytes heapDecodeStrSaved heapDecodeStrFieldRegs MallocngProcPreserved
    simp only [List.cons_append, List.nil_append, List.map_cons, pointsToBytesRO_cons]
    wp_conv_pre => rw [memRegion_split_sub s0.sp 64 32 32,
      memRegion_split_sub s0.sp 32 8 24, memRegion_split_sub s0.sp 24 8 16,
      memRegion_split_sub s0.sp 16 8 8]
    wp_conv_pre => simp only [memRegion_eight, sepExists_sepConj_left, sepExists_sepConj_right]
    repeat' (apply SepWP.exists_elim; intro)
    simp only [bigEndian, List.foldl_cons, List.foldl_nil, Nat.mul_zero, Nat.zero_add,
      List.length_cons, List.length_nil]
    heap_str_field_steps
    try simp only [pair_length, heapString_pair_length]
    try simp only [byte_zext, BitVec.or_zero, fold_byte_nat]
    wp_done))

/-- All eight actual long-field paths, including REV for width two and the
byte-accumulation loop for widths three through eight. No payload restriction. -/
theorem heapDecodeStr_long_field [RlpHeapPlaced] (s0 : State) (first : UInt8)
    (field tail : List UInt8) (p cursor out : BitVec 64)
    (hp : (184 ≤ first.toNat ∧ first.toNat ≤ 191) ∨ 248 ≤ first.toNat)
    (hwidth : field.length = heapLongWidth first) (hzero : field.head? ≠ some 0)
    (hb : (first :: (field ++ tail)).length < 2^64)
    (hpc : s0.pc = heapPl6.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hx0 : s0.readReg64 .x0 = out) (hx1 : s0.readReg64 .x1 = cursor) :
    SepWP (heapPC6.rebase heapPl6.base (fun _ => none)) (heapPl6.base + 476#64) s0
      (inputBytes p (first :: (field ++ tail)) ∗
        (cursor ↦₆₄ p) ∗ ((cursor + 8#64) ↦₆₄ BitVec.ofNat 64 (first :: (field ++ tail)).length) ∗
        memRegion (s0.sp - 64#64) 64)
      (sepPost (fun sf => heapDecodeStrFieldRegs s0 sf p cursor out first field tail)
        (inputBytes p (first :: (field ++ tail)) ∗
          (cursor ↦₆₄ (p + BitVec.ofNat 64 (1 + field.length))) ∗
          ((cursor + 8#64) ↦₆₄ BitVec.ofNat 64 tail.length) ∗ heapDecodeStrSaved s0.sp s0)) := by
  have hbounds := heapLongWidth_bounds first hp
  rcases field with _ | ⟨d0, _ | ⟨d1, _ | ⟨d2, _ | ⟨d3, _ | ⟨d4, _ |
    ⟨d5, _ | ⟨d6, _ | ⟨d7, rest⟩⟩⟩⟩⟩⟩⟩⟩
  · simp at hwidth; omega
  · heap_str_field [d0], 1
  · heap_str_field [d0, d1], 2
  · heap_str_field [d0, d1, d2], 3
  · heap_str_field [d0, d1, d2, d3], 4
  · heap_str_field [d0, d1, d2, d3, d4], 5
  · heap_str_field [d0, d1, d2, d3, d4, d5], 6
  · heap_str_field [d0, d1, d2, d3, d4, d5, d6], 7
  · have ht : rest = [] := by
      apply List.eq_nil_of_length_eq_zero
      simp only [List.length_cons] at hwidth
      omega
    subst rest
    heap_str_field [d0, d1, d2, d3, d4, d5, d6, d7], 8

/- Recheck the nonallocating method bodies for every caller supervisor. The
actual validator contract is itself supervisor-parametric. -/
open Lean Meta Elab Command in
run_cmd do
  let ns := `CaseStudies.AlloyRlp.Proofs
  for (source, target) in [(`heapDecodeStr_long_field, `heapDecodeStr_svc_long_field)] do
    let ci ← getConstInfo (ns ++ source)
    let body ← match ci with
      | .thmInfo v => pure v.value
      | .defnInfo v => pure v.value
      | .opaqueInfo v => pure v.value
      | _ => throwError "expected checked body for {source}"
    liftTermElabM do
      withLocalDeclD `svc (← mkArrow (mkConst ``Arm64.State) (mkConst ``Arm64.State)) fun svc => do
        let translate := fun (e : Expr) => e.replace fun
          | .const n us =>
            if n == ``heapPC6 then some (mkApp (.const ``heapSvcPC6 us) svc)
            else if n == ``Syscall.standard then some svc
            else if n.getPrefix == ns && n.getString!.startsWith "heapPC6_rebase_fetch_" then
              some (mkApp (.const (ns ++ Name.mkSimple
                (n.getString!.replace "heapPC6_" "heapSvcPC6_")) us) svc)
            else none
          | _ => none
        let type ← mkForallFVars #[svc] (translate ci.type)
        let value ← mkLambdaFVars #[svc] (translate body)
        addDecl (.thmDecl {
          name := ns ++ target
          levelParams := ci.levelParams
          type := type
          value := value })


end CaseStudies.AlloyRlp.Proofs
