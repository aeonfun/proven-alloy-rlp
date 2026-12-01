module

public import CaseStudies.AlloyRlp.Proofs.NestedVecHeader

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

def nestedVecPushStable (s0 sf : State) : Prop :=
  sf.sp = s0.sp ∧ sf.readReg64 .fp = s0.readReg64 .fp ∧ sf.readReg64 .lr = s0.readReg64 .lr ∧
    sf.readReg64 .x19 = s0.readReg64 .x19 ∧ sf.readReg64 .x20 = s0.readReg64 .x20 ∧
    sf.readReg64 .x21 = s0.readReg64 .x21 ∧ sf.readReg64 .x22 = s0.readReg64 .x22 ∧
    sf.readReg64 .x23 = s0.readReg64 .x23 ∧ sf.readReg64 .x25 = s0.readReg64 .x25 ∧
    sf.readReg64 .x26 = s0.readReg64 .x26 ∧ sf.readReg64 .x27 = s0.readReg64 .x27 ∧
    sf.readReg64 .x28 = s0.readReg64 .x28 ∧
    calleeSavedVRegs sf = calleeSavedVRegs s0 ∧ MallocngProcPreserved s0 sf

/-- Actual descriptor insertion, including all three Rust capacity/data/length
words, initialized-length update and remaining-input branch. The fresh child
and its allocation token can stay framed. This is also the target of the
post-growth backedge at +448. -/
theorem nestedVec_push [RlpTierCHeapPlaced] (s0 : State)
    (data childData : BitVec 64) (length remaining childCapacity childLength : Nat)
    (hrem : remaining < 2^64)
    (hpc : s0.pc = nestedPl13.base + 364#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hx20 : s0.readReg64 .x20 = 24#64)
    (hx23 : s0.readReg64 .x23 = BitVec.ofNat 64 childCapacity)
    (hx24 : s0.readReg64 .x24 = BitVec.ofNat 64 length)
    (hx25 : s0.readReg64 .x25 = BitVec.ofNat 64 childLength)
    (hx26 : s0.readReg64 .x26 = childData) :
    let row := data + BitVec.ofNat 64 (24 * length)
    SepWP (nestedPC13.rebase nestedPl13.base (fun _ => none))
      (nestedPl13.base + (if remaining = 0 then 528#64 else 396#64)) s0
      (((s0.sp + 16#64) ↦₆₄ data) ∗ ((s0.sp + 40#64) ↦₆₄ BitVec.ofNat 64 remaining) ∗
        memRegion (s0.sp + 24#64) 8 ∗ memRegion row 24)
      (sepPost (fun sf => sf.readReg64 .x24 = BitVec.ofNat 64 (length + 1) ∧ nestedVecPushStable s0 sf)
        (((s0.sp + 16#64) ↦₆₄ data) ∗ ((s0.sp + 40#64) ↦₆₄ BitVec.ofNat 64 remaining) ∗
          ((s0.sp + 24#64) ↦₆₄ BitVec.ofNat 64 (length + 1)) ∗
          (row ↦₆₄ BitVec.ofNat 64 childCapacity) ∗ ((row + 8#64) ↦₆₄ childData) ∗
          ((row + 16#64) ↦₆₄ BitVec.ofNat 64 childLength))) := by
  dsimp only
  have hrow : BitVec.ofNat 64 length * 24#64 + data =
      data + BitVec.ofNat 64 (24 * length) := by bv_arith
  have hinc : BitVec.ofNat 64 length + 1#64 = BitVec.ofNat 64 (length + 1) := by bv_arith
  simp only [Reg.x20, Reg.x23, Reg.x24, Reg.x25, Reg.x26] at hx20 hx23 hx24 hx25 hx26
  wp_conv_pre =>
    rw [memRegion_split (data + BitVec.ofNat 64 (24 * length)) 8 16 (by decide),
      memRegion_split (data + BitVec.ofNat 64 (24 * length) + 8#64) 8 8 (by decide)]
  simp only [memRegion_eight, sepExists_sepConj_left, sepExists_sepConj_right]
  repeat' (apply SepWP.exists_elim; intro)
  unfold nestedVecPushStable MallocngProcPreserved
  by_cases hz : remaining = 0
  · subst remaining
    simp only [↓reduceIte]
    wp_steps
    wp_done
  · have hnz : BitVec.ofNat 64 remaining ≠ 0#64 := by bv_arith
    simp only [hz, ↓reduceIte]
    wp_steps
    wp_done

end CaseStudies.AlloyRlp.Proofs

/- Recheck the actual allocation-free insertion with noSyscalls, for exact
permission/physical/VM preservation when composed after real growth. -/
open Lean Meta Elab Command in
run_cmd do
  let ns := `CaseStudies.AlloyRlp.Proofs
  let .thmInfo ci ← getConstInfo ``CaseStudies.AlloyRlp.Proofs.nestedVec_push |
    throwError "expected theorem"
  let translate := fun (e : Expr) => e.replace fun
    | .const n us =>
      if n == ``CaseStudies.AlloyRlp.Proofs.nestedPC13 then
        some (.const ``CaseStudies.AlloyRlp.Proofs.nestedPurePC13 us)
      else if n == ``Arm64.Syscall.standard || n == ``Arm64.execSyscall then
        some (.const ``Arm64.noSyscalls us)
      else if n.getPrefix == ns && n.getString!.startsWith "nestedPC13_rebase_fetch_" then
        some (.const (ns ++ Name.mkSimple (n.getString!.replace "nestedPC13_" "nestedPurePC13_")) us)
      else none
    | _ => none
  liftTermElabM do
    addDecl (.thmDecl {
      name := ns ++ `pure_nestedVec_push
      levelParams := ci.levelParams
      type := translate ci.type
      value := translate ci.value })
