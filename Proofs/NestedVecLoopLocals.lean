module

public import CaseStudies.AlloyRlp.Proofs.NestedVecChildCall
public import CaseStudies.AlloyRlp.Proofs.NestedVecDecodedLayout

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- The five exact outer-loop stack words, with the Rust child Result separate. -/
def nestedVecLoopLocals (sp p data : BitVec 64) (capacity used remaining : Nat) : SepProp :=
  ((sp + 8#64) ↦₆₄ BitVec.ofNat 64 capacity) ∗ ((sp + 16#64) ↦₆₄ data) ∗
    ((sp + 24#64) ↦₆₄ BitVec.ofNat 64 used) ∗ ((sp + 32#64) ↦₆₄ p) ∗
    ((sp + 40#64) ↦₆₄ BitVec.ofNat 64 remaining)

def nestedVecLoopStable (s0 sf : State) : Prop :=
  sf.sp = s0.sp ∧ sf.readReg64 .fp = s0.readReg64 .fp ∧
    sf.readReg64 .x19 = s0.readReg64 .x19 ∧ sf.readReg64 .x20 = s0.readReg64 .x20 ∧
    sf.readReg64 .x21 = s0.readReg64 .x21 ∧ sf.readReg64 .x22 = s0.readReg64 .x22 ∧
    sf.readReg64 .x27 = s0.readReg64 .x27 ∧ sf.readReg64 .x28 = s0.readReg64 .x28 ∧
    calleeSavedVRegs sf = calleeSavedVRegs s0 ∧ MallocngProcPreserved s0 sf

/-- The actual child success tag/parts extraction, capacity guard and complete
non-growing descriptor insertion. The child allocation itself remains framed. -/
theorem pure_nestedVec_child_push [RlpTierCHeapPlaced] (s0 : State)
    (p data childData : BitVec 64) (capacity used remaining childCapacity childLength : Nat)
    (hroom : used < capacity) (hcap : capacity < 2^64) (hrem : remaining < 2^64)
    (hpc : s0.pc = nestedPl13.base + 408#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hfp : s0.readReg64 .fp = s0.sp + 80#64)
    (hx20 : s0.readReg64 .x20 = 24#64) :
    let row := data + BitVec.ofNat 64 (24 * used)
    SepWP (nestedPurePC13.rebase nestedPl13.base (fun _ => none))
      (nestedPl13.base + (if remaining = 0 then 528#64 else 396#64)) s0
      (nestedVecLoopLocals s0.sp p data capacity used remaining ∗
        nestedChildOk (s0.sp + 48#64) childData childCapacity childLength ∗ memRegion row 24)
      (sepPost (fun sf => sf.readReg64 .x24 = BitVec.ofNat 64 (used + 1) ∧ nestedVecLoopStable s0 sf)
        (nestedVecLoopLocals s0.sp p data capacity (used + 1) remaining ∗
          nestedChildOk (s0.sp + 48#64) childData childCapacity childLength ∗
          (row ↦₆₄ BitVec.ofNat 64 childCapacity) ∗ ((row + 8#64) ↦₆₄ childData) ∗
          ((row + 16#64) ↦₆₄ BitVec.ofNat 64 childLength))) := by
  dsimp only
  have hn : BitVec.ofNat 64 used ≠ BitVec.ofNat 64 capacity := by bv_arith
  have hrow : BitVec.ofNat 64 used * 24#64 + data = data + BitVec.ofNat 64 (24 * used) := by bv_arith
  have hinc : BitVec.ofNat 64 used + 1#64 = BitVec.ofNat 64 (used + 1) := by bv_arith
  simp only [Reg.fp, Reg.x20] at hfp hx20
  unfold nestedVecLoopLocals nestedChildOk nestedVecLoopStable MallocngProcPreserved
  wp_conv_pre =>
    rw [memRegion_split (data + BitVec.ofNat 64 (24 * used)) 8 16 (by decide),
      memRegion_split (data + BitVec.ofNat 64 (24 * used) + 8#64) 8 8 (by decide)]
  simp only [memRegion_eight, sepExists_sepConj_left, sepExists_sepConj_right]
  repeat' (apply SepWP.exists_elim; intro)
  by_cases hz : remaining = 0
  · subst remaining
    simp only [↓reduceIte]
    wp_steps
    wp_done
  · have hr : BitVec.ofNat 64 remaining ≠ 0#64 := by bv_arith
    simp only [hz, ↓reduceIte]
    wp_steps
    wp_done

/-- The actual post-grow instruction is a backedge to the same descriptor
insertion proved above; it changes no register or memory. -/
theorem pure_nestedVec_grow_resume [RlpTierCHeapPlaced] (s0 : State)
    (hpc : s0.pc = nestedPl13.base + 448#64) (hrun : s0.status = .Running) :
    SepWP (nestedPurePC13.rebase nestedPl13.base (fun _ => none)) (nestedPl13.base + 364#64) s0 emp
      (sepPost (fun sf => sf = s0.setPC (nestedPl13.base + 364#64)) emp) := by
  wp_steps
  wp_done

/-- A returned Rust Ok payload owns every one of its32bytes, which become
ordinary scratch before the next child call. -/
theorem nestedChildOk_forget (out data : BitVec 64) (capacity length : Nat) :
    nestedChildOk out data capacity length ⊢ memRegion out 32 := by
  unfold nestedChildOk
  rw [memRegion_split out 8 24 (by decide), memRegion_split (out + 8#64) 8 16 (by decide),
    memRegion_split (out + 8#64 + 8#64) 8 8 (by decide),
    show out + 8#64 + 8#64 = out + 16#64 by bv_arith,
    show out + 16#64 + 8#64 = out + 24#64 by bv_arith]
  exact sepConj_mono (pointsTo64_entails_memRegion _ _)
    (sepConj_mono (pointsTo64_entails_memRegion _ _)
      (sepConj_mono (pointsTo64_entails_memRegion _ _) (pointsTo64_entails_memRegion _ _)))

/-- Complete shared scratch for child calls, viewed either as the child's
224-byte helper/growth frames plus mallocng scratch, or the outer free's
mallocng scratch plus the unused lower224bytes. -/
theorem nestedVec_child_cleanup_scratch (sp : BitVec 64) :
    memRegion (sp - 224#64) 224 ∗ stackFrameAt (sp - 224#64) mallocngStackBytes =
      stackFrameAt sp mallocngStackBytes ∗ memRegion (sp - 1248#64) 224 := by
  have hf : memRegion (sp - 224#64) 224 ∗
      stackFrameAt (sp - 224#64) mallocngStackBytes = stackFrameAt sp 1248 := by
    rw [show (1248 : Nat) = 224 + 1024 by decide, stackFrameAt_split sp 224 1024,
      stackFrameAt_eq_memRegion sp 224 (by decide)]
  rw [hf, show (1248 : Nat) = 1024 + 224 by decide,
    stackFrameAt_split sp 1024 224,
    stackFrameAt_eq_memRegion (sp - 1024#64) 224 (by decide)]
  have ha : sp - 1024#64 - 224#64 = sp - 1248#64 := by bv_arith
  rw [ha]

end CaseStudies.AlloyRlp.Proofs
