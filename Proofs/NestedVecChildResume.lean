module

public import CaseStudies.AlloyRlp.Proofs.NestedVecPendingInsert

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Real child success extraction and capacity dispatch, rechecked without
syscalls so its exact VM/process preservation composes with real allocation. -/
theorem pure_nestedVec_child_resume [RlpTierCHeapPlaced] (s0 : State)
    (childData : BitVec 64) (childCapacity childLength used capacity : Nat)
    (hb : used < 2^64) (hc : capacity < 2^64)
    (hpc : s0.pc = nestedPl13.base + 408#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hfp : s0.readReg64 .fp = s0.sp + 80#64) :
    SepWP (nestedPurePC13.rebase nestedPl13.base (fun _ => none))
      (nestedPl13.base + (if used = capacity then 440#64 else 364#64)) s0
      (nestedChildOk (s0.sp + 48#64) childData childCapacity childLength ∗
        ((s0.sp + 8#64) ↦₆₄ BitVec.ofNat 64 capacity) ∗
        ((s0.sp + 24#64) ↦₆₄ BitVec.ofNat 64 used))
      (sepPost (fun sf => sf.readReg64 .x23 = BitVec.ofNat 64 childCapacity ∧
        sf.readReg64 .x24 = BitVec.ofNat 64 used ∧ sf.readReg64 .x25 = BitVec.ofNat 64 childLength ∧
        sf.readReg64 .x26 = childData ∧ nestedVecLoopStable s0 sf)
        (nestedChildOk (s0.sp + 48#64) childData childCapacity childLength ∗
          ((s0.sp + 8#64) ↦₆₄ BitVec.ofNat 64 capacity) ∗
          ((s0.sp + 24#64) ↦₆₄ BitVec.ofNat 64 used))) := by
  simp only [Reg.fp] at hfp
  unfold nestedChildOk nestedVecLoopStable MallocngProcPreserved
  by_cases he : used = capacity
  · subst used
    simp only [↓reduceIte]
    wp_steps
    wp_done
  · have hn : BitVec.ofNat 64 used ≠ BitVec.ofNat 64 capacity := by bv_arith
    simp only [he, ↓reduceIte]
    wp_steps
    wp_done

/-- The1248-byte shared child-call scratch also supplies the actual112-byte
outer growth frames,1024allocator bytes and an unused lower112-byte region. -/
theorem nestedVec_child_growth_scratch (sp : BitVec 64) :
    memRegion (sp - 224#64) 224 ∗ stackFrameAt (sp - 224#64) mallocngStackBytes =
      (memRegion (sp - 64#64) 64 ∗ memRegion (sp - 112#64) 48 ∗
        stackFrameAt (sp - 112#64) mallocngStackBytes) ∗ memRegion (sp - 1248#64) 112 := by
  have ha : memRegion (sp - 224#64) 224 ∗ stackFrameAt (sp - 224#64) mallocngStackBytes =
      stackFrameAt sp 1248 := by
    rw [show (1248 : Nat) = 224 + 1024 by decide, stackFrameAt_split sp 224 1024,
      stackFrameAt_eq_memRegion sp 224 (by decide)]
  have hb : memRegion (sp - 64#64) 64 ∗ memRegion (sp - 112#64) 48 ∗
      stackFrameAt (sp - 112#64) mallocngStackBytes = stackFrameAt sp 1136 := by
    rw [show (1136 : Nat) = 64 + 1072 by decide, stackFrameAt_split sp 64 1072,
      show (1072 : Nat) = 48 + 1024 by decide, stackFrameAt_split (sp - 64#64) 48 1024,
      stackFrameAt_eq_memRegion sp 64 (by decide),
      stackFrameAt_eq_memRegion (sp - 64#64) 48 (by decide),
      show sp - 64#64 - 48#64 = sp - 112#64 by bv_arith]
  rw [ha, hb, show (1248 : Nat) = 1136 + 112 by decide,
    stackFrameAt_split sp 1136 112, stackFrameAt_eq_memRegion (sp - 1136#64) 112 (by decide),
    show sp - 1136#64 - 112#64 = sp - 1248#64 by bv_arith]

theorem nestedVecNextCapacity_bounds (capacity used : Nat)
    (hr : used ≤ capacity) (hs : capacity ≤ 2 * used + 4) :
    used + 1 ≤ nestedVecNextCapacity capacity used ∧
      nestedVecNextCapacity capacity used ≤ 2 * (used + 1) + 4 := by
  unfold nestedVecNextCapacity
  split <;> constructor <;> omega

theorem nestedVecNextCapacity_reviewed (used : Nat) :
    nestedVecNextCapacity (tierCVecCapacity 4 0 used) used = tierCVecCapacity 4 0 (used + 1) := by
  have hb := (tierCVecCapacity_fresh_bounds 4 (by decide) used).1
  rw [tierCVecCapacity_fresh_step]
  unfold nestedVecNextCapacity
  split <;> split
  · omega
  · rfl
  · exact Nat.max_comm _ _
  · omega

end CaseStudies.AlloyRlp.Proofs
