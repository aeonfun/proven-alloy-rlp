module

public import CaseStudies.AlloyRlp.Proofs.NestedVecAllocatorResume

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

theorem nestedOuter_finish_to_malloc_preserved [RlpTierCHeapPlaced] (s0 : State)
    (out : BitVec 64) (capacity : Nat) (hpos : 0 < capacity) (hcap : capacity < 2^58)
    (hpc : s0.pc = nestedPl46.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem)
    (hx0 : s0.readReg64 .x0 = out) (hx1 : s0.readReg64 .x1 = 0#64)
    (hx3 : s0.readReg64 .x3 = BitVec.ofNat 64 capacity)
    (hx4 : s0.readReg64 .x4 = 8#64) (hx5 : s0.readReg64 .x5 = 24#64) :
    SepWP (nestedPC46.rebase nestedPl46.base (fun _ => none)) (nestedMpl.base 22) s0
      (memRegion out 24 ∗ memRegion (s0.sp - 48#64) 48)
      (fun sf Q => ProofLib.NonSyscallPreserved s0 sf ∧
        sepPost (fun sf =>
        sf.sp = s0.sp - 48#64 ∧ sf.readReg64 .fp = s0.sp - 48#64 ∧
        sf.readReg64 .lr = nestedPl46.base + 120#64 ∧
        sf.readReg64 .x0 = BitVec.ofNat 64 (24 * capacity) ∧
        sf.readReg64 .x19 = out ∧ sf.readReg64 .x20 = BitVec.ofNat 64 (24 * capacity) ∧
        sf.readReg64 .x21 = 8#64 ∧ heapU64FinishStable s0 sf)
        (memRegion out 24 ∗ heapU64FinishSaved (s0.sp - 48#64) s0) sf Q) := by
  apply SepWP.lift_noSyscalls
    (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _)
  exact pure_nestedOuter_finish_to_malloc s0 out capacity hpos hcap hpc hrun hsp hcl hx0 hx1 hx3 hx4 hx5

theorem nestedOuter_finish_to_realloc_preserved [RlpTierCHeapPlaced] (s0 : State)
    (out data : BitVec 64) (oldCapacity capacity : Nat)
    (hold : 0 < oldCapacity) (holdb : oldCapacity < 2^64)
    (hpos : 0 < capacity) (hcap : capacity < 2^58)
    (hpc : s0.pc = nestedPl46.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem)
    (hx0 : s0.readReg64 .x0 = out)
    (hx1 : s0.readReg64 .x1 = BitVec.ofNat 64 oldCapacity)
    (hx2 : s0.readReg64 .x2 = data)
    (hx3 : s0.readReg64 .x3 = BitVec.ofNat 64 capacity)
    (hx4 : s0.readReg64 .x4 = 8#64) (hx5 : s0.readReg64 .x5 = 24#64) :
    SepWP (nestedPC46.rebase nestedPl46.base (fun _ => none)) (nestedMpl.base 30) s0
      (memRegion out 24 ∗ memRegion (s0.sp - 48#64) 48)
      (fun sf Q => ProofLib.NonSyscallPreserved s0 sf ∧
        sepPost (fun sf =>
        sf.sp = s0.sp - 48#64 ∧ sf.readReg64 .fp = s0.sp - 48#64 ∧
        sf.readReg64 .lr = nestedPl46.base + 92#64 ∧
        sf.readReg64 .x0 = data ∧ sf.readReg64 .x1 = BitVec.ofNat 64 (24 * capacity) ∧
        sf.readReg64 .x19 = out ∧ sf.readReg64 .x20 = BitVec.ofNat 64 (24 * capacity) ∧
        sf.readReg64 .x21 = 8#64 ∧ heapU64FinishStable s0 sf)
        (memRegion out 24 ∗ heapU64FinishSaved (s0.sp - 48#64) s0) sf Q) := by
  apply SepWP.lift_noSyscalls
    (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _)
  exact pure_nestedOuter_finish_to_realloc s0 out data oldCapacity capacity hold holdb hpos hcap hpc hrun hsp hcl hx0 hx1 hx2 hx3 hx4 hx5

theorem nestedOuter_grow_enter_preserved [RlpTierCHeapPlaced] (s0 : State)
    (vec data : BitVec 64) (capacity : Nat) (hcap : capacity < 2^62)
    (hpc : s0.pc = nestedPl45.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx0 : s0.readReg64 .x0 = vec) :
    SepWP (nestedPC45.rebase nestedPl45.base (fun _ => none)) nestedPl46.base s0
      ((vec ↦₆₄ BitVec.ofNat 64 capacity) ∗ ((vec + 8#64) ↦₆₄ data) ∗
        memRegion (s0.sp - 64#64) 64)
      (fun sf Q => ProofLib.NonSyscallPreserved s0 sf ∧
        sepPost (fun sf =>
        sf.sp = s0.sp - 64#64 ∧ sf.readReg64 .fp = s0.sp - 32#64 ∧
        sf.readReg64 .lr = nestedPl45.base + 60#64 ∧
        sf.readReg64 .x0 = s0.sp - 56#64 ∧
        sf.readReg64 .x1 = BitVec.ofNat 64 capacity ∧ sf.readReg64 .x2 = data ∧
        sf.readReg64 .x3 = BitVec.ofNat 64 (max (2 * capacity) 4) ∧
        sf.readReg64 .x4 = 8#64 ∧ sf.readReg64 .x5 = 24#64 ∧
        sf.readReg64 .x19 = vec ∧
        sf.readReg64 .x20 = BitVec.ofNat 64 (max (2 * capacity) 4) ∧
        heapU8GrowStable s0 sf)
        ((vec ↦₆₄ BitVec.ofNat 64 capacity) ∗ ((vec + 8#64) ↦₆₄ data) ∗
          memRegion (s0.sp - 64#64) 32 ∗ heapU8GrowSaved (s0.sp - 64#64) s0) sf Q) := by
  apply SepWP.lift_noSyscalls
    (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _)
  exact pure_nestedOuter_grow_enter s0 vec data capacity hcap hpc hrun hsp hx0

theorem nestedOuter_grow_return_preserved [RlpTierCHeapPlaced] (entry s0 : State)
    (vec oldData data : BitVec 64) (capacity newCapacity : Nat)
    (hpc : s0.pc = nestedPl45.base + 60#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hx19 : s0.readReg64 .x19 = vec)
    (hx20 : s0.readReg64 .x20 = BitVec.ofNat 64 newCapacity)
    (hstable : heapU8GrowStable entry s0) :
    SepWP (nestedPC45.rebase nestedPl45.base (fun _ => none)) (entry.readReg64 .lr) s0
      ((vec ↦₆₄ BitVec.ofNat 64 capacity) ∗ ((vec + 8#64) ↦₆₄ oldData) ∗
        memRegion s0.sp 8 ∗ ((s0.sp + 8#64) ↦₆₄ 0#64) ∗
        ((s0.sp + 16#64) ↦₆₄ data) ∗
        ((s0.sp + 24#64) ↦₆₄ BitVec.ofNat 64 (24 * newCapacity)) ∗
        heapU8GrowSaved s0.sp entry)
      (fun sf Q => ProofLib.NonSyscallPreserved s0 sf ∧
        sepPost (fun sf =>
        sf.sp = s0.sp + 64#64 ∧ CalleeSavedPreserved entry sf ∧
          sf.readReg64 .lr = entry.readReg64 .lr ∧ MallocngProcPreserved entry sf)
        ((vec ↦₆₄ BitVec.ofNat 64 newCapacity) ∗ ((vec + 8#64) ↦₆₄ data) ∗
          memRegion s0.sp 64) sf Q) := by
  apply SepWP.lift_noSyscalls
    (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _)
  exact pure_nestedOuter_grow_return entry s0 vec oldData data capacity newCapacity hpc hrun hsp hx19 hx20 hstable

end CaseStudies.AlloyRlp.Proofs
