module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawSlotRootCase
public import VerifiedLibraries.Mallocng.Proofs.Cost.RootLen

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
set_option Elab.async false

private theorem raw_slot_root_class_table :
    ((List.range 48).all fun sc => if 20 ≤ sc then
      (List.range 129).all fun u => decide (2048 < Cost.cntSel sc u * slotStride sc + 16)
      else true) = true := by
  decide +kernel

/-- All classes at recursion depth zero select root construction, for every
usage word. Saturation of the actual reviewed count model makes the finite
kernel-checked table cover arbitrary usage, including values above 128. -/
theorem raw_slot_depth_zero_count {sc : Nat} (hsc : sc < 48)
    (hDepth : allocSlotDepthBound sc = 0) (u : Nat) :
    2048 < Cost.cntSel sc u * slotStride sc + 16 := by
  have h20 : 20 ≤ sc := by
    unfold allocSlotDepthBound at hDepth
    split at hDepth
    · assumption
    · split at hDepth <;> (try split at hDepth) <;> omega
  have ht := List.all_eq_true.mp raw_slot_root_class_table sc (List.mem_range.mpr hsc)
  simp only [h20, ite_true] at ht
  have hu := List.all_eq_true.mp ht (min u 128) (List.mem_range.mpr (by omega))
  rw [← Cost.cntSel_min] at hu
  exact of_decide_eq_true hu

/-- Complete actual alloc_slot depth-induction base: every original entry
branch, all metadata/root execution, full caller post and restoring RET.
No recursive callee correctness, head/group shape or count-selection premise
is required. This is an internal allocator theorem at the real Tier C code. -/
theorem raw_slot_depth_zero_return [RlpRawPlaced]
    {sc req inflight : Nat} (hsc : sc < 48) (hReq : req ≤ nominalSlotCap sc)
    {γ : GhostName} {tp : BitVec 64} {liveCost peakCost peakCount : Nat} {st : MallocngSt}
    (hInflight : inflight + allocSlotDepthBound sc ≤ 6) (hCount : totalLiveCount st ≤ peakCount)
    (hDepth : allocSlotDepthBound sc = 0)
    (s0 : State) (hpc : s0.pc = rawPl26.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (htp : s0.tpidrEl0 = tp)
    (hw0 : (s0.readReg32 .x0).toNat = sc) (hx1 : (s0.readReg64 .x1).toNat = req)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl s0.mem) :
    SepWP (rawPC26.rebase rawPl26.base (fun _ => none)) (s0.readReg64 .lr) s0
      (stackFrame s0 ((allocSlotDepthBound sc + 1) * 96 + 224) ∗
       MallocngRoTablesA (rawAllocatorAddrs rawMpl) ∗
       MallocngCoreStInflightA inflight γ (rawAllocatorAddrs rawMpl)
         s0.brkStart s0.brk liveCost peakCost st ∗ MallocngRuntime (rawAllocatorAddrs rawMpl) tp)
      (sepPostState (fun sf => sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧
        alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl sf.mem ∧ physPlusRw s0 ≤ physPlusRw sf ∧
        rwBytes sf.mem ≤ rwBytes s0.mem + 4096 + allocSlotPlacedByteBound sc peakCount ∧
        s0.physMemAvail ≤ sf.physMemAvail + 4096 + allocSlotPlacedByteBound sc peakCount)
        (fun sf => rawSlotFullPostProp sc req inflight γ tp s0.brkStart liveCost peakCost peakCount st s0 sf ∗
          (if sf.brk = s0.brk then emp else
            memMapped s0.brk (if st.ctx.initDone = 0#32 then 8192 else 4096))))
      (fun sf => ⌜RawSlotGroupRootOom st s0 sf sc peakCount⌝) := by
  exact raw_slot_root_case_return hsc hReq hInflight hCount
    (fun hu => raw_slot_depth_zero_count hsc hDepth (st.ctx.usageByClass[sc]'hu).toNat)
    s0 hpc hrun hsp htp hw0 hx1 hcl

end CaseStudies.AlloyRlp.Proofs.Raw
