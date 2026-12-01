module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawSlotRecursive

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

/-- Internal callable contract for the complete actual recursive allocator.
The size/count/depth facts are the allocator's internal calling convention;
they are derived from the real malloc dispatch at its call site. -/
def rawSlotRecursiveSpec [RlpRawPlaced] (sc req inflight : Nat)
    (γ : GhostName) (tp : BitVec 64) (liveCost peakCost peakCount : Nat) (st : MallocngSt) : Spec Unit where
  pre := fun _ s0 =>
    ⌜s0.tpidrEl0 = tp ∧ (s0.readReg32 .x0).toNat = sc ∧ (s0.readReg64 .x1).toNat = req ∧
      sc < 48 ∧ req ≤ nominalSlotCap sc ∧ inflight + allocSlotDepthBound sc ≤ 6 ∧ totalLiveCount st ≤ peakCount⌝ ∗
    stackFrame s0 ((allocSlotDepthBound sc + 1) * 96 + 224) ∗ MallocngRoTablesA (rawAllocatorAddrs rawMpl) ∗
    MallocngCoreStInflightA inflight γ (rawAllocatorAddrs rawMpl) s0.brkStart s0.brk liveCost peakCost st ∗
    MallocngRuntime (rawAllocatorAddrs rawMpl) tp
  post := fun _ s0 sf => ⌜RawSlotRecursiveStable sc peakCount s0 sf⌝ ∗
    rawSlotRecursivePost sc req inflight γ tp s0.brkStart liveCost peakCost peakCount st s0 sf
  onOom := fun _ s0 sf => ⌜RawSlotRecursiveOom st s0 sf sc peakCount⌝

/-- Callable actual block26, proved by the completed depth induction. -/
theorem raw_slot_recursive_ok [RlpRawPlaced] (sc req inflight : Nat)
    (γ : GhostName) (tp : BitVec 64) (liveCost peakCost peakCount : Nat) (st : MallocngSt) :
    subroutine_ok (rawPC26.rebase rawPl26.base (fun _ => none)) rawPl26.base
      (alloyRlpTierCHeapMultiLib.withCodeLoaded rawMpl
        (rawSlotRecursiveSpec sc req inflight γ tp liveCost peakCost peakCount st)) := by
  apply subroutine_ok_of_sepWP_init
  intro _ R s0 hpc hrun hm hsp
  let Pre := stackFrame s0 ((allocSlotDepthBound sc + 1) * 96 + 224) ∗
    MallocngRoTablesA (rawAllocatorAddrs rawMpl) ∗
    MallocngCoreStInflightA inflight γ (rawAllocatorAddrs rawMpl) s0.brkStart s0.brk liveCost peakCost st ∗
    MallocngRuntime (rawAllocatorAddrs rawMpl) tp
  let H := s0.tpidrEl0 = tp ∧ (s0.readReg32 .x0).toNat = sc ∧ (s0.readReg64 .x1).toNat = req ∧
    sc < 48 ∧ req ≤ nominalSlotCap sc ∧ inflight + allocSlotDepthBound sc ≤ 6 ∧ totalLiveCount st ≤ peakCount
  change s0.mem ⊨ ((⌜H⌝ ∗ Pre) ∗ ⌜alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl s0.mem⌝) ∗ R at hm
  have he : ((⌜H⌝ ∗ Pre) ∗ ⌜alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl s0.mem⌝) ∗ R =
      ⌜H⌝ ∗ ⌜alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl s0.mem⌝ ∗ (Pre ∗ R) := by ac_rfl
  rw [he, satisfies_pure_sepConj, satisfies_pure_sepConj] at hm
  obtain ⟨⟨htp, hw0, hx1, hsc, hReq, hi, hc⟩, hcl, hm⟩ := hm
  refine ⟨Pre, hm, SepWP.mono (raw_slot_recursive_return sc req inflight hsc hReq hi
    γ tp liveCost peakCost peakCount st hc s0 hpc hrun hsp htp hw0 hx1 hcl) ?_⟩
  intro sf Q _ _ ⟨hp, hQ⟩
  refine ⟨?_, hp.1, hp.2.1⟩
  intro hmem
  exact Satisfies.mono (sepConj_mono_left (Entails.trans hQ (Entails.pure_right hp (Entails.refl _)))) hmem

/-- Use the real block26 in an actual hook-free standard-SVC caller. -/
theorem raw_slot_recursive_cross [RlpRawPlaced] (sc req inflight : Nat)
    (γ : GhostName) (tp : BitVec 64) (liveCost peakCost peakCount : Nat) (st : MallocngSt)
    (P : Program) (hno : ∀ pc, P.externAt? pc = none) (hsvc : P.svc = Syscall.standard) :
    subroutine_ok P rawPl26.base (alloyRlpTierCHeapMultiLib.withCodeLoaded rawMpl
      (rawSlotRecursiveSpec sc req inflight γ tp liveCost peakCost peakCount st)) :=
  MultiPlacedLib.subroutine_ok_of_block (by decide : 26 < alloyRlpTierCHeapMultiLib.blocks.length)
    (raw_slot_recursive_ok sc req inflight γ tp liveCost peakCost peakCount st) hno hsvc

/-- Actual recursive allocation call with full resources and terminal
history, without any allocator or recursive-callee premise. -/
theorem raw_slot_recursive_call [RlpRawPlaced] (sc req inflight : Nat)
    (γ : GhostName) (tp : BitVec 64) (liveCost peakCost peakCount : Nat) (st : MallocngSt)
    (hsc : sc < 48) (hReq : req ≤ nominalSlotCap sc) (hi : inflight + allocSlotDepthBound sc ≤ 6)
    (hc : totalLiveCount st ≤ peakCount)
    (P : Program) (hno : ∀ pc, P.externAt? pc = none) (hsvc : P.svc = Syscall.standard)
    (s0 : State) (hpc : s0.pc = rawPl26.base) (hrun : s0.status = .Running) (hsp : s0.spAligned = true)
    (htp : s0.tpidrEl0 = tp) (hw0 : (s0.readReg32 .x0).toNat = sc) (hx1 : (s0.readReg64 .x1).toNat = req)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl s0.mem) :
    SepWP P (s0.readReg64 .lr) s0
      (stackFrame s0 ((allocSlotDepthBound sc + 1) * 96 + 224) ∗ MallocngRoTablesA (rawAllocatorAddrs rawMpl) ∗
        MallocngCoreStInflightA inflight γ (rawAllocatorAddrs rawMpl) s0.brkStart s0.brk liveCost peakCost st ∗
        MallocngRuntime (rawAllocatorAddrs rawMpl) tp)
      (sepPostState (RawSlotRecursiveStable sc peakCount s0)
        (rawSlotRecursivePost sc req inflight γ tp s0.brkStart liveCost peakCost peakCount st s0))
      (fun sf => ⌜RawSlotRecursiveOom st s0 sf sc peakCount⌝) := by
  have hcall := raw_slot_recursive_cross sc req inflight γ tp liveCost peakCost peakCount st P hno hsvc
  refine SepWP.call_subroutine_frame hcall (x := ()) (F := emp) hpc hrun hsp rfl ?_ ?_ ?_ ?_ ?_
  · intro R hm
    simpa [MultiPlacedLib.withCodeLoaded, rawSlotRecursiveSpec, htp, hw0, hx1, hsc, hReq, hi, hc, hcl,
      sepConj_assoc] using hm
  · intro R sf hs hm
    simp [MultiPlacedLib.withCodeLoaded, rawSlotRecursiveSpec] at hm
  · intro R code sf hs hm
    simp [MultiPlacedLib.withCodeLoaded, rawSlotRecursiveSpec] at hm
  · intro sf hpcf hrunf _ _
    simp only [MultiPlacedLib.withCodeLoaded, rawSlotRecursiveSpec, sepConj_emp]
    apply SepWP.pure_elim; intro hp
    apply SepWP.done hpcf hrunf
    exact ⟨hp, Entails.refl _⟩
  · intro R sf hs hm
    simpa [MultiPlacedLib.withCodeLoaded, rawSlotRecursiveSpec] using hm

end CaseStudies.AlloyRlp.Proofs.Raw
