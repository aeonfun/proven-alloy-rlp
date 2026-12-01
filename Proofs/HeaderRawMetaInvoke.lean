module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawMetaAccounting

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

/-- Invoke the completely proved metadata function from any hook-free
caller with the actual supervisor-call handler. Loading comes from the real
Tier C image, without a synthetic whole-stock placement. -/
theorem raw_meta_core_cross [RlpRawPlaced] (st : MallocngSt)
    (inflight liveCost peakCost peakCount : Nat) (γ : GhostName) (tp : BitVec 64)
    (hInflight : inflight ≤ 7) (hCount : totalLiveCount st ≤ peakCount)
    (P : Program) (hno : ∀ pc, P.externAt? pc = none) (hsvc : P.svc = Syscall.standard) :
    subroutine_ok P rawPl25.base
      (alloyRlpTierCHeapMultiLib.withCodeLoaded rawMpl
        (rawMetaCoreSpec st inflight liveCost peakCost peakCount γ tp)) :=
  MultiPlacedLib.subroutine_ok_of_block (by decide : 25 < alloyRlpTierCHeapMultiLib.blocks.length)
    (raw_meta_core_ok st inflight liveCost peakCost peakCount γ tp hInflight hCount) hno hsvc

/-- Actual cross-program metadata call, retaining the whole updated core,
caller frame, physical charge/RW-growth bounds and terminal shortage. This
uses the proved machine function, with no allocator-contract premise. -/
theorem raw_meta_core_call [RlpRawPlaced] (st : MallocngSt)
    (inflight liveCost peakCost peakCount : Nat) (γ : GhostName) (tp : BitVec 64)
    (hInflight : inflight ≤ 7) (hCount : totalLiveCount st ≤ peakCount)
    (P : Program) (hno : ∀ pc, P.externAt? pc = none) (hsvc : P.svc = Syscall.standard)
    (s0 : State) (hpc : s0.pc = rawPl25.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (htp : s0.tpidrEl0 = tp)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl s0.mem) :
    SepWP P (s0.readReg64 .lr) s0
      (MallocngCoreStInflightA inflight γ (rawAllocatorAddrs rawMpl)
        s0.brkStart s0.brk liveCost peakCost st ∗
        MallocngRuntime (rawAllocatorAddrs rawMpl) tp ∗ stackFrame s0 224)
      (sepPostState (fun sf => rawMetaReturnStable s0 sf ∧
        rwBytes sf.mem ≤ rwBytes s0.mem + 4096 + allocMetaPlacedByteBound peakCount ∧
        s0.physMemAvail ≤ sf.physMemAvail + 4096 + allocMetaPlacedByteBound peakCount)
        (fun sf => rawMetaCoreStorage s0 sf st inflight liveCost peakCost peakCount γ tp))
      (fun sf => ⌜RawMetaOom s0 sf peakCount⌝) := by
  have hcall := raw_meta_core_cross st inflight liveCost peakCost peakCount γ tp
    hInflight hCount P hno hsvc
  refine SepWP.call_subroutine_frame hcall (x := ()) (F := emp)
    hpc hrun hsp rfl ?_ ?_ ?_ ?_ ?_
  · intro R hm
    simpa [MultiPlacedLib.withCodeLoaded, rawMetaCoreSpec, htp, hcl,
      sepConj_assoc] using hm
  · intro R sf hs hm
    simp [MultiPlacedLib.withCodeLoaded, rawMetaCoreSpec] at hm
  · intro R code sf hs hm
    simp [MultiPlacedLib.withCodeLoaded, rawMetaCoreSpec] at hm
  · intro sf hpcf hrunf _ _
    simp only [MultiPlacedLib.withCodeLoaded, rawMetaCoreSpec, sepConj_emp]
    apply SepWP.pure_elim
    intro hp
    apply SepWP.weaken_pre (raw_meta_storage_accounting s0 sf st inflight liveCost peakCost
      peakCount γ tp hp.2.2.2.1)
    apply SepWP.pure_elim
    rintro ⟨hrw, hphys⟩
    apply SepWP.done hpcf hrunf
    exact ⟨⟨hp, hrw, hphys⟩, Entails.refl _⟩
  · intro R sf hs hm
    simpa [MultiPlacedLib.withCodeLoaded, rawMetaCoreSpec] using hm

end CaseStudies.AlloyRlp.Proofs.Raw
