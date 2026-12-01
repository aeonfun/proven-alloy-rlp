module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawMallocUnlockCore
public import CaseStudies.AlloyRlp.Proofs.HeaderRawMallocLargeAccounting

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Original large malloc entry through the real unlock return at+420.
The next core and complete anchored history/frame survive; all mapping and
physical-accounting results remain available for the enframe/RET suffix. -/
theorem raw_malloc_large_to_unlocked [RlpRawPlaced] (s0 : State) (st : MallocngSt)
    (liveCost peakCost peakCount : Nat) (γ : GhostName) (tp req : BitVec 64)
    (hCount : totalLiveCount st ≤ peakCount)
    (hlarge : 131051 < req.toNat) (hmax : req.toNat ≤ MallocngMaxAllocSize)
    (hx0 : s0.readReg64 .x0 = req)
    (hpc : s0.pc = rawPl27.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (htp : s0.tpidrEl0 = tp)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl s0.mem) :
    SepWP (rawPC27.rebase rawPl27.base (fun _ => none)) (rawPl27.base + 420#64) s0
      (MallocngCoreStInflightA 0 γ (rawAllocatorAddrs rawMpl)
        s0.brkStart s0.brk liveCost peakCost st ∗
        MallocngRuntime (rawAllocatorAddrs rawMpl) tp ∗ stackFrame s0 704)
      (sepPostState (fun sf => sf.sp = s0.sp - 80#64 ∧
        sf.readReg64 .fp = s0.sp - 80#64 ∧ sf.readReg64 .x20 = req ∧
        sf.readReg64 .x21 = 0#64 ∧ sf.readReg64 .x23 = 0#64 ∧
        MallocImplUntouchedCS s0 sf ∧ MallocngProcPreserved s0 sf ∧
        physPlusRw s0 ≤ physPlusRw sf ∧
        alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl sf.mem)
        (fun sf => rawMallocLargeGroupStorage s0 sf st liveCost peakCost peakCount γ tp req))
      (fun sf => ⌜RawMallocLargeOom s0 sf req peakCount⌝) := by
  refine SepWP.seq (raw_malloc_large_to_group s0 st liveCost peakCost peakCount γ tp req
    hCount hlarge hmax hx0 hpc hrun hsp htp hcl) ?_
  intro sq Q hpcq hrunq ⟨hpq, hQ⟩
  rcases hpq with ⟨hspq, hfpq, h20q, h0q, h21q, h23q, hcsq, hprocq, hpotq, hclq⟩
  apply SepWP.weaken_pre hQ
  unfold rawMallocLargeGroupStorage
  apply SepWP.exists_elim; intro sm
  apply SepWP.exists_elim; intro sc
  apply SepWP.exists_elim; intro sa
  apply SepWP.exists_elim; intro st'
  apply SepWP.exists_elim; intro m
  apply SepWP.exists_elim; intro mb
  apply SepWP.pure_elim; intro hh
  have hspA : sq.spAligned = true := by
    simpa only [State.spAligned, hspq] using spAligned_sub s0.sp 80#64 hsp
  have hcall := raw_malloc_unlock_core sq
    (mkLargeGroupSt st' m mb (pageAlignUp (req.toNat + 20))) 1 liveCost peakCost γ
    hpcq hrunq hspA h0q hclq
  have hcall' := SepWP.mono hcall (fun _ _ _ _ h => h)
    (oom' := fun sf => ⌜RawMallocLargeOom s0 sf req peakCount⌝)
  refine SepWP.weaken_pre ?_ (heapVecU8_seq_frame hcall'
    (F := MallocngRuntime (rawAllocatorAddrs rawMpl) tp ∗
      memRegion (s0.sp - 704#64) 624 ∗ rawMallocSavedRegs (s0.sp - 80#64) s0 ∗
      memRegion (s0.sp - 8#64) 8 ∗
      (if sq.brk = sc.brk then emp else
        memMapped sc.brk (if (updateSeqSt st).ctx.initDone = 0#32 then 8192 else 4096))) ?_)
  · rw [hprocq.2.2.2.1]
    sep_entail
  intro sf Qf hpcf hrunf ⟨⟨hspF, hcsF, hprocF, hbrkF, hmemF, hphysF, hpotF, hclF⟩, hQf⟩
  apply SepWP.weaken_pre (sepConj_mono_left hQf)
  apply SepWP.done hpcf hrunf
  refine ⟨⟨hspF.trans hspq, hcsF.2.2.2.2.2.2.2.2.2.2.1.trans hfpq,
    hcsF.2.1.trans h20q, hcsF.2.2.1.trans h21q, hcsF.2.2.2.2.1.trans h23q,
    ⟨hcsF.2.2.2.2.2.2.2.1.trans hcsq.1, hcsF.2.2.2.2.2.2.2.2.1.trans hcsq.2.1,
      hcsF.2.2.2.2.2.2.2.2.2.1.trans hcsq.2.2.1, hcsF.2.2.2.2.2.2.2.2.2.2.2.trans hcsq.2.2.2⟩,
    procPres_trans hprocq hprocF, by rwa [hpotF], hclF⟩, ?_⟩
  apply Entails.sepExists_right sm
  apply Entails.sepExists_right sc
  apply Entails.sepExists_right sa
  apply Entails.sepExists_right st'
  apply Entails.sepExists_right m
  apply Entails.sepExists_right mb
  apply Entails.pure_right (raw_malloc_large_history_after_unlock hh hcsF hmemF hphysF hbrkF)
  rw [hprocq.2.2.2.1, hbrkF]
  sep_entail

end CaseStudies.AlloyRlp.Proofs.Raw
