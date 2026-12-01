module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawMetaFinish

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Complete real common metadata continuation: link the activated page,
initialize its secret/count header, reserve its first slot, update the bump
cursor and execute the saved-register epilogue/RET. Arbitrary caller-owned
page suffixes and unrelated context cells remain in the separating frame. -/
theorem raw_meta_commit_return [RlpRawPlaced] (entry s0 : State)
    (ctx ap secret count head tail priorArea priorNext priorAvail priorCount : BitVec 64)
    (hpc : s0.pc = rawPl25.base + 672#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hctx : s0.readReg64 .x20 + lo12Of (rawPl25.ρ "__malloc_context") = ctx)
    (hap : s0.readReg64 .x21 = ap)
    (hcs : s0.readReg64 .x25 = entry.readReg64 .x25 ∧
      s0.readReg64 .x26 = entry.readReg64 .x26 ∧
      s0.readReg64 .x27 = entry.readReg64 .x27 ∧
      s0.readReg64 .x28 = entry.readReg64 .x28 ∧
      calleeSavedVRegs s0 = calleeSavedVRegs entry)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl s0.mem) :
    SepWP (rawPC25.rebase rawPl25.base (fun _ => none)) (entry.readReg64 .lr) s0
      (((ctx ↦₆₄ secret) ∗ ((ctx + 40#64) ↦₆₄ count) ∗
        ((ctx + 56#64) ↦₆₄ head) ∗ ((ctx + 64#64) ↦₆₄ tail) ∗
        ((ctx + 72#64) ↦₆₄ priorArea) ∗ (ap ↦₆₄ 0#64) ∗
        ((ap + 8#64) ↦₆₄ 0#64) ∗ ((ap + 16#64) ↦₃₂ 0#32) ∗
        (if tail = 0#64 then emp else (tail + 8#64) ↦₆₄ priorNext)) ∗
        (rawMetaSavedRegs s0.sp entry ∗ ((ctx + 24#64) ↦₆₄ priorAvail) ∗
          ((ctx + 32#64) ↦₆₄ priorCount) ∗ ((ap + 24#64) ↦₆₄ 0#64) ∗
          ((ap + 32#64) ↦₆₄ 0#64)))
      (sepPost (fun sf => sf.readReg64 .x0 = ap + 24#64 ∧ sf.sp = s0.sp + 80#64 ∧
        CalleeSavedPreserved entry sf ∧ MallocngProcPreserved s0 sf ∧
        sf.brk = s0.brk ∧ sf.mem.perm = s0.mem.perm ∧
        sf.physMemAvail = s0.physMemAvail ∧ physPlusRw sf = physPlusRw s0 ∧
        HeapRwUpgrade s0.mem sf.mem [] ∧
        alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl sf.mem)
        ((ctx ↦₆₄ secret) ∗ ((ctx + 40#64) ↦₆₄ (count - 1#64)) ∗
          ((ctx + 56#64) ↦₆₄ (if tail = 0#64 then ap else head)) ∗
          ((ctx + 64#64) ↦₆₄ ap) ∗ ((ctx + 72#64) ↦₆₄ (ap + 4096#64)) ∗
          (ap ↦₆₄ secret) ∗ ((ap + 8#64) ↦₆₄ 0#64) ∗
          ((ap + 16#64) ↦₃₂ 101#32) ∗
          (if tail = 0#64 then emp else (tail + 8#64) ↦₆₄ ap) ∗
          rawMetaSavedRegs s0.sp entry ∗ ((ctx + 24#64) ↦₆₄ (ap + 64#64)) ∗
          ((ctx + 32#64) ↦₆₄ 100#64) ∗ ((ap + 24#64) ↦₆₄ 0#64) ∗
          ((ap + 32#64) ↦₆₄ 0#64))) := by
  refine SepWP.bind_sepPost (raw_meta_commit s0 ctx ap secret count head tail priorArea
    priorNext hpc hrun hctx hap hcl)
    (F := rawMetaSavedRegs s0.sp entry ∗ ((ctx + 24#64) ↦₆₄ priorAvail) ∗
      ((ctx + 32#64) ↦₆₄ priorCount) ∗ ((ap + 24#64) ↦₆₄ 0#64) ∗
      ((ap + 32#64) ↦₆₄ 0#64)) (Entails.refl _) ?_
  intro sm hpcm hrunm
    ⟨hspM, hcsM, hprocM, hbrkM, hpermM, hphysM, hpotM, hupM, h0M, h1M, hclM⟩
  have hctxM : sm.readReg64 .x20 + lo12Of (rawPl25.ρ "__malloc_context") = ctx := by
    rw [hcsM.2.1]; exact hctx
  have hspAM : sm.spAligned = true := by simpa only [State.spAligned, hspM] using hsp
  have hcsHigh : sm.readReg64 .x25 = entry.readReg64 .x25 ∧
      sm.readReg64 .x26 = entry.readReg64 .x26 ∧
      sm.readReg64 .x27 = entry.readReg64 .x27 ∧
      sm.readReg64 .x28 = entry.readReg64 .x28 ∧
      calleeSavedVRegs sm = calleeSavedVRegs entry := by
    simp only [CalleeSavedPreserved] at hcsM
    rcases hcsM with ⟨_, _, _, _, _, _, h25, h26, h27, h28, _, hv⟩
    simpa only [h25, h26, h27, h28, hv] using hcs
  refine SepWP.done_sepPost
    (raw_meta_finish entry sm ctx ap priorAvail priorCount hpcm hrunm hspAM hctxM
      h1M h0M hcsHigh hclM)
    (F := (ctx ↦₆₄ secret) ∗ ((ctx + 40#64) ↦₆₄ (count - 1#64)) ∗
      ((ctx + 56#64) ↦₆₄ (if tail = 0#64 then ap else head)) ∗
      ((ctx + 72#64) ↦₆₄ (ap + 4096#64)) ∗ (ap ↦₆₄ secret) ∗
      ((ap + 8#64) ↦₆₄ 0#64) ∗ ((ap + 16#64) ↦₃₂ 101#32) ∗
      (if tail = 0#64 then emp else (tail + 8#64) ↦₆₄ ap))
    (by rw [hspM]; sep_entail) ?_ (by rw [hspM]; sep_entail)
  intro sf _ _ ⟨h0F, hspF, hcsF, hprocF, hbrkF, hpermF, hphysF, hpotF, hupF, hclF⟩
  refine ⟨h0F, hspF.trans (congrArg (· + 80#64) hspM), hcsF, ?_,
    hbrkF.trans hbrkM, hpermF.trans hpermM, hphysF.trans hphysM,
    hpotF.trans hpotM, ?_, hclF⟩
  · rcases hprocM with ⟨hf, ht, hp, hb, ho, hs, ha⟩
    simpa only [MallocngProcPreserved, hf, ht, hp, hb, ho, hs, ha] using hprocF
  · exact heapRwUpgrade_of_perm _ _ [] (fun a => congrFun (hpermF.trans hpermM) a)

end CaseStudies.AlloyRlp.Proofs.Raw
