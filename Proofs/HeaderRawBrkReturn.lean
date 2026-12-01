module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawBrkSaved
public import CaseStudies.AlloyRlp.Proofs.HeaderRawMetaAvailableReturn

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs
open VerifiedLibraries.Mallocng.Proofs.AllocMetaFullH

set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Exact successful brk-page metadata storage after the real return. -/
def rawMetaBrkReturnStorage (entry : State) (sp ctx ap newBrk secret head tail : BitVec 64) : SepProp :=
  (ctx ↦₆₄ secret) ∗ ((ctx + 40#64) ↦₆₄ 0#64) ∗
    ((ctx + 920#64) ↦₆₄ newBrk) ∗
    ((ctx + 56#64) ↦₆₄ (if tail = 0#64 then ap else head)) ∗
    ((ctx + 64#64) ↦₆₄ ap) ∗ ((ctx + 72#64) ↦₆₄ (ap + 4096#64)) ∗
    (ap ↦₆₄ secret) ∗ ((ap + 8#64) ↦₆₄ 0#64) ∗ ((ap + 16#64) ↦₃₂ 101#32) ∗
    (if tail = 0#64 then emp else (tail + 8#64) ↦₆₄ ap) ∗
    rawMetaSavedRegs sp entry ∗ ((ctx + 24#64) ↦₆₄ (ap + 64#64)) ∗
    ((ctx + 32#64) ↦₆₄ 100#64) ∗ ((ap + 24#64) ↦₆₄ 0#64) ∗
    ((ap + 32#64) ↦₆₄ 0#64) ∗ ((ap + 20#64) ↦₃₂ 0#32) ∗
    ((ap + 40#64) ↦ₛ List.replicate 4056 0#8)

/-- The accepted ordinary brk result executes its real compare, branch,
context stores, page commit, first-slot allocation and RET. No argument
or high-register fact is assumed about the callee's normal return. -/
theorem raw_meta_brk_grow_accepted_return [RlpRawPlaced] (entry s0 : State)
    (ctx ap newBrk priorBrk priorArea secret head tail priorNext priorAvail : BitVec 64)
    (hpc : s0.pc = rawPl25.base + 296#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hresult : s0.readReg64 .x22 = s0.readReg64 .x0)
    (hctx : s0.readReg64 .x20 + lo12Of (rawPl25.ρ "__malloc_context") = ctx)
    (hpage : s0.readReg64 .x24 = 4096#64) (hnew : s0.readReg64 .x22 = newBrk)
    (hap : s0.readReg64 .x21 = ap) (hcs : Cs25Preserved entry s0)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl s0.mem) :
    SepWP (rawPC25.rebase rawPl25.base (fun _ => none)) (entry.readReg64 .lr) s0
      ((((ctx + 40#64) ↦₆₄ 0#64) ∗ ((ctx + 920#64) ↦₆₄ priorBrk)) ∗
        ((ctx ↦₆₄ secret) ∗ ((ctx + 56#64) ↦₆₄ head) ∗ ((ctx + 64#64) ↦₆₄ tail) ∗
          ((ctx + 72#64) ↦₆₄ priorArea) ∗ (ap ↦ₛ List.replicate 4096 0#8) ∗
          (if tail = 0#64 then emp else (tail + 8#64) ↦₆₄ priorNext) ∗
          rawMetaSavedRegs s0.sp entry ∗ ((ctx + 24#64) ↦₆₄ priorAvail) ∗
          ((ctx + 32#64) ↦₆₄ 0#64)))
      (sepPost (fun sf => sf.readReg64 .x0 = ap + 24#64 ∧ sf.sp = s0.sp + 80#64 ∧
        CalleeSavedPreserved entry sf ∧ MallocngProcPreserved s0 sf ∧ sf.brk = s0.brk ∧
        sf.mem.perm = s0.mem.perm ∧ sf.physMemAvail = s0.physMemAvail ∧
        physPlusRw sf = physPlusRw s0 ∧ HeapRwUpgrade s0.mem sf.mem [] ∧
        alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl sf.mem)
        (rawMetaBrkReturnStorage entry s0.sp ctx ap newBrk secret head tail)) := by
  have hcall := raw_meta_brk_grow_accepted_store_saved s0 ctx 0#64 priorBrk newBrk
    hpc hrun hresult hctx hpage hnew hcl
  refine SepWP.bind_sepPost hcall (Entails.refl _) ?_
  intro sm hpcm hrunm
    ⟨_, _, hx20, hx21, _, _, hspm, hbrk, hperm, hphys, hpot, hproc, hclM, hcsM⟩
  have hspA : sm.spAligned = true := by simpa only [State.spAligned, hspm] using hsp
  have hctxM : sm.readReg64 .x20 + lo12Of (rawPl25.ρ "__malloc_context") = ctx := by
    rw [hx20]; exact hctx
  rw [raw_meta_zero_page]
  refine SepWP.done_sepPost
    (raw_meta_commit_return entry sm ctx ap secret 1#64 head tail priorArea priorNext priorAvail
      0#64 hpcm hrunm hspA hctxM (hx21.trans hap) (raw_meta_cs25_trans hcs hcsM) hclM)
    (F := ((ctx + 920#64) ↦₆₄ newBrk) ∗ ((ap + 20#64) ↦₃₂ 0#32) ∗
      ((ap + 40#64) ↦ₛ List.replicate 4056 0#8))
    (by rw [hspm]; sep_entail) ?_
    (by unfold rawMetaBrkReturnStorage; rw [hspm]; sep_entail)
  intro sf _ _ ⟨hx0F, hspF, hcsF, hprocF, hbrkF, hpermF, hphysF, hpotF, _, hclF⟩
  have hproc0 : MallocngProcPreserved s0 sf := by
    rcases hproc with ⟨hf, ht, hp, hb, ho, hs, ha⟩
    simpa only [MallocngProcPreserved, hf, ht, hp, hb, ho, hs, ha] using hprocF
  exact ⟨hx0F, hspF.trans (congrArg (· + 80#64) hspm), hcsF, hproc0,
    hbrkF.trans hbrk, hpermF.trans hperm, hphysF.trans hphys, hpotF.trans hpot,
    heapRwUpgrade_of_perm _ _ [] (fun a => congrFun (hpermF.trans hperm) a), hclF⟩

end CaseStudies.AlloyRlp.Proofs.Raw
