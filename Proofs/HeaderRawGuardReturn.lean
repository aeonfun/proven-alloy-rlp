module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawBrkStoreReturn

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs
open VerifiedLibraries.Mallocng.Proofs.AllocMetaFullH

set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Real initial guard decommit, common context stores, page commit,
first-slot allocation and RET. The exact guard mapping and physical credit
are preserved; no old mapped byte gains RW permission. -/
theorem raw_meta_guard_return [RlpRawPlaced] (entry s0 : State)
    (ctx addr newBrk priorArea tp secret head tail priorNext priorAvail : BitVec 64)
    (errnoVal : BitVec 32)
    (hmin : 65536 ≤ addr.toNat) (ha : 4096 ∣ addr.toNat)
    (hfit : addr.toNat + 4096 ≤ 2^48)
    (hpc : s0.pc = rawPl25.base + 476#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (htp : s0.tpidrEl0 = tp)
    (hctx : s0.readReg64 .x1 = ctx)
    (hctx20 : s0.readReg64 .x20 + lo12Of (rawPl25.ρ "__malloc_context") = ctx)
    (hpage : s0.readReg64 .x24 = 4096#64) (hnew : s0.readReg64 .x22 = newBrk)
    (hcs : Cs25Preserved entry s0)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl s0.mem) :
    let ap := newBrk - 4096#64
    SepWP (rawPC25.rebase rawPl25.base (fun _ => none)) (entry.readReg64 .lr) s0
      ((((ctx + 920#64) ↦₆₄ addr) ∗ stackFrame s0 64 ∗
        ((tp - 0xa4#64) ↦₃₂ errnoVal) ∗ (addr ↦ₛ List.replicate 4096 0#8) ∗
        memMapped addr 4096) ∗
        (((ctx + 40#64) ↦₆₄ 0#64) ∗ (ctx ↦₆₄ secret) ∗
          ((ctx + 56#64) ↦₆₄ head) ∗ ((ctx + 64#64) ↦₆₄ tail) ∗
          ((ctx + 72#64) ↦₆₄ priorArea) ∗ (ap ↦ₛ List.replicate 4096 0#8) ∗
          (if tail = 0#64 then emp else (tail + 8#64) ↦₆₄ priorNext) ∗
          rawMetaSavedRegs s0.sp entry ∗ ((ctx + 24#64) ↦₆₄ priorAvail) ∗
          ((ctx + 32#64) ↦₆₄ 0#64)))
      (sepPost (fun sf => sf.readReg64 .x0 = ap + 24#64 ∧ sf.sp = s0.sp + 80#64 ∧
        CalleeSavedPreserved entry sf ∧ MallocngProcPreserved s0 sf ∧ sf.brk = s0.brk ∧
        sf.physMemAvail = s0.physMemAvail + 4096 ∧ physPlusRw sf = physPlusRw s0 ∧
        HeapRwUpgrade s0.mem sf.mem [] ∧
        alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl sf.mem ∧
        MallocngMappedDelta 0 0 s0.mem sf.mem)
        (rawMetaBrkReturnStorage entry s0.sp ctx ap newBrk secret head tail ∗
          stackFrame s0 64 ∗ ((tp - 0xa4#64) ↦₃₂ errnoVal) ∗
          (addr ↦ₙ List.replicate 4096 0#8) ∗ memMapped addr 4096)) := by
  dsimp only
  have hcall := raw_meta_guard_decommit_saved s0 ctx addr newBrk tp errnoVal
    (List.replicate 4096 0#8) (by simp) hmin ha hfit hpc hrun hsp htp hctx hpage hnew hcl
  refine SepWP.bind_sepPost hcall (Entails.refl _) ?_
  intro sm hpcm hrunm ⟨hx20, hap, hx22, hx24, hspm, hbrk, hphys, hpot, hproc,
    hclM, hsubset, hcsM, hdelta⟩
  have hctxM : sm.readReg64 .x20 + lo12Of (rawPl25.ρ "__malloc_context") = ctx := by
    rw [hx20]; exact hctx20
  have hspA : sm.spAligned = true := by simpa only [State.spAligned, hspm] using hsp
  have hret := raw_meta_brk_store_return entry sm ctx (newBrk - 4096#64) newBrk addr priorArea
    secret head tail priorNext priorAvail hpcm hrunm hspA hctxM hx24 hx22 hap
    (raw_meta_cs25_trans hcs hcsM) hclM
  refine SepWP.done_sepPost hret
    (F := stackFrame s0 64 ∗ ((tp - 0xa4#64) ↦₃₂ errnoVal) ∗
      (addr ↦ₙ List.replicate 4096 0#8) ∗ memMapped addr 4096)
    (by rw [hspm]; sep_entail) ?_ (by rw [hspm]; exact Entails.refl _)
  intro sf _ _ ⟨hx0F, hspF, hcsF, hprocF, hbrkF, hpermF, hphysF, hpotF, _, hclF⟩
  have hproc0 : MallocngProcPreserved s0 sf := by
    rcases hproc with ⟨hf, ht, hp, hb, ho, hs, ha⟩
    simpa only [MallocngProcPreserved, hf, ht, hp, hb, ho, hs, ha] using hprocF
  exact ⟨hx0F, hspF.trans (congrArg (· + 80#64) hspm), hcsF, hproc0,
    hbrkF.trans hbrk, hphysF.trans hphys, hpotF.trans hpot,
    raw_rw_upgrade_of_subset s0.mem sf.mem [] (fun a hr => hsubset a (by rwa [← hpermF])), hclF,
    by simpa using MallocngMappedDelta.trans hdelta (mappedDelta_of_perm_eq hpermF)⟩

end CaseStudies.AlloyRlp.Proofs.Raw
