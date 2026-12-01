module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawMetaAvailable

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs
open VerifiedLibraries.Mallocng.Proofs.AllocMetaFullH

set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Exact zero-page split at the header and first reserved metadata slot.
The alignment padding and untouched page suffix remain owned. -/
theorem raw_meta_zero_page (ap : BitVec 64) :
    (ap ↦ₛ List.replicate 4096 0#8) =
      ((ap ↦₆₄ 0#64) ∗ ((ap + 8#64) ↦₆₄ 0#64) ∗
        ((ap + 16#64) ↦₃₂ 0#32) ∗ ((ap + 20#64) ↦₃₂ 0#32) ∗
        ((ap + 24#64) ↦₆₄ 0#64) ∗ ((ap + 32#64) ↦₆₄ 0#64) ∗
        ((ap + 40#64) ↦ₛ List.replicate 4056 0#8)) := by
  rw [show (4096 : Nat) = 40 + 4056 by rfl, pointsToBytes_replicate_split]
  have hz : List.replicate 40 0#8 =
      unpack64 0#64 ++ unpack64 0#64 ++ unpack32 0#32 ++ unpack32 0#32 ++
        unpack64 0#64 ++ unpack64 0#64 := by decide
  rw [hz]
  simp only [pointsToBytes_append, List.length_append, unpack64_length, unpack32_length,
    Nat.reduceAdd, ← pointsTo64_eq_pointsToBytes, ← pointsTo32_eq_pointsToBytes]
  simp only [sepConj_assoc]

/-- Available metadata activation, real page commit, bump allocation and
RET compose with arbitrary caller-owned context/link storage. The only
possible original-memory RW promotion is the already-owned metadata page;
normal physical potential cannot decrease, and terminal OOM is exact. -/
theorem raw_meta_available_return [RlpRawPlaced] (entry s0 : State)
    (ctx pages ap secret head tail priorNext priorAvail priorCount : BitVec 64)
    (hnz : pages ≠ 0#64) (halign : 4096 ∣ ap.toNat) (hfit : ap.toNat + 4096 ≤ 2^48)
    (hpc : s0.pc = rawPl25.base + 260#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hx1 : s0.readReg64 .x1 = ctx) (hx2 : s0.readReg64 .x2 = pages)
    (hx24 : s0.readReg64 .x24 = 4096#64)
    (hctx : s0.readReg64 .x20 + lo12Of (rawPl25.ρ "__malloc_context") = ctx)
    (hcs : Cs25Preserved entry s0)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl s0.mem) :
    SepWP (rawPC25.rebase rawPl25.base (fun _ => none)) (entry.readReg64 .lr) s0
      ((((ctx + 72#64) ↦₆₄ ap) ∗ (stackFrame s0 48 ∗
          ((rawMpl.ρ "__libc" + 48#64) ↦₆₄ 4096#64) ∗ (ap ↦ₙ List.replicate 4096 0#8))) ∗
        ((ctx ↦₆₄ secret) ∗ ((ctx + 40#64) ↦₆₄ pages) ∗
          ((ctx + 56#64) ↦₆₄ head) ∗ ((ctx + 64#64) ↦₆₄ tail) ∗
          (if tail = 0#64 then emp else (tail + 8#64) ↦₆₄ priorNext) ∗
          rawMetaSavedRegs s0.sp entry ∗ ((ctx + 24#64) ↦₆₄ priorAvail) ∗
          ((ctx + 32#64) ↦₆₄ priorCount)))
      (sepPost (fun sf => sf.readReg64 .x0 = ap + 24#64 ∧ sf.sp = s0.sp + 80#64 ∧
        CalleeSavedPreserved entry sf ∧ MallocngProcPreserved s0 sf ∧ sf.brk = s0.brk ∧
        physPlusRw s0 ≤ physPlusRw sf ∧ HeapRwUpgrade s0.mem sf.mem [(ap, 4096)] ∧
        alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl sf.mem ∧
        MallocngMappedDelta 0 0 s0.mem sf.mem)
        ((ctx ↦₆₄ secret) ∗ ((ctx + 40#64) ↦₆₄ (pages - 1#64)) ∗
          ((ctx + 56#64) ↦₆₄ (if tail = 0#64 then ap else head)) ∗
          ((ctx + 64#64) ↦₆₄ ap) ∗ ((ctx + 72#64) ↦₆₄ (ap + 4096#64)) ∗
          (ap ↦₆₄ secret) ∗ ((ap + 8#64) ↦₆₄ 0#64) ∗ ((ap + 16#64) ↦₃₂ 101#32) ∗
          (if tail = 0#64 then emp else (tail + 8#64) ↦₆₄ ap) ∗
          rawMetaSavedRegs s0.sp entry ∗ ((ctx + 24#64) ↦₆₄ (ap + 64#64)) ∗
          ((ctx + 32#64) ↦₆₄ 100#64) ∗ ((ap + 24#64) ↦₆₄ 0#64) ∗
          ((ap + 32#64) ↦₆₄ 0#64) ∗ ((ap + 20#64) ↦₃₂ 0#32) ∗
          ((ap + 40#64) ↦ₛ List.replicate 4056 0#8) ∗ stackFrame s0 48 ∗
          ((rawMpl.ρ "__libc" + 48#64) ↦₆₄ 4096#64)))
      (fun sf => ⌜physPlusRw sf = physPlusRw s0 ∧ sf.mem.perm = s0.mem.perm ∧
        sf.physMemAvail = s0.physMemAvail ∧ sf.physMemAvail < 4096 ∧
        HeapRwUpgrade s0.mem sf.mem []⌝) := by
  have hcall := raw_meta_available_activate s0 ctx pages ap (List.replicate 4096 0#8)
    hnz (by simp) halign hfit hpc hrun hsp hx1 hx2 hx24 hcl
  refine SepWP.bind_sepPost hcall (Entails.refl _) ?_
  intro sm hpcm hrunm
    ⟨hspm, hx20, hap, _, hcsM, hproc, hbrk, hpot, hup, hclM, hdelta⟩
  have hspA : sm.spAligned = true := by simpa only [State.spAligned, hspm] using hsp
  have hctxM : sm.readReg64 .x20 + lo12Of (rawPl25.ρ "__malloc_context") = ctx := by
    rw [hx20]; exact hctx
  have hcs0 : Cs25Preserved entry sm := by
    rcases hcs with ⟨h25, h26, h27, h28, hv⟩
    rcases hcsM with ⟨h25M, h26M, h27M, h28M, hvM⟩
    exact ⟨h25M.trans h25, h26M.trans h26, h27M.trans h27, h28M.trans h28, hvM.trans hv⟩
  rw [raw_meta_zero_page]
  refine SepWP.done_sepPost
    (SepWP.mono (raw_meta_commit_return entry sm ctx ap secret pages head tail ap priorNext priorAvail
      priorCount hpcm hrunm hspA hctxM hap hcs0 hclM) (fun _ _ _ _ hp => hp))
    (F := ((ap + 20#64) ↦₃₂ 0#32) ∗ ((ap + 40#64) ↦ₛ List.replicate 4056 0#8) ∗
      stackFrame s0 48 ∗ ((rawMpl.ρ "__libc" + 48#64) ↦₆₄ 4096#64))
    (by rw [hspm]; sep_entail) ?_ (by rw [hspm]; sep_entail)
  intro sf _ _ ⟨hx0F, hspF, hcsF, hprocF, hbrkF, hpermF, _, hpotF, _, hclF⟩
  have hproc0 : MallocngProcPreserved s0 sf := by
    rcases hproc with ⟨hf, ht, hp, hb, ho, hs, ha⟩
    simpa only [MallocngProcPreserved, hf, ht, hp, hb, ho, hs, ha] using hprocF
  exact ⟨hx0F, hspF.trans (congrArg (· + 80#64) hspm), hcsF, hproc0,
    hbrkF.trans hbrk, by rwa [hpotF],
    by simpa only [HeapRwUpgrade, hpermF] using hup, hclF, by
      simpa only [MallocngMappedDelta, hpermF] using hdelta⟩

end CaseStudies.AlloyRlp.Proofs.Raw
