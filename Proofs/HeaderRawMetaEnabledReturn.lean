module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawBrkGrowReturn

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs
open VerifiedLibraries.Mallocng.Proofs.AllocMetaFullH

set_option maxHeartbeats 8000000
set_option Elab.async false

/-- The actual enabled-brk dispatcher derives the one-page request and
composes every growth, fallback and terminal outcome through RET. -/
theorem raw_meta_enabled_return [RlpRawPlaced] (entry s0 : State)
    (ctx shift priorArea tp secret head tail priorNext priorAvail : BitVec 64)
    (errnoVal : BitVec 32) (len : Nat)
    (hge : 8192 ≤ len) (hmax : len ≤ 2^63 - 2) (hdiv : 4096 ∣ len)
    (hlen : (4096#64 * (2#64 <<< (shift.toNat % 64))).toNat = len)
    (hold : 4096 ∣ s0.brk.toNat) (hmin : s0.brkStart.toNat ≤ s0.brk.toNat)
    (hfit : s0.brk.toNat ≤ 2^48) (hnz : s0.brk ≠ 0#64) (henabled : s0.brk ≠ -1#64)
    (hpc : s0.pc = rawPl25.base + 260#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (htp : s0.tpidrEl0 = tp)
    (hx1 : s0.readReg64 .x1 = ctx) (hx2 : s0.readReg64 .x2 = 0#64)
    (hpage : s0.readReg64 .x24 = 4096#64)
    (hctx20 : s0.readReg64 .x20 + lo12Of (rawPl25.ρ "__malloc_context") = ctx)
    (hcs : Cs25Preserved entry s0)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl s0.mem) :
    SepWP (rawPC25.rebase rawPl25.base (fun _ => none)) (entry.readReg64 .lr) s0
      (((ctx + 920#64) ↦₆₄ s0.brk) ∗
        (((ctx + 40#64) ↦₆₄ 0#64) ∗ ((ctx + 48#64) ↦₆₄ shift) ∗
          ((ctx + 72#64) ↦₆₄ priorArea) ∗ stackFrame s0 64 ∗
          ((tp - 0xa4#64) ↦₃₂ errnoVal) ∗
          ((rawMpl.ρ "__libc" + 48#64) ↦₆₄ 4096#64) ∗
          (ctx ↦₆₄ secret) ∗ ((ctx + 56#64) ↦₆₄ head) ∗ ((ctx + 64#64) ↦₆₄ tail) ∗
          (if tail = 0#64 then emp else (tail + 8#64) ↦₆₄ priorNext) ∗
          rawMetaSavedRegs s0.sp entry ∗ ((ctx + 24#64) ↦₆₄ priorAvail) ∗
          ((ctx + 32#64) ↦₆₄ 0#64)))
      (sepPostState (fun sf => sf.sp = s0.sp + 80#64 ∧ CalleeSavedPreserved entry sf ∧
        MallocngProcPreserved s0 sf ∧ physPlusRw s0 ≤ physPlusRw sf ∧
        HeapRwUpgrade s0.mem sf.mem [] ∧
        alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl sf.mem)
        (fun sf => rawMetaGrowStorage entry s0.mem s0.sp ctx s0.brk shift tp secret head tail errnoVal len sf))
      (fun sf => ⌜physPlusRw sf = physPlusRw s0 ∧ HeapRwUpgrade s0.mem sf.mem [] ∧
        (sf.physMemAvail < 4096 ∨ ¬ MallocngHasGap sf.mem len) ∧ sf.physMemAvail = s0.physMemAvail⌝) := by
  have hreq := raw_meta_dispatch_brk s0 ctx s0.brk hnz henabled hpc hrun hx1 hx2 hpage
  refine heapVecU8_seq_frame (SepWP.mono hreq (fun _ _ _ _ hp => hp)) ?_
  intro sm Q hpcm hrunm ⟨⟨hst, hap, hnew⟩, hQ⟩
  rcases hst with ⟨hspm, hx20, hx24, hcsM, hproc, hbrk, hmem, hphys⟩
  apply SepWP.weaken_pre (sepConj_mono_left hQ)
  have hspA : sm.spAligned = true := by simpa only [State.spAligned, hspm] using hsp
  have htpM : sm.tpidrEl0 = tp := hproc.2.2.1.trans htp
  have hclM : alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl sm.mem := by rwa [hmem]
  have hctxM : sm.readReg64 .x20 + lo12Of (rawPl25.ρ "__malloc_context") = ctx := by
    rw [hx20]; exact hctx20
  have hpot : physPlusRw sm = physPlusRw s0 := by simp only [physPlusRw, hmem, hphys]
  have hprocEq (sf : State) : MallocngProcPreserved sm sf = MallocngProcPreserved s0 sf := by
    rcases hproc with ⟨hf, ht, hp, hb, ho, hs, ha⟩
    simp only [MallocngProcPreserved, hf, ht, hp, hb, ho, hs, ha]
  have hcall := raw_meta_brk_grow_return entry sm ctx shift priorArea tp secret head tail
    priorNext priorAvail errnoVal len hge hmax hdiv hlen (by rwa [hbrk])
    (by rw [hproc.2.2.2.1, hbrk]; exact hmin) (by rwa [hbrk]) hpcm hrunm hspA htpM
    hctxM (hx24.trans hpage) (by rwa [hbrk]) (by rwa [hbrk])
    (raw_meta_cs25_trans hcs hcsM) hclM
  have hcall' : SepWP (rawPC25.rebase rawPl25.base (fun _ => none)) (entry.readReg64 .lr) sm
      ((((ctx + 40#64) ↦₆₄ 0#64) ∗ ((ctx + 920#64) ↦₆₄ s0.brk)) ∗
        (((ctx + 48#64) ↦₆₄ shift) ∗ ((ctx + 72#64) ↦₆₄ priorArea) ∗
          stackFrame s0 64 ∗ ((tp - 0xa4#64) ↦₃₂ errnoVal) ∗
          ((rawMpl.ρ "__libc" + 48#64) ↦₆₄ 4096#64) ∗
          (ctx ↦₆₄ secret) ∗ ((ctx + 56#64) ↦₆₄ head) ∗ ((ctx + 64#64) ↦₆₄ tail) ∗
          (if tail = 0#64 then emp else (tail + 8#64) ↦₆₄ priorNext) ∗
          rawMetaSavedRegs s0.sp entry ∗ ((ctx + 24#64) ↦₆₄ priorAvail) ∗
          ((ctx + 32#64) ↦₆₄ 0#64)))
      (sepPostState (fun sf => sf.sp = s0.sp + 80#64 ∧ CalleeSavedPreserved entry sf ∧
        MallocngProcPreserved s0 sf ∧ physPlusRw s0 ≤ physPlusRw sf ∧
        HeapRwUpgrade s0.mem sf.mem [] ∧
        alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl sf.mem)
        (fun sf => rawMetaGrowStorage entry s0.mem s0.sp ctx s0.brk shift tp secret head tail errnoVal len sf))
      (fun sf => ⌜physPlusRw sf = physPlusRw s0 ∧ HeapRwUpgrade s0.mem sf.mem [] ∧
        (sf.physMemAvail < 4096 ∨ ¬ MallocngHasGap sf.mem len) ∧ sf.physMemAvail = s0.physMemAvail⌝) := by
    simpa only [stackFrame, hspm, hbrk, hmem, hprocEq, hpot, hphys] using hcall
  apply SepWP.weaken_pre (by sep_entail) hcall'

end CaseStudies.AlloyRlp.Proofs.Raw
