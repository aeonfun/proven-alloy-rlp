module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawGuardReturn
public import CaseStudies.AlloyRlp.Proofs.HeaderRawBrkFallbackReturn

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs
open VerifiedLibraries.Mallocng.Proofs.AllocMetaFullH

set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Actual initial brk rejection and full mmap fallback through RET. -/
theorem raw_meta_brk_initial_rejected_return [RlpRawPlaced] (entry s0 : State)
    (ctx shift priorBrk priorArea tp secret head tail priorNext priorAvail : BitVec 64)
    (errnoVal : BitVec 32) (len : Nat)
    (hge : 8192 ≤ len) (hmax : len ≤ 2^63 - 2) (hdiv : 4096 ∣ len)
    (hlen : (4096#64 * (2#64 <<< (shift.toNat % 64))).toNat = len)
    (hpc : s0.pc = rawPl25.base + 468#64) (hrun : s0.status = .Running)
    (hreject : s0.readReg64 .x22 ≠ s0.readReg64 .x0)
    (hsp : s0.spAligned = true) (htp : s0.tpidrEl0 = tp)
    (hpage : s0.readReg64 .x24 = 4096#64)
    (hctx20 : s0.readReg64 .x20 + lo12Of (rawPl25.ρ "__malloc_context") = ctx)
    (hcs : Cs25Preserved entry s0)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl s0.mem) :
    let pages := 2#64 <<< (shift.toNat % 64)
    SepWP (rawPC25.rebase rawPl25.base (fun _ => none)) (entry.readReg64 .lr) s0
      ((((ctx + 40#64) ↦₆₄ 0#64) ∗ ((ctx + 920#64) ↦₆₄ priorBrk)) ∗
        ((((ctx + 48#64) ↦₆₄ shift) ∗
          (((ctx + 72#64) ↦₆₄ priorArea) ∗
            stackFrame s0 64 ∗ ((tp - 0xa4#64) ↦₃₂ errnoVal) ∗
            ((rawMpl.ρ "__libc" + 48#64) ↦₆₄ 4096#64))) ∗
          ((ctx ↦₆₄ secret) ∗ ((ctx + 56#64) ↦₆₄ head) ∗ ((ctx + 64#64) ↦₆₄ tail) ∗
            (if tail = 0#64 then emp else (tail + 8#64) ↦₆₄ priorNext) ∗
            rawMetaSavedRegs s0.sp entry ∗ ((ctx + 24#64) ↦₆₄ priorAvail) ∗
            ((ctx + 32#64) ↦₆₄ 0#64))))
      (fun sf Q => ∃ mb : BitVec 64, sf.readReg64 .x0 = mb + 4096#64 + 24#64 ∧
        sf.sp = s0.sp + 80#64 ∧ CalleeSavedPreserved entry sf ∧
        MallocngProcPreserved s0 sf ∧ sf.brk = s0.brk ∧
        physPlusRw s0 ≤ physPlusRw sf ∧ HeapRwUpgrade s0.mem sf.mem [] ∧
        alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl sf.mem ∧
        (∀ a, (sf.mem.perm a).mapped = true → (s0.mem.perm a).mapped = true ∨
          InRegion mb len a) ∧
        (Q ⊢ rawMetaReserveReturnStorage entry s0.sp ctx mb pages shift tp secret head tail
          errnoVal len ∗ ((ctx + 920#64) ↦₆₄ (-1#64))))
      (fun sf => ⌜physPlusRw sf = physPlusRw s0 ∧ HeapRwUpgrade s0.mem sf.mem [] ∧
        (sf.physMemAvail < 4096 ∨ ¬ MallocngHasGap sf.mem len) ∧ sf.physMemAvail = s0.physMemAvail⌝) := by
  dsimp only
  have hreq := raw_meta_brk_initial_rejected_saved s0 hpc hrun hreject
  rw [← emp_sepConj (((((ctx + 40#64) ↦₆₄ 0#64) ∗ ((ctx + 920#64) ↦₆₄ priorBrk)) ∗
        ((((ctx + 48#64) ↦₆₄ shift) ∗
          (((ctx + 72#64) ↦₆₄ priorArea) ∗
            stackFrame s0 64 ∗ ((tp - 0xa4#64) ↦₃₂ errnoVal) ∗
            ((rawMpl.ρ "__libc" + 48#64) ↦₆₄ 4096#64))) ∗
          ((ctx ↦₆₄ secret) ∗ ((ctx + 56#64) ↦₆₄ head) ∗ ((ctx + 64#64) ↦₆₄ tail) ∗
            (if tail = 0#64 then emp else (tail + 8#64) ↦₆₄ priorNext) ∗
            rawMetaSavedRegs s0.sp entry ∗ ((ctx + 24#64) ↦₆₄ priorAvail) ∗
            ((ctx + 32#64) ↦₆₄ 0#64)))))]
  refine heapVecU8_seq_frame (SepWP.mono hreq (fun _ _ _ _ hp => hp)) ?_
  intro sm Q hpcm hrunm ⟨⟨hspm, hmem, hbrk, hphys, hregs, hproc, hcsM⟩, hQ⟩
  apply SepWP.weaken_pre (sepConj_mono_left hQ)
  rw [emp_sepConj]
  have hspA : sm.spAligned = true := by simpa only [State.spAligned, hspm] using hsp
  have htpM : sm.tpidrEl0 = tp := hproc.2.2.1.trans htp
  have hclM : alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl sm.mem := by rwa [hmem]
  have hctxM : sm.readReg64 .x20 + lo12Of (rawPl25.ρ "__malloc_context") = ctx := by
    rw [hregs .x20]; exact hctx20
  have hpot : physPlusRw sm = physPlusRw s0 := by simp only [physPlusRw, hmem, hphys]
  have hprocEq (sf : State) : MallocngProcPreserved sm sf = MallocngProcPreserved s0 sf := by
    rcases hproc with ⟨hf, ht, hp, hb, ho, hs, ha⟩
    simp only [MallocngProcPreserved, hf, ht, hp, hb, ho, hs, ha]
  have hcall := raw_meta_fallback_return entry sm ctx shift priorBrk priorArea tp secret head tail
    priorNext priorAvail errnoVal len hge hmax hdiv hlen hpcm hrunm hspA htpM
    ((hregs .x24).trans hpage) hctxM (raw_meta_cs25_trans hcs hcsM) hclM
  simp only [stackFrame, hspm, hbrk, hmem, hprocEq, hpot, hphys] at hcall ⊢
  refine SepWP.mono hcall ?_
  rintro sf Q _ _ ⟨mb, hx0F, hspF, hcsF, hprocF, hbrkF, hpotF, hupF, hclF, _, hnew, hQ⟩
  exact ⟨mb, hx0F, hspF, hcsF, hprocF, hbrkF, hpotF, hupF, hclF, hnew, hQ⟩

/-- Actual initial brk acceptance, guard decommit and full metadata return. -/
theorem raw_meta_brk_initial_accepted_return [RlpRawPlaced] (entry s0 : State)
    (ctx addr newBrk priorArea tp secret head tail priorNext priorAvail : BitVec 64)
    (errnoVal : BitVec 32)
    (hmin : 65536 ≤ addr.toNat) (ha : 4096 ∣ addr.toNat)
    (hfit : addr.toNat + 4096 ≤ 2^48)
    (hpc : s0.pc = rawPl25.base + 468#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (htp : s0.tpidrEl0 = tp)
    (hctx : s0.readReg64 .x1 = ctx)
    (hctx20 : s0.readReg64 .x20 + lo12Of (rawPl25.ρ "__malloc_context") = ctx)
    (hpage : s0.readReg64 .x24 = 4096#64) (hnew : s0.readReg64 .x22 = newBrk)
    (hresult : s0.readReg64 .x0 = newBrk)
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
  have hreq := raw_meta_brk_initial_accepted_saved s0 hpc hrun (hnew.trans hresult.symm)
  rw [← emp_sepConj (((((ctx + 920#64) ↦₆₄ addr) ∗ stackFrame s0 64 ∗
        ((tp - 0xa4#64) ↦₃₂ errnoVal) ∗ (addr ↦ₛ List.replicate 4096 0#8) ∗
        memMapped addr 4096) ∗
        (((ctx + 40#64) ↦₆₄ 0#64) ∗ (ctx ↦₆₄ secret) ∗
          ((ctx + 56#64) ↦₆₄ head) ∗ ((ctx + 64#64) ↦₆₄ tail) ∗
          ((ctx + 72#64) ↦₆₄ priorArea) ∗ ((newBrk - 4096#64) ↦ₛ List.replicate 4096 0#8) ∗
          (if tail = 0#64 then emp else (tail + 8#64) ↦₆₄ priorNext) ∗
          rawMetaSavedRegs s0.sp entry ∗ ((ctx + 24#64) ↦₆₄ priorAvail) ∗
          ((ctx + 32#64) ↦₆₄ 0#64))))]
  refine heapVecU8_seq_frame (SepWP.mono hreq (fun _ _ _ _ hp => hp)) ?_
  intro sm Q hpcm hrunm ⟨⟨hspm, hmem, hbrk, hphys, hregs, hproc, hcsM⟩, hQ⟩
  apply SepWP.weaken_pre (sepConj_mono_left hQ)
  rw [emp_sepConj]
  have hspA : sm.spAligned = true := by simpa only [State.spAligned, hspm] using hsp
  have htpM : sm.tpidrEl0 = tp := hproc.2.2.1.trans htp
  have hclM : alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl sm.mem := by rwa [hmem]
  have hctxM : sm.readReg64 .x20 + lo12Of (rawPl25.ρ "__malloc_context") = ctx := by
    rw [hregs .x20]; exact hctx20
  have hpot : physPlusRw sm = physPlusRw s0 := by simp only [physPlusRw, hmem, hphys]
  have hprocEq (sf : State) : MallocngProcPreserved sm sf = MallocngProcPreserved s0 sf := by
    rcases hproc with ⟨hf, ht, hp, hb, ho, hs, ha⟩
    simp only [MallocngProcPreserved, hf, ht, hp, hb, ho, hs, ha]
  have hcall := raw_meta_guard_return entry sm ctx addr newBrk priorArea tp secret head tail
    priorNext priorAvail errnoVal hmin ha hfit hpcm hrunm hspA htpM
    ((hregs .x1).trans hctx) hctxM ((hregs .x24).trans hpage) ((hregs .x22).trans hnew)
    (raw_meta_cs25_trans hcs hcsM) hclM
  simpa only [stackFrame, hspm, hbrk, hmem, hphys, hprocEq, hpot, hphys] using hcall

end CaseStudies.AlloyRlp.Proofs.Raw
