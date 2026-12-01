module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawMetaReserveReturn
public import CaseStudies.AlloyRlp.Proofs.HeaderRawBrkSaved

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs
open VerifiedLibraries.Mallocng.Proofs.AllocMetaFullH

set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Brk-collision fallback through the complete actual reservation path and
RET. All reservation arguments and high-register facts come from execution. -/
theorem raw_meta_fallback_return [RlpRawPlaced] (entry s0 : State)
    (ctx shift priorBrk priorArea tp secret head tail priorNext priorAvail : BitVec 64)
    (errnoVal : BitVec 32) (len : Nat)
    (hge : 8192 ≤ len) (hmax : len ≤ 2^63 - 2) (hdiv : 4096 ∣ len)
    (hlen : (4096#64 * (2#64 <<< (shift.toNat % 64))).toNat = len)
    (hpc : s0.pc = rawPl25.base + 304#64) (hrun : s0.status = .Running)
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
        s0.mem.canMap mb len = true ∧
        (∀ a, (sf.mem.perm a).mapped = true → (s0.mem.perm a).mapped = true ∨
          InRegion mb len a) ∧
        (Q ⊢ rawMetaReserveReturnStorage entry s0.sp ctx mb pages shift tp secret head tail
          errnoVal len ∗ ((ctx + 920#64) ↦₆₄ (-1#64))))
      (fun sf => ⌜physPlusRw sf = physPlusRw s0 ∧ HeapRwUpgrade s0.mem sf.mem [] ∧
        (sf.physMemAvail < 4096 ∨ ¬ MallocngHasGap sf.mem len) ∧ sf.physMemAvail = s0.physMemAvail⌝) := by
  dsimp only
  have hreq := raw_meta_brk_fallback_empty_saved s0 ctx priorBrk hpc hrun hctx20 hcl
  refine heapVecU8_seq_frame (SepWP.mono hreq (fun _ _ _ _ hp => hp)) ?_
  intro sm Q hpcm hrunm
    ⟨⟨hx20, hctxM, htwo, hx24, hspm, hbrk, hperm, hphys, hpot, hproc, hclM, hcsM⟩, hQ⟩
  apply SepWP.weaken_pre (sepConj_mono_left hQ)
  have hspA : sm.spAligned = true := by simpa only [State.spAligned, hspm] using hsp
  have htpM : sm.tpidrEl0 = tp := hproc.2.2.1.trans htp
  have hctx20M : sm.readReg64 .x20 + lo12Of (rawPl25.ρ "__malloc_context") = ctx := by
    rw [hx20]; exact hctx20
  have hcall := raw_meta_reserve_return entry sm ctx shift priorArea tp secret head tail
    priorNext priorAvail errnoVal len hge hmax hdiv hlen hpcm hrunm hspA htpM hctxM
    (hx24.trans hpage) htwo hctx20M (raw_meta_cs25_trans hcs hcsM) hclM
  have hcall' := SepWP.mono hcall (fun _ _ _ _ hp => hp)
    (oom' := fun sf => ⌜physPlusRw sf = physPlusRw s0 ∧ HeapRwUpgrade s0.mem sf.mem [] ∧
      (sf.physMemAvail < 4096 ∨ ¬ MallocngHasGap sf.mem len) ∧ sf.physMemAvail = s0.physMemAvail⌝) (by
        intro sf R _ hm
        rw [satisfies_pure_sepConj] at hm ⊢
        rcases hm with ⟨⟨hpotF, hup, hshort, hphysF⟩, hR⟩
        exact ⟨⟨hpotF.trans hpot, by simpa only [HeapRwUpgrade, hperm] using hup, hshort, hphysF.trans hphys⟩, hR⟩)
  simp only [stackFrame, hspm] at hcall' ⊢
  refine SepWP.weaken_pre ?_ (heapVecU8_seq_frame hcall'
    (F := ((ctx + 920#64) ↦₆₄ (-1#64))) ?_)
  · sep_entail
  · intro sf T hpcf hrunf
    rintro ⟨mb, hx0F, hspF, hcsF, hprocF, hbrkF, hpotF, hup, hclF, hfresh, hnew, hT⟩
    have hproc0 : MallocngProcPreserved s0 sf := by
      rcases hproc with ⟨hf, ht, hp, hb, ho, hs, ha⟩
      simpa only [MallocngProcPreserved, hf, ht, hp, hb, ho, hs, ha] using hprocF
    apply SepWP.done hpcf hrunf
    refine ⟨mb, hx0F, hspF, hcsF, hproc0,
      hbrkF.trans hbrk, by rwa [hpot] at hpotF,
      by simpa only [HeapRwUpgrade, hperm] using hup, hclF,
      by rwa [Memory.canMap_congr hperm] at hfresh, by simpa only [hperm] using hnew, ?_⟩
    simpa only [hspm] using sepConj_mono_left hT

/-- Actual ordinary brk collision, fallback reservation and metadata return. -/
theorem raw_meta_brk_grow_rejected_return [RlpRawPlaced] (entry s0 : State)
    (ctx shift priorBrk priorArea tp secret head tail priorNext priorAvail : BitVec 64)
    (errnoVal : BitVec 32) (len : Nat)
    (hge : 8192 ≤ len) (hmax : len ≤ 2^63 - 2) (hdiv : 4096 ∣ len)
    (hlen : (4096#64 * (2#64 <<< (shift.toNat % 64))).toNat = len)
    (hpc : s0.pc = rawPl25.base + 296#64) (hrun : s0.status = .Running)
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
        s0.mem.canMap mb len = true ∧
        (∀ a, (sf.mem.perm a).mapped = true → (s0.mem.perm a).mapped = true ∨
          InRegion mb len a) ∧
        (Q ⊢ rawMetaReserveReturnStorage entry s0.sp ctx mb pages shift tp secret head tail
          errnoVal len ∗ ((ctx + 920#64) ↦₆₄ (-1#64))))
      (fun sf => ⌜physPlusRw sf = physPlusRw s0 ∧ HeapRwUpgrade s0.mem sf.mem [] ∧
        (sf.physMemAvail < 4096 ∨ ¬ MallocngHasGap sf.mem len) ∧ sf.physMemAvail = s0.physMemAvail⌝) := by
  dsimp only
  have hreq := raw_meta_brk_grow_rejected_saved s0 hpc hrun hreject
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
  simpa only [stackFrame, hspm, hbrk, hmem, hprocEq, hpot, hphys] using hcall

end CaseStudies.AlloyRlp.Proofs.Raw
