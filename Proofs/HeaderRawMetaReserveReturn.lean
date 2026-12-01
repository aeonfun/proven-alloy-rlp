module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawMetaReserveAllocateSaved
public import CaseStudies.AlloyRlp.Proofs.HeaderRawMetaAvailableReturn

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs
open VerifiedLibraries.Mallocng.Proofs.AllocMetaFullH

set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Exact returned reservation, including the guard, unactivated tail,
page padding, saved caller registers and transferable mapping ownership. -/
def rawMetaReserveReturnStorage [RlpRawPlaced]
    (entry : State) (sp : BitVec 64) (ctx mb pages shift tp secret head tail : BitVec 64)
    (errnoVal : BitVec 32) (len : Nat) : SepProp :=
  let ap := mb + 4096#64
  ⌜mb ≠ 0#64 ∧ 4096 ∣ mb.toNat ∧ mb.toNat + len ≤ 2^48⌝ ∗
  memRegion (sp - 64#64) 64 ∗ ((tp - 0xa4#64) ↦₃₂ errnoVal) ∗
    ((rawMpl.ρ "__libc" + 48#64) ↦₆₄ 4096#64) ∗
    (mb ↦ₙ List.replicate 4096 0#8) ∗
    ((mb + 8192#64) ↦ₙ List.replicate (len - 8192) 0#8) ∗ memMapped mb len ∗
    ((ctx + 48#64) ↦₆₄ (shift + 1#64)) ∗
    (ctx ↦₆₄ secret) ∗ ((ctx + 40#64) ↦₆₄ (pages - 1#64 - 1#64)) ∗
    ((ctx + 56#64) ↦₆₄ (if tail = 0#64 then ap else head)) ∗
    ((ctx + 64#64) ↦₆₄ ap) ∗ ((ctx + 72#64) ↦₆₄ (ap + 4096#64)) ∗
    (ap ↦₆₄ secret) ∗ ((ap + 8#64) ↦₆₄ 0#64) ∗ ((ap + 16#64) ↦₃₂ 101#32) ∗
    (if tail = 0#64 then emp else (tail + 8#64) ↦₆₄ ap) ∗
    rawMetaSavedRegs sp entry ∗ ((ctx + 24#64) ↦₆₄ (ap + 64#64)) ∗
    ((ctx + 32#64) ↦₆₄ 100#64) ∗ ((ap + 24#64) ↦₆₄ 0#64) ∗
    ((ap + 32#64) ↦₆₄ 0#64) ∗ ((ap + 20#64) ↦₃₂ 0#32) ∗
    ((ap + 40#64) ↦ₛ List.replicate 4056 0#8)

/-- The real reserve request, mmap/SVC, owned-page activation, commit and
first-slot allocation compose through RET. High-register preservation is
derived over each actual block, and original-memory RW growth is empty. -/
theorem raw_meta_reserve_return [RlpRawPlaced] (entry s0 : State)
    (ctx shift priorArea tp secret head tail priorNext priorAvail : BitVec 64)
    (errnoVal : BitVec 32) (len : Nat)
    (hge : 8192 ≤ len) (hmax : len ≤ 2^63 - 2) (hdiv : 4096 ∣ len)
    (hlen : (4096#64 * (2#64 <<< (shift.toNat % 64))).toNat = len)
    (hpc : s0.pc = rawPl25.base + 332#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (htp : s0.tpidrEl0 = tp)
    (hctx : s0.readReg64 .x23 = ctx) (hpage : s0.readReg64 .x24 = 4096#64)
    (htwo : s0.readReg64 .x22 = 2#64)
    (hctx20 : s0.readReg64 .x20 + lo12Of (rawPl25.ρ "__malloc_context") = ctx)
    (hcs : Cs25Preserved entry s0)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl s0.mem) :
    let pages := 2#64 <<< (shift.toNat % 64)
    SepWP (rawPC25.rebase rawPl25.base (fun _ => none)) (entry.readReg64 .lr) s0
      ((((ctx + 48#64) ↦₆₄ shift) ∗
        (((ctx + 40#64) ↦₆₄ 0#64) ∗ ((ctx + 72#64) ↦₆₄ priorArea) ∗
          stackFrame s0 64 ∗ ((tp - 0xa4#64) ↦₃₂ errnoVal) ∗
          ((rawMpl.ρ "__libc" + 48#64) ↦₆₄ 4096#64))) ∗
        ((ctx ↦₆₄ secret) ∗ ((ctx + 56#64) ↦₆₄ head) ∗ ((ctx + 64#64) ↦₆₄ tail) ∗
          (if tail = 0#64 then emp else (tail + 8#64) ↦₆₄ priorNext) ∗
          rawMetaSavedRegs s0.sp entry ∗ ((ctx + 24#64) ↦₆₄ priorAvail) ∗
          ((ctx + 32#64) ↦₆₄ 0#64)))
      (fun sf Q => ∃ mb : BitVec 64, sf.readReg64 .x0 = mb + 4096#64 + 24#64 ∧
        sf.sp = s0.sp + 80#64 ∧ CalleeSavedPreserved entry sf ∧
        MallocngProcPreserved s0 sf ∧ sf.brk = s0.brk ∧
        physPlusRw s0 ≤ physPlusRw sf ∧ HeapRwUpgrade s0.mem sf.mem [] ∧
        alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl sf.mem ∧
        s0.mem.canMap mb len = true ∧
        (∀ a, (sf.mem.perm a).mapped = true → (s0.mem.perm a).mapped = true ∨
          InRegion mb len a) ∧
        (Q ⊢ rawMetaReserveReturnStorage entry s0.sp ctx mb pages shift tp secret head tail
          errnoVal len))
      (fun sf => ⌜physPlusRw sf = physPlusRw s0 ∧ HeapRwUpgrade s0.mem sf.mem [] ∧
        (sf.physMemAvail < 4096 ∨ ¬ MallocngHasGap sf.mem len) ∧ sf.physMemAvail = s0.physMemAvail⌝) := by
  dsimp only
  have hcall := raw_meta_reserve_allocate_saved s0 ctx shift 0#64 priorArea tp errnoVal len
    hge hmax hdiv hlen hpc hrun hsp htp hctx hpage htwo hcl
  refine heapVecU8_seq_frame hcall ?_
  intro sm Q hpcm hrunm
  rintro ⟨mb, hspm, hbrk, hproc, hx20, hap, _, hpot, hup, hclM, hcsM, hbounds, hfresh, hnew, hQ⟩
  apply SepWP.weaken_pre (sepConj_mono_left hQ)
  unfold rawMetaReserveStorage
  rw [raw_meta_zero_page]
  have hspA : sm.spAligned = true := by simpa only [State.spAligned, hspm] using hsp
  have hctxM : sm.readReg64 .x20 + lo12Of (rawPl25.ρ "__malloc_context") = ctx := by
    rw [hx20]; exact hctx20
  have hret := raw_meta_commit_return entry sm ctx (mb + 4096#64) secret
    ((2#64 <<< (shift.toNat % 64)) - 1#64) head tail (mb + 4096#64) priorNext priorAvail 0#64
    hpcm hrunm hspA hctxM hap (raw_meta_cs25_trans hcs hcsM) hclM
  refine SepWP.weaken_pre ?_ (heapVecU8_seq_frame (SepWP.mono hret (fun _ _ _ _ hp => hp))
    (F := stackFrame s0 64 ∗ ((tp - 0xa4#64) ↦₃₂ errnoVal) ∗
      ((rawMpl.ρ "__libc" + 48#64) ↦₆₄ 4096#64) ∗
      (mb ↦ₙ List.replicate 4096 0#8) ∗
      ((mb + 8192#64) ↦ₙ List.replicate (len - 8192) 0#8) ∗ memMapped mb len ∗
      ((ctx + 48#64) ↦₆₄ (shift + 1#64)) ∗
      ((mb + 4096#64 + 20#64) ↦₃₂ 0#32) ∗
      ((mb + 4096#64 + 40#64) ↦ₛ List.replicate 4056 0#8)) ?_)
  · simp only [hspm]; sep_entail
  · intro sf T hpcf hrunf
      ⟨⟨hx0F, hspF, hcsF, hprocF, hbrkF, hpermF, _, hpotF, _, hclF⟩, hT⟩
    have hproc0 : MallocngProcPreserved s0 sf := by
      rcases hproc with ⟨hf, ht, hp, hb, ho, hs, ha⟩
      simpa only [MallocngProcPreserved, hf, ht, hp, hb, ho, hs, ha] using hprocF
    apply SepWP.done hpcf hrunf
    refine ⟨mb, hx0F, hspF.trans (congrArg (· + 80#64) hspm), hcsF, hproc0,
      hbrkF.trans hbrk, by rwa [hpotF],
      by simpa only [HeapRwUpgrade, hpermF] using hup, hclF, hfresh, ?_, ?_⟩
    · simpa only [hpermF] using hnew
    · apply Entails.trans (sepConj_mono_left hT)
      unfold rawMetaReserveReturnStorage
      apply Entails.pure_right hbounds
      simp only [hspm]
      sep_entail

end CaseStudies.AlloyRlp.Proofs.Raw
