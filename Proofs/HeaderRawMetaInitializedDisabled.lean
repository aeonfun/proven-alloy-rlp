module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawMetaDisabledReturn
public import CaseStudies.AlloyRlp.Proofs.HeaderRawMetaInitializedAvailable

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs
open VerifiedLibraries.Mallocng.Proofs.AllocMetaFullH

set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Complete initialized/disabled-brk metadata allocation from the actual
function entry through RET. The prologue supplies every dispatch register
and saved-caller fact. Numerical reservation bounds remain local obligations
and are derived from the inflight invariant by the state wrapper below. -/
theorem raw_meta_initialized_disabled [RlpRawPlaced] (s0 : State)
    (shift priorArea tp secret head tail priorNext priorAvail : BitVec 64)
    (errnoVal : BitVec 32) (len : Nat)
    (hge : 8192 ≤ len) (hmax : len ≤ 2^63 - 2) (hdiv : 4096 ∣ len)
    (hlen : (4096#64 * (2#64 <<< (shift.toNat % 64))).toNat = len)
    (hpc : s0.pc = rawPl25.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (htp : s0.tpidrEl0 = tp)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl s0.mem) :
    let ctx := rawPl25.ρ "__malloc_context"
    let pages := 2#64 <<< (shift.toNat % 64)
    SepWP (rawPC25.rebase rawPl25.base (fun _ => none)) (s0.readReg64 .lr) s0
      (((ctx + 8#64) ↦₃₂ 1#32) ∗ ((ctx + 16#64) ↦₆₄ 0#64) ∗
        ((ctx + 32#64) ↦₆₄ 0#64) ∗ ((ctx + 40#64) ↦₆₄ 0#64) ∗
        ((rawMpl.ρ "__libc" + 48#64) ↦₆₄ 4096#64) ∗ stackFrame s0 144 ∗
        ((ctx + 920#64) ↦₆₄ (-1#64)) ∗ ((ctx + 48#64) ↦₆₄ shift) ∗
        ((ctx + 72#64) ↦₆₄ priorArea) ∗ ((tp - 0xa4#64) ↦₃₂ errnoVal) ∗
        (ctx ↦₆₄ secret) ∗ ((ctx + 56#64) ↦₆₄ head) ∗ ((ctx + 64#64) ↦₆₄ tail) ∗
        (if tail = 0#64 then emp else (tail + 8#64) ↦₆₄ priorNext) ∗
        ((ctx + 24#64) ↦₆₄ priorAvail))
      (fun sf Q => ∃ mb : BitVec 64, sf.readReg64 .x0 = mb + 4096#64 + 24#64 ∧
        sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧
        MallocngProcPreserved s0 sf ∧ sf.brk = s0.brk ∧
        physPlusRw s0 ≤ physPlusRw sf ∧ HeapRwUpgrade s0.mem sf.mem [] ∧
        alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl sf.mem ∧
        s0.mem.canMap mb len = true ∧
        (∀ a, (sf.mem.perm a).mapped = true → (s0.mem.perm a).mapped = true ∨
          InRegion mb len a) ∧
        (Q ⊢ rawMetaReserveReturnStorage s0 (s0.sp - 80#64) ctx mb pages shift tp
          secret head tail errnoVal len ∗ ((ctx + 920#64) ↦₆₄ (-1#64)) ∗
          ((ctx + 8#64) ↦₃₂ 1#32) ∗ ((ctx + 16#64) ↦₆₄ 0#64) ∗
          memRegion (s0.sp - 16#64) 16))
      (fun sf => ⌜physPlusRw sf = physPlusRw s0 ∧ HeapRwUpgrade s0.mem sf.mem [] ∧
        (sf.physMemAvail < 4096 ∨ ¬ MallocngHasGap sf.mem len) ∧ sf.physMemAvail = s0.physMemAvail⌝) := by
  dsimp only
  have hslow := raw_meta_slow_entry s0 0#64 hpc hrun hsp hcl
  dsimp only at hslow
  simp only [raw_meta_libc_resolve] at hslow
  have hs : stackFrame s0 144 =
      memRegion (s0.sp - 144#64) 64 ∗ stackFrame s0 80 := by
    exact memRegion_split_sub s0.sp 144 64 80
  rw [hs]
  refine SepWP.bind_sepPost (SepWP.mono hslow (fun _ _ _ _ hp => hp))
    (F := ((rawPl25.ρ "__malloc_context" + 920#64) ↦₆₄ (-1#64)) ∗
      ((rawPl25.ρ "__malloc_context" + 48#64) ↦₆₄ shift) ∗
      ((rawPl25.ρ "__malloc_context" + 72#64) ↦₆₄ priorArea) ∗
      ((tp - 0xa4#64) ↦₃₂ errnoVal) ∗ (rawPl25.ρ "__malloc_context" ↦₆₄ secret) ∗
      ((rawPl25.ρ "__malloc_context" + 56#64) ↦₆₄ head) ∗
      ((rawPl25.ρ "__malloc_context" + 64#64) ↦₆₄ tail) ∗
      (if tail = 0#64 then emp else (tail + 8#64) ↦₆₄ priorNext) ∗
      ((rawPl25.ρ "__malloc_context" + 24#64) ↦₆₄ priorAvail) ∗
      memRegion (s0.sp - 144#64) 64)
    (by sep_entail) ?_
  intro sm hpcm hrunm ⟨hspm, hx1, hx2, hctx, hx24, hcs, hproc, hbrk, hperm,
    hphys, hpot, _, hclM⟩
  have hspA : sm.spAligned = true := by
    simpa only [State.spAligned, hspm] using spAligned_sub s0.sp 80#64 hsp
  have htpM : sm.tpidrEl0 = tp := hproc.2.2.1.trans htp
  have hcall := raw_meta_disabled_return s0 sm (rawPl25.ρ "__malloc_context") shift priorArea
    tp secret head tail priorNext priorAvail errnoVal len hge hmax hdiv hlen
    hpcm hrunm hspA htpM hx1 hx2 hx24 hctx hcs hclM
  have hcall' := SepWP.mono hcall (fun _ _ _ _ hp => hp)
    (oom' := fun sf => ⌜physPlusRw sf = physPlusRw s0 ∧ HeapRwUpgrade s0.mem sf.mem [] ∧
      (sf.physMemAvail < 4096 ∨ ¬ MallocngHasGap sf.mem len) ∧ sf.physMemAvail = s0.physMemAvail⌝) (by
        intro sf R _ hm
        rw [satisfies_pure_sepConj] at hm ⊢
        rcases hm with ⟨⟨hpotF, hup, hshort, hphysF⟩, hR⟩
        exact ⟨⟨hpotF.trans hpot, by simpa only [HeapRwUpgrade, hperm] using hup, hshort, hphysF.trans hphys⟩, hR⟩)
  have he : s0.sp - 80#64 - 64#64 = s0.sp - 144#64 := by bv_arith
  refine SepWP.weaken_pre ?_ (heapVecU8_seq_frame hcall'
    (F := ((rawPl25.ρ "__malloc_context" + 8#64) ↦₃₂ 1#32) ∗
      ((rawPl25.ρ "__malloc_context" + 16#64) ↦₆₄ 0#64) ∗
      memRegion (s0.sp - 16#64) 16) ?_)
  · simp only [stackFrame, hspm, he]; sep_entail
  · intro sf T hpcf hrunf
    rintro ⟨mb, hx0F, hspF, hcsF, hprocF, hbrkF, hpotF, hup, hclF, hfresh, hnew, hT⟩
    have hsp0 : sf.sp = s0.sp := by rw [hspF, hspm]; bv_arith
    have hproc0 : MallocngProcPreserved s0 sf := by
      rcases hproc with ⟨hf, ht, hp, hb, ho, hs, ha⟩
      simpa only [MallocngProcPreserved, hf, ht, hp, hb, ho, hs, ha] using hprocF
    apply SepWP.done hpcf hrunf
    refine ⟨mb, hx0F, hsp0, hcsF, hproc0, hbrkF.trans hbrk, by rwa [hpot] at hpotF,
      by simpa only [HeapRwUpgrade, hperm] using hup, hclF,
      by rwa [Memory.canMap_congr hperm] at hfresh, by simpa only [hperm] using hnew, ?_⟩
    simpa only [hspm, sepConj_assoc] using sepConj_mono_left hT

/-- The complete disabled-brk path with every reservation-size obligation
derived from the current inflight allocator invariant. -/
theorem raw_meta_initialized_disabled_state [RlpRawPlaced] (s0 : State)
    (priorArea tp secret head tail priorNext priorAvail : BitVec 64)
    (errnoVal : BitVec 32)
    {inflight : Nat} {base brkStart brk : BitVec 64}
    {liveCost peakCost peakCount : Nat} {st : MallocngSt}
    (hwf : MallocngWFInflight inflight base brkStart brk liveCost peakCost st)
    (hinflight : inflight ≤ 7) (hfree : st.freeMetas = [])
    (hbump : st.bumpMetas = []) (havail : st.availMetaPages = [])
    (hcount : totalLiveCount st ≤ peakCount)
    (hpc : s0.pc = rawPl25.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (htp : s0.tpidrEl0 = tp)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl s0.mem) :
    let shift := st.ctx.metaAllocShift
    let len := 4096 * 2 ^ (shift.toNat + 1)
    let ctx := rawPl25.ρ "__malloc_context"
    let pages := 2#64 <<< (shift.toNat % 64)
    SepWP (rawPC25.rebase rawPl25.base (fun _ => none)) (s0.readReg64 .lr) s0
      (((ctx + 8#64) ↦₃₂ 1#32) ∗ ((ctx + 16#64) ↦₆₄ 0#64) ∗
        ((ctx + 32#64) ↦₆₄ 0#64) ∗ ((ctx + 40#64) ↦₆₄ 0#64) ∗
        ((rawMpl.ρ "__libc" + 48#64) ↦₆₄ 4096#64) ∗ stackFrame s0 144 ∗
        ((ctx + 920#64) ↦₆₄ (-1#64)) ∗ ((ctx + 48#64) ↦₆₄ shift) ∗
        ((ctx + 72#64) ↦₆₄ priorArea) ∗ ((tp - 0xa4#64) ↦₃₂ errnoVal) ∗
        (ctx ↦₆₄ secret) ∗ ((ctx + 56#64) ↦₆₄ head) ∗ ((ctx + 64#64) ↦₆₄ tail) ∗
        (if tail = 0#64 then emp else (tail + 8#64) ↦₆₄ priorNext) ∗
        ((ctx + 24#64) ↦₆₄ priorAvail))
      (fun sf Q => ∃ mb : BitVec 64, sf.readReg64 .x0 = mb + 4096#64 + 24#64 ∧
        sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧
        MallocngProcPreserved s0 sf ∧ sf.brk = s0.brk ∧
        physPlusRw s0 ≤ physPlusRw sf ∧ HeapRwUpgrade s0.mem sf.mem [] ∧
        alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl sf.mem ∧
        s0.mem.canMap mb len = true ∧
        (∀ a, (sf.mem.perm a).mapped = true → (s0.mem.perm a).mapped = true ∨
          InRegion mb len a) ∧
        (Q ⊢ rawMetaReserveReturnStorage s0 (s0.sp - 80#64) ctx mb pages shift tp
          secret head tail errnoVal len ∗ ((ctx + 920#64) ↦₆₄ (-1#64)) ∗
          ((ctx + 8#64) ↦₃₂ 1#32) ∗ ((ctx + 16#64) ↦₆₄ 0#64) ∗
          memRegion (s0.sp - 16#64) 16))
      (fun sf => ⌜physPlusRw sf = physPlusRw s0 ∧ HeapRwUpgrade s0.mem sf.mem [] ∧
        (sf.physMemAvail < 4096 ∨ ¬ MallocngHasGap sf.mem len) ∧ sf.physMemAvail = s0.physMemAvail⌝) := by
  obtain ⟨hlen, hge, hle, hdiv, _⟩ := raw_meta_reserve_envelope hwf
    hinflight hfree hbump havail hcount
  exact raw_meta_initialized_disabled s0 st.ctx.metaAllocShift priorArea tp secret head tail
    priorNext priorAvail errnoVal (4096 * 2 ^ (st.ctx.metaAllocShift.toNat + 1))
    hge (by omega) hdiv hlen hpc hrun hsp htp hcl

end CaseStudies.AlloyRlp.Proofs.Raw
