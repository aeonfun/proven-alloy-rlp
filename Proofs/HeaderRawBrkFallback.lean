module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawBrkDispatch
public import VerifiedLibraries.Mallocng.Proofs.PlacedFetchBase

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs
open ProofLib.ProgramReflection ProofLib.GenPlacedFetches

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

@[simp, arm64_norm] theorem raw_meta_add_304_fetch [RlpRawPlaced]
    (b : BitVec 64) (X : String → Option (State → State)) :
    (rawPC25.rebase b X).fetch (b + 304#64) =
      some (.addSubImm .W64 .ADD (.gpr 0#5) (.gpr 20#5)
        ((lo12Of (rawPl25.ρ "__malloc_context")).truncate 12) false) := by
  exact fetch_rebase_addLo12_of_placeable
    (r := {off := 304, kind := .addLo12, sym := "__malloc_context"})
    (w := 0x91000280#32) rawPlaceable25 (by rfl_kernel) rfl
    (Or.inr (blk_relaxableAt_false_first_none (by rfl_kernel)))
    (hookAtOff?_rebase_of_placeable (b := b) (X := X)
      raw25_code_eq raw25_tree_size rawPlaceable25 (by decide))
    (by rfl_kernel) rfl
    (blk_target_ext_zero (lib := rawLib25) (pl := rawPl25)
      (sym := "__malloc_context") rfl (by rfl_kernel) rfl) rfl rfl

@[simp, arm64_norm] theorem raw_meta_add_324_fetch [RlpRawPlaced]
    (b : BitVec 64) (X : String → Option (State → State)) :
    (rawPC25.rebase b X).fetch (b + 324#64) =
      some (.addSubImm .W64 .ADD (.gpr 23#5) (.gpr 20#5)
        ((lo12Of (rawPl25.ρ "__malloc_context")).truncate 12) false) := by
  exact fetch_rebase_addLo12_of_placeable
    (r := {off := 324, kind := .addLo12, sym := "__malloc_context"})
    (w := 0x91000297#32) rawPlaceable25 (by rfl_kernel) rfl
    (Or.inr (blk_relaxableAt_false_first_none (by rfl_kernel)))
    (hookAtOff?_rebase_of_placeable (b := b) (X := X)
      raw25_code_eq raw25_tree_size rawPlaceable25 (by decide))
    (by rfl_kernel) rfl
    (blk_target_ext_zero (lib := rawLib25) (pl := rawPl25)
      (sym := "__malloc_context") rfl (by rfl_kernel) rfl) rfl rfl

/-- The actual brk-rejection fallback marks brk unavailable and, when the
owned availability counter is zero, reaches the real mmap request setup.
Incoming argument registers are unrestricted. -/
theorem raw_meta_brk_fallback_empty [RlpRawPlaced] (s0 : State)
    (ctx prior : BitVec 64)
    (hpc : s0.pc = rawPl25.base + 304#64) (hrun : s0.status = .Running)
    (hctx : s0.readReg64 .x20 + lo12Of (rawPl25.ρ "__malloc_context") = ctx)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl s0.mem) :
    SepWP (rawPC25.rebase rawPl25.base (fun _ => none)) (rawPl25.base + 332#64) s0
      (((ctx + 40#64) ↦₆₄ 0#64) ∗ ((ctx + 920#64) ↦₆₄ prior))
      (sepPost (fun sf => sf.readReg64 .x20 = s0.readReg64 .x20 ∧ sf.readReg64 .x23 = ctx ∧
        sf.readReg64 .x22 = 2#64 ∧ sf.readReg64 .x24 = s0.readReg64 .x24 ∧
        sf.sp = s0.sp ∧ sf.brk = s0.brk ∧ sf.mem.perm = s0.mem.perm ∧
        sf.physMemAvail = s0.physMemAvail ∧ physPlusRw sf = physPlusRw s0 ∧
        MallocngProcPreserved s0 sf ∧
        alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl sf.mem)
        (((ctx + 40#64) ↦₆₄ 0#64) ∗ ((ctx + 920#64) ↦₆₄ (-1#64)))) := by
  have hf304 := raw_meta_add_304_fetch rawPl25.base (fun _ => none)
  have hf324 := raw_meta_add_324_fetch rawPl25.base (fun _ => none)
  wp_step; wp_step; wp_step
  wp_str64_cl m1 hm1 hcl hcl1
  wp_step; wp_step; wp_step
  have hphysical : rwBytes m1 = rwBytes s0.mem := rwBytes_congr (fun a => congrFun hm1 a)
  apply SepWP.done (by simp [arm64_norm]) (by simp [arm64_norm, hrun])
  constructor
  · simp [arm64_norm, hm1, physPlusRw, hphysical, MallocngProcPreserved, hcl1]
  · sep_frame


/-- The reserve wrapper's entry-dependent clauses use permissions and
physical/process state, so a proved caller-cell store transports them
without assuming equality of memory contents. -/
theorem raw_mmap_reserve_entry_congr (s0 sm : State) (tp : BitVec 64)
    (errnoVal : BitVec 32) (len : Nat)
    (hsp : sm.sp = s0.sp) (hbrk : sm.brk = s0.brk)
    (hp : sm.mem.perm = s0.mem.perm) (hphys : sm.physMemAvail = s0.physMemAvail)
    (hproc : MallocngProcPreserved s0 sm) :
    (∀ sf, (rawAllocatorMmapReserveSpec tp errnoVal len).post () sm sf =
      (rawAllocatorMmapReserveSpec tp errnoVal len).post () s0 sf) ∧
    (∀ sf, (rawAllocatorMmapReserveSpec tp errnoVal len).onOom () sm sf =
      (rawAllocatorMmapReserveSpec tp errnoVal len).onOom () s0 sf) := by
  have hm (base : BitVec 64) :
      ((sm.mem.mapZero base (pageAlignUp len)).setPermNonFrozen
        base (pageAlignUp len) Perm.protNone).perm =
      ((s0.mem.mapZero base (pageAlignUp len)).setPermNonFrozen
        base (pageAlignUp len) Perm.protNone).perm := by
    funext a
    simp only [Memory.perm_setPermNonFrozen, Memory.perm_mapZero, hp]
  rcases hproc with ⟨hf, ht, htp, hb, ho, hs, ha⟩
  constructor <;> intro sf
  · simp only [rawAllocatorMmapReserveSpec, MallocngProcPreserved, MallocngMappedDelta,
      hf, ht, htp, hb, ho, hs, ha, hsp, hbrk, hp, hphys, stackFrame, hm,
      Memory.canMap_congr hp]
  · simp only [rawAllocatorMmapReserveSpec, MallocngMappedDelta,
      hf, ht, ha, hp, hphys]

/-- Brk-rejection fallback, real mmap request, standard reserve SVC and
syscall-return/RET compose through +368, with exact original-entry
physical accounting and all owned context cells retained. The reservation
length is derived from the concrete allocator invariant. -/
theorem raw_meta_brk_fallback_reserve [RlpRawPlaced] (s0 : State)
    (ctx prior tp : BitVec 64) (errnoVal : BitVec 32)
    {inflight : Nat} {base brkStart brk : BitVec 64}
    {liveCost peakCost peakCount : Nat} {st : MallocngSt}
    (hwf : MallocngWFInflight inflight base brkStart brk liveCost peakCost st)
    (hinflight : inflight ≤ 7) (hfree : st.freeMetas = [])
    (hbump : st.bumpMetas = []) (havail : st.availMetaPages = [])
    (hcount : totalLiveCount st ≤ peakCount)
    (hpc : s0.pc = rawPl25.base + 304#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (htp : s0.tpidrEl0 = tp)
    (hctx : s0.readReg64 .x20 + lo12Of (rawPl25.ρ "__malloc_context") = ctx)
    (hpage : s0.readReg64 .x24 = 4096#64)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl s0.mem) :
    let len := 4096 * 2 ^ (st.ctx.metaAllocShift.toNat + 1)
    SepWP (rawPC25.rebase rawPl25.base (fun _ => none)) (rawPl25.base + 368#64) s0
      ((((ctx + 40#64) ↦₆₄ 0#64) ∗ ((ctx + 920#64) ↦₆₄ prior)) ∗
        ((ctx + 48#64) ↦₆₄ st.ctx.metaAllocShift) ∗ stackFrame s0 64 ∗
        ((tp - 0xa4#64) ↦₃₂ errnoVal))
      (fun sf Q => sf.sp = s0.sp ∧ physPlusRw sf = physPlusRw s0 ∧
        (Q ⊢ ((rawAllocatorMmapReserveSpec tp errnoVal len).post () s0 sf ∗
          ((ctx + 48#64) ↦₆₄ st.ctx.metaAllocShift)) ∗
          (((ctx + 40#64) ↦₆₄ 0#64) ∗ ((ctx + 920#64) ↦₆₄ (-1#64)))))
      (fun sf => ⌜physPlusRw sf = physPlusRw s0⌝ ∗
        (rawAllocatorMmapReserveSpec tp errnoVal len).onOom () s0 sf) := by
  dsimp only
  have hreq := raw_meta_brk_fallback_empty s0 ctx prior hpc hrun hctx hcl
  refine heapVecU8_seq_frame (SepWP.mono hreq (fun _ _ _ _ hp => hp)) ?_
  intro sm Q hpcm hrunm
    ⟨⟨_, hx23, hx22, hx24, hspm, hbrk, hperm, hphys, hpotential, hproc, hclM⟩, hQ⟩
  apply SepWP.weaken_pre (sepConj_mono_left hQ)
  rw [sepConj_comm (((ctx + 40#64) ↦₆₄ 0#64) ∗ ((ctx + 920#64) ↦₆₄ (-1#64)))]
  have hspA : sm.spAligned = true := by simpa only [State.spAligned, hspm] using hsp
  have htpM : sm.tpidrEl0 = tp := hproc.2.2.1.trans htp
  have hcall := raw_meta_mmap_reserve_state_complete sm ctx tp errnoVal
    hwf hinflight hfree hbump havail hcount hpcm hrunm hspA htpM hx23
    (hx24.trans hpage) hx22 hclM
  dsimp only at hcall
  obtain ⟨hpost, hoom⟩ := raw_mmap_reserve_entry_congr s0 sm tp errnoVal
    (4096 * 2 ^ (st.ctx.metaAllocShift.toNat + 1)) hspm hbrk hperm hphys hproc
  have hcall' := SepWP.mono hcall (fun _ _ _ _ hp => hp) (by
    intro sf R _ hm
    simpa only [hpotential, hoom sf] using hm)
  simp only [stackFrame, hspm] at hcall' ⊢
  refine heapVecU8_seq_frame hcall' ?_
  intro sf T hpcf hrunf ⟨hspf, hpotentialF, hT⟩
  apply SepWP.done hpcf hrunf
  exact ⟨hspf, hpotentialF.trans hpotential,
    by simpa only [hpost sf] using sepConj_mono_left hT⟩


/-- An actual rejected initial-brk result follows its real branch and
executes fallback setup, reservation SVC, helper and RET through +368.
No allocator outcome is replaced by a success assumption. -/
theorem raw_meta_brk_rejected_reserve [RlpRawPlaced] (s0 : State)
    (ctx prior tp : BitVec 64) (errnoVal : BitVec 32)
    {inflight : Nat} {base brkStart brk : BitVec 64}
    {liveCost peakCost peakCount : Nat} {st : MallocngSt}
    (hwf : MallocngWFInflight inflight base brkStart brk liveCost peakCost st)
    (hinflight : inflight ≤ 7) (hfree : st.freeMetas = [])
    (hbump : st.bumpMetas = []) (havail : st.availMetaPages = [])
    (hcount : totalLiveCount st ≤ peakCount)
    (hpc : s0.pc = rawPl25.base + 468#64) (hrun : s0.status = .Running)
    (hreject : s0.readReg64 .x22 ≠ s0.readReg64 .x0)
    (hsp : s0.spAligned = true) (htp : s0.tpidrEl0 = tp)
    (hctx : s0.readReg64 .x20 + lo12Of (rawPl25.ρ "__malloc_context") = ctx)
    (hpage : s0.readReg64 .x24 = 4096#64)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl s0.mem) :
    let len := 4096 * 2 ^ (st.ctx.metaAllocShift.toNat + 1)
    SepWP (rawPC25.rebase rawPl25.base (fun _ => none)) (rawPl25.base + 368#64) s0
      ((((ctx + 40#64) ↦₆₄ 0#64) ∗ ((ctx + 920#64) ↦₆₄ prior)) ∗
        ((ctx + 48#64) ↦₆₄ st.ctx.metaAllocShift) ∗ stackFrame s0 64 ∗
        ((tp - 0xa4#64) ↦₃₂ errnoVal))
      (fun sf Q => sf.sp = s0.sp ∧ physPlusRw sf = physPlusRw s0 ∧
        (Q ⊢ ((rawAllocatorMmapReserveSpec tp errnoVal len).post () s0 sf ∗
          ((ctx + 48#64) ↦₆₄ st.ctx.metaAllocShift)) ∗
          (((ctx + 40#64) ↦₆₄ 0#64) ∗ ((ctx + 920#64) ↦₆₄ (-1#64)))))
      (fun sf => ⌜physPlusRw sf = physPlusRw s0⌝ ∗
        (rawAllocatorMmapReserveSpec tp errnoVal len).onOom () s0 sf) := by
  dsimp only
  have hreq := raw_meta_brk_initial_rejected s0 hpc hrun hreject
  rw [← emp_sepConj ((((ctx + 40#64) ↦₆₄ 0#64) ∗ ((ctx + 920#64) ↦₆₄ prior)) ∗
    ((ctx + 48#64) ↦₆₄ st.ctx.metaAllocShift) ∗ stackFrame s0 64 ∗
    ((tp - 0xa4#64) ↦₃₂ errnoVal))]
  refine heapVecU8_seq_frame (SepWP.mono hreq (fun _ _ _ _ hp => hp)) ?_
  intro sm Q hpcm hrunm ⟨⟨hspm, hmem, hbrk, hphys, hregs, hproc⟩, hQ⟩
  apply SepWP.weaken_pre (sepConj_mono_left hQ)
  rw [emp_sepConj]
  have hspA : sm.spAligned = true := by simpa only [State.spAligned, hspm] using hsp
  have htpM : sm.tpidrEl0 = tp := hproc.2.2.1.trans htp
  have hctxM : sm.readReg64 .x20 + lo12Of (rawPl25.ρ "__malloc_context") = ctx := by
    rw [hregs .x20]; exact hctx
  have hc : alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl sm.mem := by rwa [hmem]
  have heq : physPlusRw sm = physPlusRw s0 := by simp only [physPlusRw, hmem, hphys]
  have hcall := raw_meta_brk_fallback_reserve sm ctx prior tp errnoVal hwf
    hinflight hfree hbump havail hcount hpcm hrunm hspA htpM hctxM
    ((hregs .x24).trans hpage) hc
  dsimp only at hcall
  obtain ⟨hpost, hoom⟩ := raw_mmap_reserve_entry_congr s0 sm tp errnoVal
    (4096 * 2 ^ (st.ctx.metaAllocShift.toNat + 1)) hspm hbrk
    (congrArg Memory.perm hmem) hphys hproc
  simpa only [hspm, heq, hpost, hoom, stackFrame] using hcall

end CaseStudies.AlloyRlp.Proofs.Raw
