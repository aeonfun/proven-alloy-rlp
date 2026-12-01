module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawBrkFallback

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs
open ProofLib.ProgramReflection ProofLib.GenPlacedFetches

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

@[simp, arm64_norm] theorem raw_meta_add_508_fetch [RlpRawPlaced]
    (b : BitVec 64) (X : String → Option (State → State)) :
    (rawPC25.rebase b X).fetch (b + 508#64) =
      some (.addSubImm .W64 .ADD (.gpr 1#5) (.gpr 20#5)
        ((lo12Of (rawPl25.ρ "__malloc_context")).truncate 12) false) := by
  exact fetch_rebase_addLo12_of_placeable
    (r := {off := 508, kind := .addLo12, sym := "__malloc_context"})
    (w := 0x91000281#32) rawPlaceable25 (by rfl_kernel) rfl
    (Or.inr (CodeBlock.relaxableAt_false_of_kind
      (r := {off := 504, kind := .call26, sym := "__mmap"}) (by rfl_kernel) (by decide)))
    (hookAtOff?_rebase_of_placeable (b := b) (X := X)
      raw25_code_eq raw25_tree_size rawPlaceable25 (by decide))
    (by rfl_kernel) rfl
    (blk_target_ext_zero (lib := rawLib25) (pl := rawPl25)
      (sym := "__malloc_context") rfl (by rfl_kernel) rfl) rfl rfl

/-- The accepted regular brk result follows the actual fallthrough. -/
theorem raw_meta_brk_grow_accepted [RlpRawPlaced] (s0 : State)
    (hpc : s0.pc = rawPl25.base + 296#64) (hrun : s0.status = .Running)
    (he : s0.readReg64 .x22 = s0.readReg64 .x0) :
    SepWP (rawPC25.rebase rawPl25.base (fun _ => none))
      (rawPl25.base + 508#64) s0 emp
      (sepPost (fun sf => sf.sp = s0.sp ∧ sf.mem = s0.mem ∧
        sf.brk = s0.brk ∧ sf.physMemAvail = s0.physMemAvail ∧
        (∀ r : Reg, sf.readReg64 r = s0.readReg64 r) ∧
        MallocngProcPreserved s0 sf) emp) := by
  have hz : s0.readReg64 .x22 - s0.readReg64 .x0 = 0#64 := by rw [he]; bv_arith
  unfold MallocngProcPreserved
  wp_step; wp_step
  apply SepWP.done (by simp [arm64_norm]) (by simp [arm64_norm, hrun])
  constructor
  · simp [arm64_norm]
  · exact Entails.refl _

/-- Collision rejection follows the actual backward branch to mmap setup. -/
theorem raw_meta_brk_grow_rejected [RlpRawPlaced] (s0 : State)
    (hpc : s0.pc = rawPl25.base + 296#64) (hrun : s0.status = .Running)
    (he : s0.readReg64 .x22 ≠ s0.readReg64 .x0) :
    SepWP (rawPC25.rebase rawPl25.base (fun _ => none))
      (rawPl25.base + 304#64) s0 emp
      (sepPost (fun sf => sf.sp = s0.sp ∧ sf.mem = s0.mem ∧
        sf.brk = s0.brk ∧ sf.physMemAvail = s0.physMemAvail ∧
        (∀ r : Reg, sf.readReg64 r = s0.readReg64 r) ∧
        MallocngProcPreserved s0 sf) emp) := by
  have hz : s0.readReg64 .x22 - s0.readReg64 .x0 ≠ 0#64 := by
    intro hz
    apply he
    bv_arith
  unfold MallocngProcPreserved
  wp_step; wp_step
  apply SepWP.done (by simp [arm64_norm, he]) (by simp [arm64_norm, hrun])
  constructor
  · simp [arm64_norm]
  · exact Entails.refl _

/-- The real compare and branch select the decommit or fallback path
without a caller assumption about the brk syscall's result. -/
theorem raw_meta_brk_grow_dispatch [RlpRawPlaced] (s0 : State)
    (hpc : s0.pc = rawPl25.base + 296#64) (hrun : s0.status = .Running) :
    SepWP (rawPC25.rebase rawPl25.base (fun _ => none))
      (if s0.readReg64 .x22 = s0.readReg64 .x0 then
        rawPl25.base + 508#64 else rawPl25.base + 304#64) s0 emp
      (sepPost (fun sf => sf.sp = s0.sp ∧ sf.mem = s0.mem ∧
        sf.brk = s0.brk ∧ sf.physMemAvail = s0.physMemAvail ∧
        (∀ r : Reg, sf.readReg64 r = s0.readReg64 r) ∧
        MallocngProcPreserved s0 sf) emp) := by
  by_cases he : s0.readReg64 .x22 = s0.readReg64 .x0
  · rw [ite_eq_left he]
    exact raw_meta_brk_grow_accepted s0 hpc hrun he
  · rw [ite_eq_right he]
    exact raw_meta_brk_grow_rejected s0 hpc hrun he


/-- The common successful-brk continuation stores the real availability
counter and new break, then reaches metadata activation at +672. This is
shared by direct growth and initial growth after guard decommit. -/
theorem raw_meta_brk_store_complete [RlpRawPlaced] (s0 : State)
    (ctx priorCount priorBrk newBrk : BitVec 64)
    (hpc : s0.pc = rawPl25.base + 508#64) (hrun : s0.status = .Running)
    (hctx : s0.readReg64 .x20 + lo12Of (rawPl25.ρ "__malloc_context") = ctx)
    (hpage : s0.readReg64 .x24 = 4096#64) (hnew : s0.readReg64 .x22 = newBrk)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl s0.mem) :
    SepWP (rawPC25.rebase rawPl25.base (fun _ => none)) (rawPl25.base + 672#64) s0
      (((ctx + 40#64) ↦₆₄ priorCount) ∗ ((ctx + 920#64) ↦₆₄ priorBrk))
      (sepPost (fun sf => sf.readReg64 .x1 = ctx ∧ sf.readReg64 .x0 = 1#64 ∧
        sf.readReg64 .x20 = s0.readReg64 .x20 ∧
        sf.readReg64 .x21 = s0.readReg64 .x21 ∧ sf.readReg64 .x22 = newBrk ∧
        sf.readReg64 .x24 = 4096#64 ∧ sf.sp = s0.sp ∧ sf.brk = s0.brk ∧
        sf.mem.perm = s0.mem.perm ∧ sf.physMemAvail = s0.physMemAvail ∧
        physPlusRw sf = physPlusRw s0 ∧ MallocngProcPreserved s0 sf ∧
        alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl sf.mem)
        (((ctx + 40#64) ↦₆₄ 1#64) ∗ ((ctx + 920#64) ↦₆₄ newBrk))) := by
  have hf508 := raw_meta_add_508_fetch rawPl25.base (fun _ => none)
  wp_step; wp_step
  wp_str64_cl m1 hm1 hcl hcl1
  wp_str64_cl m2 hm2 hcl1 hcl2
  wp_step
  have hperm : m2.perm = s0.mem.perm := hm2.trans hm1
  have hphysical : rwBytes m2 = rwBytes s0.mem := rwBytes_congr (fun a => congrFun hperm a)
  apply SepWP.done (by simp [arm64_norm]) (by simp [arm64_norm, hrun])
  constructor
  · simp [arm64_norm, hpage, hnew, hperm, physPlusRw, hphysical, MallocngProcPreserved, hcl2]
  · sep_frame


/-- A successful ordinary brk result follows the real branch and both
context stores to the common metadata entry, retaining exact physical
potential and the original owned context cells. -/
theorem raw_meta_brk_grow_accepted_store [RlpRawPlaced] (s0 : State)
    (ctx priorCount priorBrk newBrk : BitVec 64)
    (hpc : s0.pc = rawPl25.base + 296#64) (hrun : s0.status = .Running)
    (hresult : s0.readReg64 .x22 = s0.readReg64 .x0)
    (hctx : s0.readReg64 .x20 + lo12Of (rawPl25.ρ "__malloc_context") = ctx)
    (hpage : s0.readReg64 .x24 = 4096#64) (hnew : s0.readReg64 .x22 = newBrk)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl s0.mem) :
    SepWP (rawPC25.rebase rawPl25.base (fun _ => none)) (rawPl25.base + 672#64) s0
      (((ctx + 40#64) ↦₆₄ priorCount) ∗ ((ctx + 920#64) ↦₆₄ priorBrk))
      (sepPost (fun sf => sf.readReg64 .x1 = ctx ∧ sf.readReg64 .x0 = 1#64 ∧
        sf.readReg64 .x20 = s0.readReg64 .x20 ∧
        sf.readReg64 .x21 = s0.readReg64 .x21 ∧ sf.readReg64 .x22 = newBrk ∧
        sf.readReg64 .x24 = 4096#64 ∧ sf.sp = s0.sp ∧ sf.brk = s0.brk ∧
        sf.mem.perm = s0.mem.perm ∧ sf.physMemAvail = s0.physMemAvail ∧
        physPlusRw sf = physPlusRw s0 ∧ MallocngProcPreserved s0 sf ∧
        alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl sf.mem)
        (((ctx + 40#64) ↦₆₄ 1#64) ∗ ((ctx + 920#64) ↦₆₄ newBrk))) := by
  have hreq := raw_meta_brk_grow_accepted s0 hpc hrun hresult
  rw [← emp_sepConj (((ctx + 40#64) ↦₆₄ priorCount) ∗ ((ctx + 920#64) ↦₆₄ priorBrk))]
  refine heapVecU8_seq_frame hreq ?_
  intro sm Q hpcm hrunm ⟨⟨hspm, hmem, hbrk, hphys, hregs, hproc⟩, hQ⟩
  apply SepWP.weaken_pre (sepConj_mono_left hQ)
  rw [emp_sepConj]
  have hc : alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl sm.mem := by rwa [hmem]
  have hctxM : sm.readReg64 .x20 + lo12Of (rawPl25.ρ "__malloc_context") = ctx := by
    rw [hregs .x20]; exact hctx
  have heq : physPlusRw sm = physPlusRw s0 := by simp only [physPlusRw, hmem, hphys]
  have hprocEq (sf : State) : MallocngProcPreserved sm sf = MallocngProcPreserved s0 sf := by
    rcases hproc with ⟨hf, ht, hp, hb, ho, hs, ha⟩
    simp only [MallocngProcPreserved, hf, ht, hp, hb, ho, hs, ha]
  have hcall := raw_meta_brk_store_complete sm ctx priorCount priorBrk newBrk hpcm hrunm
    hctxM ((hregs .x24).trans hpage) ((hregs .x22).trans hnew) hc
  simpa only [hspm, hbrk, hmem, hphys, hregs, hprocEq, heq] using hcall


/-- An ordinary brk rejection executes the actual fallback reservation
through +368, retaining every context cell and terminal no-gap outcome. -/
theorem raw_meta_brk_grow_rejected_reserve [RlpRawPlaced] (s0 : State)
    (ctx prior tp : BitVec 64) (errnoVal : BitVec 32)
    {inflight : Nat} {base brkStart brk : BitVec 64}
    {liveCost peakCost peakCount : Nat} {st : MallocngSt}
    (hwf : MallocngWFInflight inflight base brkStart brk liveCost peakCost st)
    (hinflight : inflight ≤ 7) (hfree : st.freeMetas = [])
    (hbump : st.bumpMetas = []) (havail : st.availMetaPages = [])
    (hcount : totalLiveCount st ≤ peakCount)
    (hpc : s0.pc = rawPl25.base + 296#64) (hrun : s0.status = .Running)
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
  have hreq := raw_meta_brk_grow_rejected s0 hpc hrun hreject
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
