module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawMetaAvailableReturn

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs
open VerifiedLibraries.Mallocng.Proofs.AllocMetaFullH

set_option maxHeartbeats 8000000
set_option Elab.async false

@[simp] theorem raw_meta_libc_resolve [RlpRawPlaced] :
    rawPl25.ρ "__libc" = rawMpl.ρ "__libc" := by
  have hl : lookupBlockSym "__libc" alloyRlpTierCHeapMultiLib.blocks = none := by decide
  simp [rawPl25, MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, hl]

/-- The page's alignment and address-space fit follow directly from the
current allocator invariant and the actual nonzero available-page count.
They are not independent bounds to assume at the decoder boundary. -/
theorem raw_meta_available_page_bounds
    {inflight : Nat} {base brkStart brk : BitVec 64}
    {liveCost peakCost : Nat} {st : MallocngSt}
    (hwf : MallocngWFInflight inflight base brkStart brk liveCost peakCost st)
    (hnz : st.ctx.availMetaAreaCount ≠ 0#64) :
    4096 ∣ st.ctx.availMetaAreas.toNat ∧ st.ctx.availMetaAreas.toNat + 4096 ≤ 2^48 := by
  have hpos : 0 < st.ctx.availMetaAreaCount.toNat := by
    apply Nat.pos_of_ne_zero
    intro hz
    apply hnz
    exact BitVec.eq_of_toNat_eq hz
  have hmem : st.ctx.availMetaAreas ∈ st.availMetaPages := by
    rw [hwf.guard_avail_wf.2.2.1]
    exact List.mem_map.mpr ⟨0, List.mem_range.mpr hpos, by simp⟩
  obtain ⟨_, halign, hfit, _⟩ := hwf.guard_avail_wf.2.2.2 st.ctx.availMetaAreas hmem
  exact ⟨Nat.dvd_of_mod_eq_zero halign, hfit⟩

/-- The entire initialized available-page path from actual allocator entry
through mprotect, metadata commit, allocation of its first slot and RET.
Every saved-register premise of the continuation is derived from the real
prologue and call; scratch and untouched page bytes are returned exactly. -/
theorem raw_meta_initialized_available [RlpRawPlaced] (s0 : State)
    (pages ap secret head tail priorNext priorAvail : BitVec 64)
    (hnz : pages ≠ 0#64) (halign : 4096 ∣ ap.toNat) (hfit : ap.toNat + 4096 ≤ 2^48)
    (hpc : s0.pc = rawPl25.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl s0.mem) :
    let ctx := rawPl25.ρ "__malloc_context"
    SepWP (rawPC25.rebase rawPl25.base (fun _ => none)) (s0.readReg64 .lr) s0
      (((ctx + 8#64) ↦₃₂ 1#32) ∗ ((ctx + 16#64) ↦₆₄ 0#64) ∗
        ((ctx + 32#64) ↦₆₄ 0#64) ∗ ((ctx + 40#64) ↦₆₄ pages) ∗
        ((rawMpl.ρ "__libc" + 48#64) ↦₆₄ 4096#64) ∗ stackFrame s0 128 ∗
        ((ctx + 72#64) ↦₆₄ ap) ∗ (ap ↦ₙ List.replicate 4096 0#8) ∗
        (ctx ↦₆₄ secret) ∗ ((ctx + 56#64) ↦₆₄ head) ∗ ((ctx + 64#64) ↦₆₄ tail) ∗
        (if tail = 0#64 then emp else (tail + 8#64) ↦₆₄ priorNext) ∗
        ((ctx + 24#64) ↦₆₄ priorAvail))
      (sepPost (fun sf => sf.readReg64 .x0 = ap + 24#64 ∧ sf.sp = s0.sp ∧
        CalleeSavedPreserved s0 sf ∧ MallocngProcPreserved s0 sf ∧ sf.brk = s0.brk ∧
        physPlusRw s0 ≤ physPlusRw sf ∧ HeapRwUpgrade s0.mem sf.mem [(ap, 4096)] ∧
        alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl sf.mem ∧
        MallocngMappedDelta 0 0 s0.mem sf.mem)
        (((ctx + 8#64) ↦₃₂ 1#32) ∗ ((ctx + 16#64) ↦₆₄ 0#64) ∗
          (ctx ↦₆₄ secret) ∗ ((ctx + 40#64) ↦₆₄ (pages - 1#64)) ∗
          ((ctx + 56#64) ↦₆₄ (if tail = 0#64 then ap else head)) ∗
          ((ctx + 64#64) ↦₆₄ ap) ∗ ((ctx + 72#64) ↦₆₄ (ap + 4096#64)) ∗
          (ap ↦₆₄ secret) ∗ ((ap + 8#64) ↦₆₄ 0#64) ∗ ((ap + 16#64) ↦₃₂ 101#32) ∗
          (if tail = 0#64 then emp else (tail + 8#64) ↦₆₄ ap) ∗
          rawMetaSavedRegs (s0.sp - 80#64) s0 ∗ ((ctx + 24#64) ↦₆₄ (ap + 64#64)) ∗
          ((ctx + 32#64) ↦₆₄ 100#64) ∗ ((ap + 24#64) ↦₆₄ 0#64) ∗
          ((ap + 32#64) ↦₆₄ 0#64) ∗ ((ap + 20#64) ↦₃₂ 0#32) ∗
          ((ap + 40#64) ↦ₛ List.replicate 4056 0#8) ∗ memRegion (s0.sp - 128#64) 48 ∗
          memRegion (s0.sp - 16#64) 16 ∗
          ((rawMpl.ρ "__libc" + 48#64) ↦₆₄ 4096#64)))
      (fun sf => ⌜physPlusRw sf = physPlusRw s0 ∧ sf.mem.perm = s0.mem.perm ∧
        sf.physMemAvail = s0.physMemAvail ∧ sf.physMemAvail < 4096 ∧
        HeapRwUpgrade s0.mem sf.mem []⌝) := by
  dsimp only
  have hslow := raw_meta_slow_entry s0 pages hpc hrun hsp hcl
  dsimp only at hslow
  simp only [raw_meta_libc_resolve] at hslow
  have hs : stackFrame s0 128 =
      memRegion (s0.sp - 128#64) 48 ∗ stackFrame s0 80 := by
    exact memRegion_split_sub s0.sp 128 48 80
  rw [hs]
  refine SepWP.bind_sepPost (SepWP.mono hslow (fun _ _ _ _ hp => hp))
    (F := ((rawPl25.ρ "__malloc_context" + 72#64) ↦₆₄ ap) ∗
      (ap ↦ₙ List.replicate 4096 0#8) ∗ (rawPl25.ρ "__malloc_context" ↦₆₄ secret) ∗
      ((rawPl25.ρ "__malloc_context" + 56#64) ↦₆₄ head) ∗
      ((rawPl25.ρ "__malloc_context" + 64#64) ↦₆₄ tail) ∗
      (if tail = 0#64 then emp else (tail + 8#64) ↦₆₄ priorNext) ∗
      ((rawPl25.ρ "__malloc_context" + 24#64) ↦₆₄ priorAvail) ∗
      memRegion (s0.sp - 128#64) 48)
    (by sep_entail) ?_
  intro sm hpcm hrunm ⟨hspm, hx1, hx2, hctx, hx24, hcs, hproc, hbrk, hperm,
    hphys, hpot, _, hclM⟩
  have hspA : sm.spAligned = true := by
    simpa only [State.spAligned, hspm] using spAligned_sub s0.sp 80#64 hsp
  have hcall := raw_meta_available_return s0 sm (rawPl25.ρ "__malloc_context") pages ap
    secret head tail priorNext priorAvail 0#64 hnz halign hfit
    hpcm hrunm hspA hx1 hx2 hx24 hctx hcs hclM
  have hcall' := SepWP.mono hcall (fun _ _ _ _ hp => hp)
    (oom' := fun sf => ⌜physPlusRw sf = physPlusRw s0 ∧ sf.mem.perm = s0.mem.perm ∧
      sf.physMemAvail = s0.physMemAvail ∧ sf.physMemAvail < 4096 ∧
      HeapRwUpgrade s0.mem sf.mem []⌝) (by
        intro sf R _ hm
        rw [satisfies_pure_sepConj] at hm ⊢
        rcases hm with ⟨⟨hpotF, hpermF, hphysF, hshort, hup⟩, hR⟩
        exact ⟨⟨hpotF.trans hpot, hpermF.trans hperm, hphysF.trans hphys, hshort,
          by simpa only [HeapRwUpgrade, hperm] using hup⟩, hR⟩)
  refine SepWP.done_sepPost hcall'
    (F := ((rawPl25.ρ "__malloc_context" + 8#64) ↦₃₂ 1#32) ∗
      ((rawPl25.ρ "__malloc_context" + 16#64) ↦₆₄ 0#64) ∗
      memRegion (s0.sp - 16#64) 16)
    (by simp only [stackFrame, hspm]; sep_entail) ?_
    (by simp only [stackFrame, hspm]; sep_entail)
  intro sf _ _ ⟨hx0F, hspF, hcsF, hprocF, hbrkF, hpotF, hup, hclF, hdelta⟩
  have hsp0 : sf.sp = s0.sp := by rw [hspF, hspm]; bv_arith
  have hproc0 : MallocngProcPreserved s0 sf := by
    rcases hproc with ⟨hf, ht, hp, hb, ho, hs, ha⟩
    simpa only [MallocngProcPreserved, hf, ht, hp, hb, ho, hs, ha] using hprocF
  exact ⟨hx0F, hsp0, hcsF, hproc0, hbrkF.trans hbrk,
    by rwa [hpot] at hpotF, by simpa only [HeapRwUpgrade, hperm] using hup, hclF, by
      simpa only [MallocngMappedDelta, hperm] using hdelta⟩

end CaseStudies.AlloyRlp.Proofs.Raw
