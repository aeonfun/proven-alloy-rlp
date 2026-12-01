module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorMetaAuxvScan

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

set_option maxHeartbeats 2000000
set_option Elab.async false

/-- The actual lazy-init setup, arbitrary complete auxv scan, stock owned
memcpy and real context-secret/initDone stores, returning to original metadata
dispatch. Snapshot and source/libc ownership survive, and the saved scratch,
secret and initDone words have the values actually written by these instructions.
No allocator premise is used. -/
theorem tierCAllocatorVm_meta_secret [RlpTierCHeapPlaced]
    (s0 : State) (auxv random secret oldSecret saved21 saved22 oldScratch nullVal : BitVec 64)
    (pre suf : List (BitVec 64 × BitVec 64))
    (hpre : ∀ e ∈ pre, e.1 ≠ 0#64 ∧ e.1 ≠ 25#64)
    (hsuf : ∀ e ∈ suf, e.1 ≠ 0#64 ∧ e.1 ≠ 25#64)
    (hpc : s0.pc = tierCMetaInitPl25.base + 92#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem)
    (hx20 : s0.readReg64 .x20 = Obj.pageOf (nestedMpl.ρ "__malloc_context")) :
    let entries := pre ++ [(25#64, random)] ++ suf ++ [(0#64, nullVal)]
    let finish := BitVec.ofNat 64 (16 * (pre.length + 1 + suf.length))
    SepWP (tierCMetaInitPC25.rebase tierCMetaInitPl25.base (fun _ => none))
      (tierCMetaInitPl25.base + 28#64) s0
      (((nestedMpl.ρ "__libc" + 8#64) ↦₆₄ auxv) ∗
        ((s0.sp + 32#64) ↦₆₄ saved21) ∗ ((s0.sp + 40#64) ↦₆₄ saved22) ∗
        ((s0.sp + 72#64) ↦₆₄ oldScratch) ∗
        (auxv ↦₆₄* (entries.flatMap fun e => [e.1, e.2])) ∗
        ((random + 8#64) ↦₆₄ secret) ∗ (nestedMpl.ρ "__malloc_context" ↦₆₄ oldSecret) ∗
        ((nestedMpl.ρ "__malloc_context" + 8#64) ↦₃₂ 0#32))
      (sepPost (fun sf => sf.sp = s0.sp ∧
        CalleeSavedPreserved (s0.writeReg64 .x19 finish) sf ∧
        MallocngProcPreserved s0 sf ∧ sf.mem.perm = s0.mem.perm ∧
        sf.physMemAvail = s0.physMemAvail ∧ sf.brk = s0.brk)
        (((nestedMpl.ρ "__libc" + 8#64) ↦₆₄ auxv) ∗
          ((s0.sp + 32#64) ↦₆₄ s0.readReg64 .x21) ∗
          ((s0.sp + 40#64) ↦₆₄ s0.readReg64 .x22) ∗ ((s0.sp + 72#64) ↦₆₄ secret) ∗
          (auxv ↦₆₄* (entries.flatMap fun e => [e.1, e.2])) ∗
          ((random + 8#64) ↦₆₄ secret) ∗ (nestedMpl.ρ "__malloc_context" ↦₆₄ secret) ∗
          ((nestedMpl.ρ "__malloc_context" + 8#64) ↦₃₂ 1#32))) := by
  dsimp only
  let body := pre ++ [(25#64, random)] ++ suf
  let finish := BitVec.ofNat 64 (16 * (pre.length + 1 + suf.length))
  have hlen : body.length = pre.length + 1 + suf.length := by
    simp only [body, List.length_append, List.length_singleton]
  have hpack : (auxv ↦₆₄* ((body ++ [(0#64, nullVal)]).flatMap fun e => [e.1, e.2])) =
      tierCMetaAuxvPairs auxv 0#64 body ∗
        ((auxv + finish) ↦₆₄ 0#64) ∗ ((auxv + finish + 8#64) ↦₆₄ nullVal) := by
    have hh := tierCMetaAuxvPairs_words auxv 0#64 (body ++ [(0#64, nullVal)])
    simp only [BitVec.add_zero] at hh
    rw [← hh, tierCMetaAuxvPairs_append]
    simp only [tierCMetaAuxvPairs, hlen, BitVec.zero_add, sepConj_emp, finish]
  change SepWP _ _ _ (_ ∗ _ ∗ _ ∗ _ ∗
    (auxv ↦₆₄* ((body ++ [(0#64, nullVal)]).flatMap fun e => [e.1, e.2])) ∗ _ ∗ _ ∗ _) _
  rw [hpack]
  have hsetup := tierCAllocatorVm_meta_init_setup s0 auxv oldScratch saved21 saved22
    hpc hrun hsp hcl
  apply MultiPlacedLib.seq_codeLoaded (mid := tierCMetaInitPl25.base + 172#64) hcl
  refine SepWP.bind_sepPost hsetup
    (F := tierCMetaAuxvPairs auxv 0#64 body ∗ ((auxv + finish) ↦₆₄ 0#64) ∗
      ((auxv + finish + 8#64) ↦₆₄ nullVal) ∗ ((random + 8#64) ↦₆₄ secret) ∗
      (nestedMpl.ρ "__malloc_context" ↦₆₄ oldSecret) ∗
      ((nestedMpl.ρ "__malloc_context" + 8#64) ↦₃₂ 0#32))
    (by sep_entail) ?_
  intro sm hpcm hrunm hm
  rcases hm with ⟨h0m, h19m, h21m, h22m, hspm, hcsm, hprocm, hpermm, hphysm, hbrkm⟩
  apply SepWP.done hpcm hrunm
  intro hclm
  have hscan := tierCAllocatorVm_meta_auxv_scan sm auxv 0#64 random (s0.sp + 72#64) secret
    pre suf hpre hsuf hpcm hrunm (by simpa only [State.spAligned, hspm] using hsp)
    hclm h0m h19m h21m h22m
  simp only [BitVec.zero_add] at hscan
  apply MultiPlacedLib.seq_codeLoaded (mid := tierCMetaInitPl25.base + 172#64) hclm
  refine SepWP.bind_sepPost hscan
    (F := ((sm.sp + 32#64) ↦₆₄ s0.readReg64 .x21) ∗
      ((sm.sp + 40#64) ↦₆₄ s0.readReg64 .x22) ∗ ((auxv + finish) ↦₆₄ 0#64) ∗
      ((auxv + finish + 8#64) ↦₆₄ nullVal) ∗
      (nestedMpl.ρ "__malloc_context" ↦₆₄ oldSecret) ∗
      ((nestedMpl.ρ "__malloc_context" + 8#64) ↦₃₂ 0#32)) ?_ ?_
  · simp only [hspm]
    apply Entails.trans (Q :=
      tierCMetaAuxvPairs auxv 0#64 body ∗ memRegion (s0.sp + 72#64) 8 ∗
      ((random + 8#64) ↦₆₄ secret) ∗ ((nestedMpl.ρ "__libc" + 8#64) ↦₆₄ auxv) ∗
      (((s0.sp + 32#64) ↦₆₄ s0.readReg64 .x21) ∗
        ((s0.sp + 40#64) ↦₆₄ s0.readReg64 .x22) ∗ ((auxv + finish) ↦₆₄ 0#64) ∗
        ((auxv + finish + 8#64) ↦₆₄ nullVal) ∗
        (nestedMpl.ρ "__malloc_context" ↦₆₄ oldSecret) ∗
        ((nestedMpl.ρ "__malloc_context" + 8#64) ↦₃₂ 0#32)))
    · rw [memRegion_cells _ 1 (by decide)]
      simp only [cells_succ, cells_zero, sepConj_emp, sepExists_sepConj_left, sepExists_sepConj_right]
      apply Entails.sepExists_right ((s0.sp + 72#64) * 1103515245#64)
      sep_entail
    · dsimp only [body]; sep_entail
  · intro sc hpcc hrunc hc
    rcases hc with ⟨h0c, h19c, hspc, hcsc, hprocc, hpermc, hphysc, hbrkc⟩
    apply SepWP.done hpcc hrunc
    intro hclc
    have h20c : sc.readReg64 .x20 = Obj.pageOf (nestedMpl.ρ "__malloc_context") :=
      hcsc.readReg64_x20.trans (hcsm.readReg64_x20.trans hx20)
    have hcommit := tierCAllocatorVm_meta_init_commit sc auxv finish secret oldSecret
      (s0.readReg64 .x21) (s0.readReg64 .x22) 0#32 hpcc hrunc
      (by simpa only [State.spAligned, hspc, hspm] using hsp) hclc h0c h19c h20c
    refine SepWP.done_sepPost hcommit
      (F := tierCMetaAuxvPairs auxv 0#64 body ∗ ((auxv + finish + 8#64) ↦₆₄ nullVal) ∗
        ((random + 8#64) ↦₆₄ secret) ∗ ((nestedMpl.ρ "__libc" + 8#64) ↦₆₄ auxv))
      (by simp only [hspc, hspm]; sep_entail) ?_ ?_
    · intro sf hpcf hrunf hf
      rcases hf with ⟨hspf, hcsf, hprocf, hpermf, hphysf, hbrkf⟩
      have hcsAll : CalleeSavedPreserved (s0.writeReg64 .x19 finish) sf := by
        simp only [CalleeSavedPreserved, arm64_norm] at hcsm hcsc hcsf ⊢
        rcases hcsm with ⟨a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, afp, av⟩
        rcases hcsc with ⟨b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, bfp, bv⟩
        rcases hcsf with ⟨c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, cfp, cv⟩
        exact ⟨c19.trans b19, c20.trans (b20.trans a20), c21, c22,
          c23.trans (b23.trans a23), c24.trans (b24.trans a24), c25.trans (b25.trans a25),
          c26.trans (b26.trans a26), c27.trans (b27.trans a27), c28.trans (b28.trans a28),
          cfp.trans (bfp.trans afp), cv.trans (bv.trans av)⟩
      have hprocAll : MallocngProcPreserved s0 sf := by
        rcases hprocm with ⟨a1, a2, a3, a4, a5, a6, a7⟩
        rcases hprocc with ⟨b1, b2, b3, b4, b5, b6, b7⟩
        rcases hprocf with ⟨c1, c2, c3, c4, c5, c6, c7⟩
        exact ⟨c1.trans (b1.trans a1), c2.trans (b2.trans a2), c3.trans (b3.trans a3),
          c4.trans (b4.trans a4), c5.trans (b5.trans a5), c6.trans (b6.trans a6),
          c7.trans (b7.trans a7)⟩
      exact ⟨hspf.trans (hspc.trans hspm), hcsAll, hprocAll,
        hpermf.trans (hpermc.trans hpermm), hphysf.trans (hphysc.trans hphysm),
        hbrkf.trans (hbrkc.trans hbrkm)⟩
    · simp only [hspc, hspm]
      sep_entail

end CaseStudies.AlloyRlp.Proofs
