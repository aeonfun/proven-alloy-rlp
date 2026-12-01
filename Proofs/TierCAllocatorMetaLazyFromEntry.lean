module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorMetaLazyEntry

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 2000000
set_option Elab.async false

/-- Original uninitialized metadata entry through the real complete secret
scan/copy/commit and all exhausted-source dispatch instructions to the lazy
brk query. The original WF determines the zero state; the intermediate core
retains exact current ownership without assuming initialized brk WF.
All144 scratch bytes and saved ABI words are retained for the continuation. -/
theorem tierCAllocatorVm_meta_lazy_from_entry [RlpTierCHeapPlaced]
    (s0 : State) (inflight : Nat) (γ : GhostName) (brkStart : BitVec 64)
    (liveCost peakCost : Nat) (st : MallocngSt)
    (hw : MallocngWFInflight inflight (nestedMpl.base 20) brkStart s0.brk liveCost peakCost st)
    (hinit : st.ctx.initDone = 0#32)
    (hpc : s0.pc = tierCMetaExhaustedPl25.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem) :
    let A := mallocngAddrsOfPlacement
      (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
    SepWP (tierCMetaExhaustedPC25.rebase tierCMetaExhaustedPl25.base (fun _ => none))
      (tierCMetaExhaustedPl25.base + 424#64) s0
      (stackFrame s0 144 ∗ MallocngCoreStInflightA inflight γ A brkStart s0.brk liveCost peakCost st ∗
        ((nestedMpl.ρ "__libc" + 48#64) ↦₆₄ 4096#64))
      (fun sf Q => sf.readReg64 .x1 = nestedMpl.ρ "__malloc_context" ∧
        sf.readReg64 .x19 = 0#64 ∧ sf.readReg64 .x20 = Obj.pageOf (nestedMpl.ρ "__malloc_context") ∧
        sf.readReg64 .x21 = 0#64 ∧ sf.readReg64 .x24 = 4096#64 ∧
        sf.sp = s0.sp - 80#64 ∧ sf.spAligned = true ∧
        CalleeSavedPreserved (tierCAllocatorMetaRestored sf s0) s0 ∧
        MallocngProcPreserved s0 sf ∧ sf.mem.perm = s0.mem.perm ∧
        sf.physMemAvail = s0.physMemAvail ∧ sf.brk = s0.brk ∧
        ∃ secret : BitVec 64, Q ⊢
          tierCAllocatorMetaPendingCore γ A st { st.ctx with secret := secret, initDone := 1#32 } ∗
          tierCAllocatorMetaSaved (s0.sp - 80#64) s0 ∗
          stackFrameAt (s0.sp - 80#64) 64 ∗ memRegion (s0.sp - 16#64) 16 ∗
          ((nestedMpl.ρ "__libc" + 48#64) ↦₆₄ 4096#64)) := by
  dsimp only
  let A := mallocngAddrsOfPlacement
    (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
  have hentry := tierCAllocatorVm_meta_uninitialized_entry s0 inflight γ brkStart liveCost peakCost
    st hw hinit hpc hrun hsp hcl
  have hstack : stackFrame s0 144 = stackFrame s0 80 ∗ stackFrameAt (s0.sp - 80#64) 64 := by
    rw [stackFrameAt_eq_memRegion (s0.sp - 80#64) 64 (by decide)]
    simp only [stackFrame]
    rw [memRegion_split (s0.sp - 144#64) 64 80 (by decide)]
    rw [show s0.sp - 144#64 + 64#64 = s0.sp - 80#64 by bv_arith,
      show s0.sp - 80#64 - 64#64 = s0.sp - 144#64 by bv_arith]
    exact sepConj_comm _ _
  apply MultiPlacedLib.seq_codeLoaded (mid := tierCMetaExhaustedPl25.base + 92#64) hcl
  refine SepWP.bind_sepPost hentry
    (F := stackFrameAt (s0.sp - 80#64) 64 ∗ ((nestedMpl.ρ "__libc" + 48#64) ↦₆₄ 4096#64))
    (by rw [hstack]; sep_entail) ?_
  intro sm hpcm hrunm hm
  rcases hm with ⟨hspm, hspam, h20m, hcsm, hprocm, hpermm, hphysm, hbrkm⟩
  apply SepWP.done hpcm hrunm
  intro hclm
  have hwM : MallocngWFInflight inflight (nestedMpl.base 20) brkStart sm.brk liveCost peakCost st := by
    rwa [hbrkm]
  rw [memRegion_cells (s0.sp - 48#64) 6 (by decide)]
  simp only [cells_succ, cells_zero, sepConj_emp]
  simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  apply SepWP.exists_elim; intro v32
  apply SepWP.exists_elim; intro v40
  apply SepWP.exists_elim; intro v48
  apply SepWP.exists_elim; intro v56
  apply SepWP.exists_elim; intro v64
  apply SepWP.exists_elim; intro v72
  have hcall := SepWP.of_sameHooks
    (P := tierCMetaExhaustedPC25.rebase tierCMetaExhaustedPl25.base (fun _ => none))
    (Q := tierCMetaInitPC25.rebase tierCMetaInitPl25.base (fun _ => none))
    (by intro pc; simp only [tierCMetaExhaustedPC25, tierCMetaInitPC25,
      PlacedLib.externAt?_program_rebase_none]) rfl
    ((hclm 25 (by decide)).of_base_code rfl rfl)
    (tierCAllocatorVm_meta_secret_core sm inflight γ brkStart liveCost peakCost st
      v32 v40 v72 hwM hinit hpcm hrunm hspam hclm h20m)
  have hf := heapVecU8_frame hcall (F :=
    tierCAllocatorMetaInitSaved (s0.sp - 80#64) s0 ∗
    ((sm.sp + 48#64) ↦₆₄ v48) ∗ ((sm.sp + 56#64) ↦₆₄ v56) ∗
    ((sm.sp + 64#64) ↦₆₄ v64) ∗ stackFrameAt (s0.sp - 80#64) 64 ∗
    ((nestedMpl.ρ "__libc" + 48#64) ↦₆₄ 4096#64))
  apply MultiPlacedLib.seq_codeLoaded (mid := tierCMetaExhaustedPl25.base + 28#64) hclm
  refine SepWP.seq (SepWP.weaken_pre ?_ hf) ?_
  · simp only [hspm, hbrkm, Nat.reduceMul, Nat.reduceSub]
    have h32 : s0.sp - 80#64 + 32#64 = s0.sp - 48#64 := by bv_arith
    have h40 : s0.sp - 80#64 + 40#64 = s0.sp - 48#64 + 8#64 := by bv_arith
    have h48 : s0.sp - 80#64 + 48#64 = s0.sp - 48#64 + 16#64 := by bv_arith
    have h56 : s0.sp - 80#64 + 56#64 = s0.sp - 48#64 + 24#64 := by bv_arith
    have h64 : s0.sp - 80#64 + 64#64 = s0.sp - 48#64 + 32#64 := by bv_arith
    have h72 : s0.sp - 80#64 + 72#64 = s0.sp - 48#64 + 40#64 := by bv_arith
    simp only [h32, h40, h48, h56, h64, h72]
    sep_entail
  · intro sc Q hpcc hrunc ⟨Qr, hp, heframe⟩
    rcases hp with ⟨hspc, hcsc, hprocc, hpermc, hphysc, hbrkc, secret, her⟩
    have he := Entails.trans heframe (sepConj_mono_left her)
    apply SepWP.weaken_pre he
    apply SepWP.done hpcc hrunc
    intro hclc
    have h20c := hcsc.readReg64_x20.trans h20m
    have hwC : MallocngWFInflight inflight (nestedMpl.base 20) brkStart sc.brk liveCost peakCost st := by
      rwa [hbrkc, hbrkm]
    have hspamC : sc.spAligned = true := by simpa only [State.spAligned, hspc] using hspam
    have hdispatch := SepWP.of_sameHooks
      (P := tierCMetaExhaustedPC25.rebase tierCMetaExhaustedPl25.base (fun _ => none))
      (Q := tierCMetaLazyEntryPC25.rebase tierCMetaLazyEntryPl25.base (fun _ => none))
      (by intro pc; simp only [tierCMetaExhaustedPC25, tierCMetaLazyEntryPC25,
        PlacedLib.externAt?_program_rebase_none]) rfl
      ((hclc 25 (by decide)).of_base_code rfl rfl)
      (tierCAllocatorVm_meta_lazy_entry sc inflight γ brkStart liveCost peakCost st
        secret (sm.readReg64 .x21) (sm.readReg64 .x22) v48 v56 hwC hinit
        hpcc hrunc hspamC hclc h20c)
    have hdispatchF := heapVecU8_frame hdispatch
      (F := tierCAllocatorMetaInitSaved (s0.sp - 80#64) s0 ∗
        ((sm.sp + 64#64) ↦₆₄ v64) ∗ ((sm.sp + 72#64) ↦₆₄ secret) ∗
        stackFrameAt (s0.sp - 80#64) 64)
    refine SepWP.weaken_pre (by simp only [hspc]; sep_entail)
      (SepWP.mono hdispatchF ?_ (by wp_close_oom_default))
    intro sf Qf _ _ ⟨Qs, ⟨hp, hepost⟩, heframef⟩
    rcases hp with ⟨h1f, h19f, h21f, h24f, hspf, hcsf, hprocf, hpermf, hphysf, hbrkf⟩
    have h20f := hcsf.readReg64_x20.trans h20c
    have hcsAll : CalleeSavedPreserved (tierCAllocatorMetaRestored sf s0) s0 := by
      simp [CalleeSavedPreserved, tierCAllocatorMetaRestored, arm64_norm]
      have hmcs := hcsm
      have hccs := hcsc
      have hfcs := hcsf
      rcases hmcs with ⟨_, _, _, _, _, _, a25, a26, a27, a28, _, av⟩
      rcases hccs with ⟨_, _, _, _, _, _, b25, b26, b27, b28, _, bv⟩
      rcases hfcs with ⟨_, _, _, _, _, _, c25, c26, c27, c28, _, cv⟩
      simp only [arm64_norm] at a25 a26 a27 a28 av b25 b26 b27 b28 bv c25 c26 c27 c28 cv
      exact ⟨(c25.trans (b25.trans a25)).symm, (c26.trans (b26.trans a26)).symm,
        (c27.trans (b27.trans a27)).symm, (c28.trans (b28.trans a28)).symm,
        (cv.trans (bv.trans av)).symm⟩
    have hprocAll : MallocngProcPreserved s0 sf := by
      rcases hprocm with ⟨a1, a2, a3, a4, a5, a6, a7⟩
      rcases hprocc with ⟨b1, b2, b3, b4, b5, b6, b7⟩
      rcases hprocf with ⟨c1, c2, c3, c4, c5, c6, c7⟩
      exact ⟨c1.trans (b1.trans a1), c2.trans (b2.trans a2), c3.trans (b3.trans a3),
        c4.trans (b4.trans a4), c5.trans (b5.trans a5), c6.trans (b6.trans a6),
        c7.trans (b7.trans a7)⟩
    have h21c : sc.readReg64 .x21 = s0.readReg64 .x21 := by
      simpa only [arm64_norm] using hcsc.readReg64_x21.trans hcsm.readReg64_x21
    have h22c : sc.readReg64 .x22 = s0.readReg64 .x22 := by
      simpa only [arm64_norm] using hcsc.readReg64_x22.trans hcsm.readReg64_x22
    have h23c : sc.readReg64 .x23 = s0.readReg64 .x23 := by
      simpa only [arm64_norm] using hcsc.readReg64_x23.trans hcsm.readReg64_x23
    have h24c : sc.readReg64 .x24 = s0.readReg64 .x24 := by
      simpa only [arm64_norm] using hcsc.readReg64_x24.trans hcsm.readReg64_x24
    exact ⟨h1f, h19f, h20f, h21f, h24f, hspf.trans (hspc.trans hspm),
      by simpa only [State.spAligned, hspf] using hspamC, hcsAll, hprocAll,
      hpermf.trans (hpermc.trans hpermm), hphysf.trans (hphysc.trans hphysm),
      hbrkf.trans (hbrkc.trans hbrkm), secret, by
        apply Entails.trans heframef
        apply Entails.trans (sepConj_mono_left hepost)
        simp only [tierCAllocatorMetaSaved, tierCAllocatorMetaInitSaved, hspf, hspc, hspm,
          h21c, h22c, h23c, h24c]
        rw [memRegion_cells (s0.sp - 16#64) 2 (by decide)]
        simp only [cells_succ, cells_zero, sepConj_emp]
        simp only [sepExists_sepConj_left, sepExists_sepConj_right]
        apply Entails.sepExists_right v64
        apply Entails.sepExists_right secret
        have h64 : s0.sp - 80#64 + 64#64 = s0.sp - 16#64 := by bv_arith
        have h72 : s0.sp - 80#64 + 72#64 = s0.sp - 16#64 + 8#64 := by bv_arith
        simp only [h64, h72]
        sep_entail⟩

end CaseStudies.AlloyRlp.Proofs
