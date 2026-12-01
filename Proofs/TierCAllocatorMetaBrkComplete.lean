module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorMetaBrkCommit

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Restoring the same saved metadata registers preserves the remaining ABI
relation between a caller and its concrete continuation. -/
theorem tierCAllocatorMetaRestored_preserved {s0 sm saved : State}
    (hc : CalleeSavedPreserved s0 sm) :
    CalleeSavedPreserved (tierCAllocatorMetaRestored s0 saved)
      (tierCAllocatorMetaRestored sm saved) := by
  rcases hc with ⟨_, _, _, _, _, _, h25, h26, h27, h28, _, hv⟩
  simp [tierCAllocatorMetaRestored, CalleeSavedPreserved, arm64_norm, h25, h26, h27, h28, hv]

/-- Successful real brk result through original context commit, metadata
activation/link/header/slot writes, saved-register restoration and RET. The
old core and actual new zero page rebuild the full successor core at the new
break; unrelated live/auxv/protected/mapped resources remain owned. This is
an internal conditional path whose fit/disjointness come from the actual SVC. -/
theorem tierCAllocatorVm_meta_brk_complete [RlpTierCHeapPlaced]
    (s0 saved : State) (inflight : Nat) (γ : GhostName) (brkStart brk : BitVec 64)
    (liveCost peakCost : Nat) (st : MallocngSt)
    (hw : MallocngWFInflight inflight (nestedMpl.base 20) brkStart brk liveCost peakCost st)
    (hinflight : inflight ≤ 7) (hinit : st.ctx.initDone = 1#32)
    (hfree : st.freeMetas = []) (hbump : st.bumpMetas = [])
    (hneg : st.ctx.brk ≠ -1#64) (hfit : (brk + 4096#64).toNat ≤ 2^48)
    (hdisj : ∀ r ∈ dynamicRootRegions st, DisjointRegions r.1 r.2 brk 4096)
    (hbrk : s0.brk = brk + 4096#64)
    (hpc : s0.pc = tierCMetaNextPl25.base + 296#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem)
    (hx0 : s0.readReg64 .x0 = brk + 4096#64)
    (hx22 : s0.readReg64 .x22 = brk + 4096#64)
    (hx20 : s0.readReg64 .x20 = Obj.pageOf (nestedMpl.ρ "__malloc_context"))
    (hx21 : s0.readReg64 .x21 = brk) (hx24 : s0.readReg64 .x24 = 4096#64) :
    let A := mallocngAddrsOfPlacement
      (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
    SepWP (tierCMetaNextPC25.rebase tierCMetaNextPl25.base (fun _ => none))
      (saved.readReg64 .lr) s0
      (MallocngCoreStInflightA inflight γ A brkStart brk liveCost peakCost st ∗
        (brk ↦ₛ List.replicate 4096 0#8) ∗ tierCAllocatorMetaSaved s0.sp saved ∗
        stackFrame s0 48 ∗ ((nestedMpl.ρ "__libc" + 48#64) ↦₆₄ 4096#64))
      (sepPost (fun sf => sf.readReg64 .x0 = brk + 24#64 ∧
        sf.sp = s0.sp + 80#64 ∧ CalleeSavedPreserved (tierCAllocatorMetaRestored s0 saved) sf ∧
        MallocngProcPreserved s0 sf ∧ sf.mem.perm = s0.mem.perm ∧
        sf.physMemAvail = s0.physMemAvail ∧ sf.brk = s0.brk)
        (tierCAllocatorMetaSaved s0.sp saved ∗ ((brk + 24#64) ↦ₛ List.replicate 40 0#8) ∗
          MallocngCoreStInflightA (inflight + 1) γ A brkStart s0.brk liveCost peakCost
            (tierCAllocatorMetaAfterBrk st brk) ∗
          stackFrame s0 48 ∗ ((nestedMpl.ρ "__libc" + 48#64) ↦₆₄ 4096#64))) := by
  dsimp only
  have hcommit := tierCAllocatorVm_meta_brk_commit_core s0 inflight γ brkStart brk
    liveCost peakCost st hw hinit hneg hpc hrun hcl hx0 hx22 hx20 hx24
  apply MultiPlacedLib.seq_codeLoaded (mid := tierCMetaNextPl25.base + 672#64) hcl
  apply heapVecU8_seq_frame hcommit (F := (brk ↦ₛ List.replicate 4096 0#8) ∗
    tierCAllocatorMetaSaved s0.sp saved ∗ stackFrame s0 48 ∗
    ((nestedMpl.ρ "__libc" + 48#64) ↦₆₄ 4096#64))
  intro sm Q hpcm hrunm ⟨⟨h1m, h0m, h22m, hspm, hcsm, hprocm, hpermm, hphysm, hbrkm⟩, he⟩
  apply SepWP.weaken_pre (sepConj_mono_left he)
  apply SepWP.done hpcm hrunm
  intro hclm
  have h20m : sm.readReg64 .x20 = Obj.pageOf (nestedMpl.ρ "__malloc_context") :=
    hcsm.2.1.trans hx20
  have h21m : sm.readReg64 .x21 = brk := hcsm.2.2.1.trans hx21
  have hspa : sm.spAligned = true := by simpa only [State.spAligned, hspm] using hsp
  have hrebuild := SepWP.of_sameHooks
    (P := tierCMetaNextPC25.rebase tierCMetaNextPl25.base (fun _ => none))
    (Q := tierCMetaActPC25.rebase tierCMetaActPl25.base (fun _ => none))
    (by intro pc; simp only [tierCMetaNextPC25, tierCMetaActPC25,
      PlacedLib.externAt?_program_rebase_none]) rfl
    ((hclm 25 (by decide)).of_base_code rfl rfl)
    (tierCAllocatorVm_meta_brk_rebuild sm saved inflight γ brkStart brk liveCost peakCost st
      hw hinflight hinit hfree hbump hneg hfit hdisj (hbrkm.trans hbrk)
      hpcm hrunm hspa hclm h20m h21m)
  have hf := heapVecU8_frame hrebuild (F := stackFrame s0 48 ∗
    ((nestedMpl.ρ "__libc" + 48#64) ↦₆₄ 4096#64))
  refine SepWP.weaken_pre ?_ (SepWP.mono hf ?_ (by wp_close_oom_default))
  · rw [hspm]
    sep_entail
  · intro sf Qf _ _ ⟨Qr, ⟨⟨h0f, hspf, hcsf, hprocf, hpermf, hphysf, hbrkf⟩, her⟩, heframe⟩
    refine ⟨⟨h0f, hspf.trans (congrArg (· + 80#64) hspm),
      CalleeSavedPreserved.trans (tierCAllocatorMetaRestored_preserved hcsm) hcsf,
      MallocngProcPreserved.trans hprocm hprocf, hpermf.trans hpermm,
      hphysf.trans hphysm, hbrkf.trans hbrkm⟩, ?_⟩
    apply Entails.trans heframe
    apply Entails.trans (sepConj_mono_left her)
    simp only [hspm, hbrkm]
    sep_entail

end CaseStudies.AlloyRlp.Proofs
