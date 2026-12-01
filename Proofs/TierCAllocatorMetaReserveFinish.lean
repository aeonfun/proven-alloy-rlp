module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorMetaReserveRebuild

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Complete real promotion and metadata activation from the current concrete
core through the actual caller CBZ, page linking, all stores, saved-register
restoration and RET. Conservation and exact permission updates are proved
from that same call/model; every other allocator resource is retained.
No allocator premise is used. Genuine physical OOM is the original mprotect
outcome and can be discharged by the reviewed reserve during caller assembly. -/
theorem tierCAllocatorVm_meta_reserve_finish [RlpTierCHeapPlaced]
    (s0 saved : State) (inflight : Nat) (γ : GhostName) (brkStart mb : BitVec 64)
    (liveCost peakCost : Nat) (st : MallocngSt)
    (hw : MallocngWFInflight inflight (nestedMpl.base 20) brkStart s0.brk liveCost peakCost st)
    (hinflight : inflight ≤ 7) (hinit : st.ctx.initDone = 1#32)
    (hfree : st.freeMetas = []) (hbump : st.bumpMetas = [])
    (hcount : st.ctx.availMetaAreaCount = 0#64) (hneg : st.ctx.brk = -1#64)
    (hne : mb ≠ 0#64) (hal : 4096 ∣ mb.toNat)
    (hfit : mb.toNat + 4096 * 2 ^ (st.ctx.metaAllocShift.toNat + 1) ≤ 2^48)
    (hdisj : ∀ r ∈ dynamicRootRegions st,
      DisjointRegions r.1 r.2 mb (4096 * 2 ^ (st.ctx.metaAllocShift.toNat + 1)))
    (hpc : s0.pc = tierCMetaReusePl25.base + 548#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem)
    (hx20 : s0.readReg64 .x20 = Obj.pageOf (nestedMpl.ρ "__malloc_context"))
    (hx21 : s0.readReg64 .x21 = (mb + 4096#64))
    (hx24 : s0.readReg64 .x24 = 4096#64) :
    let A := mallocngAddrsOfPlacement
      (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
    let after := tierCAllocatorMetaAfterReserve st mb
    SepWP (tierCMetaReusePC25.rebase tierCMetaReusePl25.base (fun _ => none))
      (saved.readReg64 .lr) s0
      ((mb ↦ₙ List.replicate (4096 * 2 ^ (st.ctx.metaAllocShift.toNat + 1)) 0#8) ∗
        memMapped mb (4096 * 2 ^ (st.ctx.metaAllocShift.toNat + 1)) ∗
        tierCAllocatorMetaReserveCommittedMemory γ A st mb ∗
        stackFrame s0 48 ∗ ((nestedMpl.ρ "__libc" + 48#64) ↦₆₄ 4096#64) ∗
        tierCAllocatorMetaSaved s0.sp saved)
      (fun sf Q => sf.readReg64 .x0 = (mb + 4096#64) + 24#64 ∧
        sf.sp = s0.sp + 80#64 ∧ CalleeSavedPreserved (tierCAllocatorMetaRestored s0 saved) sf ∧
        MallocngProcPreserved s0 sf ∧ sf.brk = s0.brk ∧
        physPlusRw sf = physPlusRw s0 ∧
        sf.mem.perm = (s0.mem.setPermNonFrozen (mb + 4096#64) 4096 Perm.rw).perm ∧
        MallocngMappedDelta 0 0 s0.mem sf.mem ∧
        s0.physMemAvail - 4096 ≤ sf.physMemAvail ∧
        (Q ⊢ tierCAllocatorMetaSaved s0.sp saved ∗
          (((mb + 4096#64) + 24#64) ↦ₛ List.replicate 40 0#8) ∗
          MallocngCoreStInflightA (inflight + 1) γ A brkStart s0.brk liveCost peakCost after ∗
          stackFrame s0 48 ∗ ((nestedMpl.ρ "__libc" + 48#64) ↦₆₄ 4096#64)))
      (fun sf => (tierCAllocatorVmMprotectSpec nestedMpl (mb + 4096#64)
        (List.replicate 4096 0#8) 4096).onOom () s0 sf) := by
  dsimp only
  let A := mallocngAddrsOfPlacement
    (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
  let after := tierCAllocatorMetaAfterReserve st mb
  have havail : st.availMetaPages = [] := by
    rw [hw.guard_avail_wf.2.2.1, hcount]; rfl
  have hlo := (slowPathC_prep_bounds hw hinflight hfree hbump havail).2.1
  have hapNat : (mb + 4096#64).toNat = mb.toNat + 4096 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hapAlign : (mb + 4096#64).toNat % 4096 = 0 := by
    have hm := Nat.mod_eq_zero_of_dvd hal
    rw [hapNat]; omega
  have hapFit : (mb + 4096#64).toNat + 4096 ≤ 2^48 := by rw [hapNat]; omega
  have hwA : MallocngWFInflight inflight A.base brkStart s0.brk liveCost peakCost st := hw
  have hcall := SepWP.of_sameHooks
    (P := tierCMetaReusePC25.rebase tierCMetaReusePl25.base (fun _ => none))
    (Q := tierCVmPC25.rebase tierCVmPl25.base (fun _ => none))
    (by intro pc; simp only [tierCMetaReusePC25, tierCVmPC25,
      PlacedLib.externAt?_program_rebase_none]) rfl
    ((hcl 25 (by decide)).of_base_code rfl rfl)
    (tierCAllocatorVm_meta_mprotect_return s0 (mb + 4096#64)
      (List.replicate 4096 0#8) (by simp) hpc hrun hsp hcl hx21 hx24 (Nat.dvd_of_mod_eq_zero hapAlign) hapFit)
  apply MultiPlacedLib.seq_codeLoaded (mid := tierCMetaReusePl25.base + 564#64) hcl
  refine SepWP.weaken_pre ?_ (heapVecU8_seq_frame hcall
    (F := tierCAllocatorMetaReserveActivationMemory γ A st mb ∗ tierCAllocatorMetaSaved s0.sp saved) ?_)
  · obtain ⟨_, _, _, hpn, _, _, _, hmp⟩ :=
      tierCAllocatorMetaAfterReserve_transition hw hinflight hinit hfree hbump hcount hneg
        mb hne hal hfit hdisj
    let rest := MallocngLiveAuth γ st.liveMap ∗
      (A.ctx ↦ₛ (tierCAllocatorMetaReserveContext st mb).toBytes) ∗
      (A.lock ↦₃₂ 0#32) ∗ (A.replaced ↦₃₂ 0#32) ∗ (A.aaReplaced ↦₃₂ 0#32) ∗
      ((A.libc + 8#64) ↦₆₄ st.auxvPtr) ∗ MallocngAuxvState γ st.auxvPtr st.auxvSnap ∗
      ByteMap st.masterDom (OwnedRwByte st) st.byteVal ∗
      stackFrame s0 48 ∗ ((nestedMpl.ρ "__libc" + 48#64) ↦₆₄ 4096#64) ∗
      tierCAllocatorMetaSaved s0.sp saved
    apply Entails.trans (Q :=
      ((mb ↦ₙ List.replicate (4096 * 2 ^ (st.ctx.metaAllocShift.toNat + 1)) 0#8) ∗
        ProtNoneByteMap st.masterDom (OwnedProtNoneByte st) st.byteVal) ∗
      (memMapped mb (4096 * 2 ^ (st.ctx.metaAllocShift.toNat + 1)) ∗
        MappedSet st.masterDom (OwnedMappedByte st)) ∗ rest)
    · simp only [tierCAllocatorMetaReserveCommittedMemory, rest, A]
      exact Entails.of_eq (by ac_rfl)
    · rw [hpn, hmp]
      simp only [tierCAllocatorMetaReserveActivationMemory, rest]
      exact Entails.of_eq (by ac_rfl)
  · intro sm Q hpcm hrunm hpost
    change sm.pc = tierCMetaReusePl25.base + 564#64 at hpcm
    rcases hpost with ⟨hspm, hcsm, hent⟩
    apply SepWP.done hpcm hrunm
    intro hclm
    apply SepWP.weaken_pre (sepConj_mono_left hent)
    simp only [tierCAllocatorVmMprotectSpec, sepConj_assoc]
    apply SepWP.pure_elim
    rintro ⟨hprocm, hbrkm, hx0m, hdelta, hpermm, hphysm, hconservem⟩
    have hx0 : sm.readReg64 (.gpr 0#5) = 0#64 := hx0m
    have h20m : sm.readReg64 .x20 = Obj.pageOf (nestedMpl.ρ "__malloc_context") :=
      hcsm.2.1.trans hx20
    have h21m : sm.readReg64 .x21 = (mb + 4096#64) := hcsm.2.2.1.trans hx21
    have hspAligned : sm.spAligned = true := by simpa only [State.spAligned, hspm] using hsp
    have hwM : MallocngWFInflight inflight (nestedMpl.base 20) brkStart sm.brk liveCost peakCost st := by
      rwa [hbrkm]
    have hcsPrefix : CalleeSavedPreserved (tierCAllocatorMetaRestored s0 saved)
        (tierCAllocatorMetaRestored sm saved) := by
      simpa [tierCAllocatorMetaRestored, CalleeSavedPreserved, arm64_norm] using
        (show sm.readReg64 .x25 = s0.readReg64 .x25 ∧
          sm.readReg64 .x26 = s0.readReg64 .x26 ∧ sm.readReg64 .x27 = s0.readReg64 .x27 ∧
          sm.readReg64 .x28 = s0.readReg64 .x28 ∧ calleeSavedVRegs sm = calleeSavedVRegs s0 from
          hcsm.2.2.2.2.2.2.1 |> fun h25 =>
            ⟨h25, hcsm.2.2.2.2.2.2.2.1, hcsm.2.2.2.2.2.2.2.2.1,
              hcsm.2.2.2.2.2.2.2.2.2.1, hcsm.2.2.2.2.2.2.2.2.2.2.2⟩)
    wp_step
    have hrebuild := SepWP.of_sameHooks
      (s := sm.setPC (tierCMetaReusePl25.base + 672#64))
      (P := tierCMetaReusePC25.rebase tierCMetaReusePl25.base (fun _ => none))
      (Q := tierCMetaActPC25.rebase tierCMetaActPl25.base (fun _ => none))
      (by intro pc; simp only [tierCMetaReusePC25, tierCMetaActPC25,
        PlacedLib.externAt?_program_rebase_none]) rfl
      ((hclm 25 (by decide)).of_base_code rfl rfl)
      (tierCAllocatorVm_meta_reserve_rebuild (sm.setPC (tierCMetaReusePl25.base + 672#64)) saved
        inflight γ brkStart mb liveCost peakCost st hwM hinflight hinit hfree hbump hcount hneg
        hne hal hfit hdisj
        (by simp only [arm64_norm]; rfl) (by simpa only [arm64_norm] using hrunm)
        hspAligned hclm h20m h21m)
    have hf := heapVecU8_frame hrebuild
      (F := stackFrame s0 48 ∗ ((nestedMpl.ρ "__libc" + 48#64) ↦₆₄ 4096#64))
    refine SepWP.weaken_pre ?_ (SepWP.mono hf ?_ (by wp_close_oom_default))
    · simp only [arm64_norm, hspm, hbrkm]
      sep_entail
    · intro sf Qf hpcf hrunf hf
      rcases hf with ⟨Qr, ⟨⟨h0f, hspf, hcsf, hprocf, hpermf, hphysf, hbrkf⟩, her⟩, heframe⟩
      have hconserve : physPlusRw sf = physPlusRw sm := by
        unfold physPlusRw
        rw [hphysf, rwBytes_congr (congrFun hpermf)]
        rfl
      have hdeltaFinal : MallocngMappedDelta 0 0 s0.mem sf.mem := by
        obtain ⟨delta, hl, hs, hc⟩ := hdelta
        refine ⟨delta, hl, hs, fun a ha => hc a ?_⟩
        simpa only [hpermf, arm64_norm] using ha
      refine ⟨h0f, hspf.trans (by simp only [arm64_norm, hspm]),
        CalleeSavedPreserved.trans hcsPrefix hcsf,
        MallocngProcPreserved.trans hprocm hprocf, hbrkf.trans hbrkm,
        hconserve.trans hconservem, hpermf.trans hpermm, hdeltaFinal,
        (by
          have hpf : sf.physMemAvail = sm.physMemAvail := hphysf
          rw [hpf, hphysm]
          omega), ?_⟩
      apply Entails.trans heframe
      apply Entails.trans (sepConj_mono_left her)
      simp only [arm64_norm, hspm, hbrkm]
      sep_entail

end CaseStudies.AlloyRlp.Proofs
