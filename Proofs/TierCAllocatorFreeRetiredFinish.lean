module
public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorFreeRetiredSetup

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.TierCFree
open Arm64 Arm64.Obj ProofLib
open VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs
arm64_proof_prelude
set_option maxHeartbeats 2000000
set_option Elab.async false

/-- Original nonzero retirement continuation through TLS lookup, stock
munmap, errno restoration and complete libc_free return. The exact unmap
permissions and actual physical refund survive the final stores and RET. -/
theorem free_retired_finish [RlpTierCHeapPlaced]
    (s0 s : State) (w5 addr len : BitVec 64) (errno : BitVec 32) (Rest : SepProp)
    (hlen : len ≠ 0#64) (halAddr : 4096 ∣ addr.toNat) (halLen : 4096 ∣ len.toNat)
    (hfit : addr.toNat + len.toNat ≤ 2^48)
    (hpc : s.pc = tierCFreePl24.base + 724#64) (hrun : s.status = .Running)
    (hsp : s.sp = s0.sp - 48#64) (hal : s.spAligned = true) (hal0 : s0.spAligned = true)
    (h19 : s.readReg64 .x19 = len) (h20 : s.readReg64 .x20 = addr)
    (hcs : CalleeSaved22_28 s0 s)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s.mem) :
    SepWP (tierCFreePC24.rebase tierCFreePl24.base (fun _ => none)) (s0.readReg64 .lr) s
      (((s.tpidrEl0 - 0xa4#64) ↦₃₂ errno) ∗ Rest ∗
        memRegion addr len.toNat ∗ memMapped addr len.toNat ∗
        stackFrameAt (s0.sp - 48#64) 224 ∗ LibcFreeSpillSlots s0.sp s0 w5)
      (fun sf Q => sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧
        MallocngProcPreserved s sf ∧ sf.brk = s.brk ∧
        sf.mem.perm = (s.mem.unmapNonFrozen addr len.toNat).perm ∧
        sf.physMemAvail = s.physMemAvail + s.mem.countRw addr len.toNat ∧
        (∀ a, (a - addr).toNat < len.toNat → sf.mem.perm a = none) ∧
        physPlusRw sf = physPlusRw s ∧
        (Q ⊢ ((s.tpidrEl0 - 0xa4#64) ↦₃₂ errno) ∗ Rest ∗ stackFrame s0 272)) := by
  have hPA : pageAlignUp len.toNat = len.toNat := pageAlignUp_of_dvd_4096 halLen
  have hpos : 0 < len.toNat := by bv_omega
  refine SepWP.weaken_pre (by sep_entail)
    (SepWP.seq (heapVecU8_frame
      (free_retired_setup s addr len errno hlen hpc hrun hal h19 h20 hcl)
      (F := Rest ∗ memRegion addr len.toNat ∗ memMapped addr len.toNat ∗
        stackFrameAt (s0.sp - 48#64) 224 ∗ LibcFreeSpillSlots s0.sp s0 w5)) ?_)
  rintro sm Qm hpcm hrunm ⟨Qe, ⟨he, hQe⟩, hQm⟩
  rcases he with ⟨hspm, hcsm, hprocm, hbrkm, hmemm, hphysm, h0m, h1m, h19m, h21m⟩
  apply SepWP.weaken_pre (Entails.trans hQm (sepConj_mono_left hQe))
  have hclm : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl sm.mem := by rw [hmemm]; exact hcl
  have halm : sm.spAligned = true := by simpa only [State.spAligned, hspm] using hal
  have hStack : stackFrameAt (s0.sp - 48#64) 224 =
      stackFrame sm 64 ∗ stackFrameAt (s0.sp - 48#64 - 64#64) 160 := by
    rw [stackFrameAt_224_split_64, stackFrame, hspm, hsp,
      stackFrameAt_eq_memRegion (s0.sp - 48#64) 64]
  have hCall := free_munmap_call sm addr len.toNat hpos halAddr
    (by rwa [hPA]) hpcm hrunm halm h0m (by rw [h1m]) hclm
  rw [hPA] at hCall
  refine SepWP.weaken_pre ?_ (SepWP.seq (heapVecU8_frame hCall
    (F := ((s.tpidrEl0 - 0xa4#64) ↦₃₂ errno) ∗ Rest ∗
      stackFrameAt (s0.sp - 48#64 - 64#64) 160 ∗ LibcFreeSpillSlots s0.sp s0 w5)) ?_)
  · rw [hStack]; sep_entail
  · rintro sn Qn hpcn hrunn ⟨Qb, hn, hQn⟩
    rcases hn with ⟨hspn, hcsn, hprocn, hbrkn, h0n, hpermn, hphysn, hfreen, hconn, hQb⟩
    apply SepWP.weaken_pre (Entails.trans hQn (sepConj_mono_left hQb))
    have hcsn22 := calleeSaved22_28_trans (calleeSaved22_28_trans hcs hcsm)
      (free_calleeSaved22_of_preserved hcsn)
    have hTail := free_retired_return s0 sn w5 (s.tpidrEl0 - 0xa4#64) errno errno Rest
      hpcn hrunn (hspn.trans (hspm.trans hsp))
      (by simpa only [State.spAligned, hspn] using halm) hal0
      (by simpa only [State.readReg32, hcsn.1] using h19m)
      (hcsn.2.2.1.trans h21m) hcsn22
    refine SepWP.weaken_pre ?_ (SepWP.mono hTail ?_)
    · apply Entails.trans (Q :=
        (stackFrame sm 64 ∗ stackFrameAt (s0.sp - 48#64 - 64#64) 160) ∗
          ((s.tpidrEl0 - 0xa4#64) ↦₃₂ errno) ∗ Rest ∗ LibcFreeSpillSlots s0.sp s0 w5)
        (by sep_entail)
      rw [← hStack]
      sep_entail
    · rintro sf Q _ _ ⟨hspf, hcsf, hphysf, hpermf, hbrkf, hprocf, hQ⟩
      refine ⟨hspf, hcsf, MallocngProcPreserved.trans hprocm
        (MallocngProcPreserved.trans hprocn hprocf), hbrkf.trans (hbrkn.trans hbrkm),
        ?_, ?_, ?_, ?_, hQ⟩
      · rw [hpermf, hpermn, hmemm]
      · rw [hphysf, hphysn, hphysm, hmemm]
      · intro a ha; rw [hpermf]; exact hfreen a ha
      · unfold physPlusRw
        rw [hphysf, rwBytes_congr (congrFun hpermf)]
        change physPlusRw sn = physPlusRw s
        rw [hconn]
        unfold physPlusRw
        rw [hphysm, hmemm]

end CaseStudies.AlloyRlp.Proofs.TierCFree
