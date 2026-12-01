module
public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorReallocReadComplete

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.TierCRealloc
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs
arm64_proof_prelude
set_option maxHeartbeats 2000000
set_option Elab.async false

/-- Complete actual stock nonnull realloc from owned initialized tight16
resources. The live model, slot, bytes and every internal branch follow from
ownership; the reviewed resources fund all actual allocation and MAYMOVE
calls. Every return has exact initialized ownership, ABI/full800scratch,
current root-indexed heap/coverage and physical conservation/reserve.
There is no allocator, independent model, or allocation-success premise. -/
theorem realloc_owned_funded [RlpTierCHeapPlaced]
    (h : HeapContext) (n : TierCFundingProfile) (sInit s0 : State)
    (γ : GhostName) (tp brkStart oldData : BitVec 64)
    (oldSz : Nat) (origBs : List (BitVec 8))
    (hWf : (MallocngTightInitBlock γ 16).pureWf oldData (oldSz, origBs))
    (bgt : MallocngBudget) (ivs : List (BitVec 64 × Nat)) (request : Nat)
    (hreq : request ≤ tierCFundingMaxRequest n)
    (hpc : s0.pc = tierCReallocPl31.base) (hrun : s0.status = .Running)
    (hAl : s0.spAligned = true)
    (h0 : s0.readReg64 .x0 = oldData) (h1 : s0.readReg64 .x1 = BitVec.ofNat 64 request)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem)
    (hf : TierCFundingResourcesFit h n sInit)
    (hcost : bgt.peakCost ≤ tierCFundingPeakCost h n) (hcount : bgt.peakCount ≤ tierCFundingPeakCount h n)
    (hcon : physPlusRw s0 = physPlusRw sInit)
    (hcov : HeapRwCover sInit.mem s0.mem ivs)
    (hmap : ∀ a, (s0.mem.perm a).mapped = true → MallocngInIntervals (h.staticIvs ++ ivs) a) :
    SepWP (tierCReallocPC31.rebase tierCReallocPl31.base (fun _ => none)) (s0.readReg64 .lr) s0
      (MallocngEnv mallocngIface γ tierCEnframeStoreAddrs tp brkStart bgt ivs s0 ∗
        (MallocngTightInitBlock γ 16).interp oldData (oldSz, origBs) ∗ stackFrame s0 800)
      (fun sf Q => sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧
        MallocngProcPreserved s0 sf ∧ physPlusRw sf = physPlusRw sInit ∧
        tierCFundingStepReserve h n ≤ sf.physMemAvail ∧
        ∃ roots : List (BitVec 64 × Nat), HeapRwCover sInit.mem sf.mem roots ∧
          (∀ a, (sf.mem.perm a).mapped = true → MallocngInIntervals (h.staticIvs ++ roots) a) ∧
        ∃ data : BitVec 64, MallocngBlockWf data request ∧
          sf.readReg64 .x0 = data ∧
          (Q ⊢ ⌜MallocngNoOrphanMappings ivs roots s0.mem sf.mem⌝ ∗
            stackFrame s0 800 ∗
            MallocngEnv mallocngIface γ tierCEnframeStoreAddrs tp brkStart
              (mallocngReallocBudget true (some (oldSz, origBs)) request bgt) roots sf ∗
            ⌜(MallocngTightInitBlock γ 16).pureWf data (request, origBs.take request)⌝ ∗
            (MallocngTightInitBlock γ 16).interp data (request, origBs.take request))) := by
  have hMax : request ≤ MallocngMaxAllocSize := by
    have hb := Nat.le_trans hreq hf.1
    rwa [mallocngMaxAllocSize_eq] at hb
  have hreq64 : request < 2^64 := by unfold MallocngMaxAllocSize at hMax; omega
  have hEnter := realloc_enter s0 oldData (BitVec.ofNat 64 request) hWf.1 hWf.2.1
    (by simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hreq64] using hMax) hpc hrun hAl h0 h1
  refine SepWP.weaken_pre (by sep_entail)
    (SepWP.seq_multiCodeLoaded (mid := tierCReallocPl31.base + 60#64) hcl
      (SepWP.seq (heapVecU8_frame hEnter (F :=
        MallocngEnv mallocngIface γ tierCEnframeStoreAddrs tp brkStart bgt ivs s0 ∗
          (MallocngTightInitBlock γ 16).interp oldData (oldSz, origBs))) ?_))
  rintro sm Qm hpcm hrunm ⟨Qe, ⟨he, hQe⟩, hQm⟩
  rcases he with ⟨hspm, halm, hpermm, hphysm, hbrkm, hprocm, hcsm, h19m, h21m⟩
  apply SepWP.done hpcm hrunm
  intro hclm
  apply SepWP.weaken_pre (Entails.trans hQm (sepConj_mono_left hQe))
  have hEnv : MallocngEnv mallocngIface γ tierCEnframeStoreAddrs tp brkStart bgt ivs s0 =
      MallocngEnv mallocngIface γ tierCEnframeStoreAddrs tp brkStart bgt ivs sm := by
    unfold MallocngEnv
    rw [hbrkm, hprocm.2.2.1, hprocm.2.2.2.1]
  have hRead := realloc_owned_read γ tp brkStart bgt ivs sm oldData (BitVec.ofNat 64 request)
    oldSz origBs hWf hpcm hrunm h19m h21m
  refine SepWP.weaken_pre ?_ (SepWP.seq (heapVecU8_frame hRead
    (F := ReallocSavedLo s0 (s0.sp - 80#64) ∗ ReallocSavedHi s0 (s0.sp - 80#64) ∗
      stackFrameAt (s0.sp - 80#64) 720)) ?_)
  · rw [hEnv]; sep_entail
  · rintro sr Qr hpcr hrunr ⟨Qb, hb, hQr⟩
    rcases hb with ⟨hPres, hTpm, hBrksm, st, g, idx, oldEff, tailBs,
      hg, ⟨hi, hSlot⟩, hF, hOv, hTail, hRegs, hQb⟩
    rcases hPres with ⟨hphysr, hmemr, hbrkr, hprocr, hspr, halr, h25r, h26r, h27r, h28r, hVr⟩
    have hRun := realloc_from_read h n sInit s0 sr γ tp brkStart oldData oldSz origBs tailBs
      hWf.2.2.2 hTail bgt ivs st request (by have hh := hF.p_add_n_48; omega) hreq
      hpcr hrunr (halr.trans halm) (hspr.trans hspm) (of_decide_eq_true hAl)
      ⟨h27r.trans hcsm.1, h28r.trans hcsm.2.1, hVr.trans hcsm.2.2⟩
      (hphysr.trans hphysm) ((congrArg Memory.perm hmemr).trans hpermm) (hbrkr.trans hbrkm)
      (MallocngProcPreserved.trans hprocm hprocr)
      (hprocm.2.2.1.symm.trans hTpm) (hprocm.2.2.2.1.symm.trans hBrksm)
      g hg idx hi oldEff hSlot hF hRegs (by rw [hmemr]; exact hclm)
      hf hcost hcount hcon hcov hmap
    apply SepWP.weaken_pre (Entails.trans hQr (sepConj_mono_left hQb))
    apply SepWP.weaken_pre ?_ hRun
    rw [hbrkm]
    sep_entail

end CaseStudies.AlloyRlp.Proofs.TierCRealloc
