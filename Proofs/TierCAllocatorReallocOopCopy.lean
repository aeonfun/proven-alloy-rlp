module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorReallocTight

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.TierCRealloc
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 2000000
set_option Elab.async false

/-- Actual out-of-place realloc from its request setup, through the full funded
malloc implementation, exact memcpy and BL into libc_free. Both live tokens,
all old bytes, the newly copied bytes and the same successor environment/root
resources are retained. This cutpoint leaves the real free body as an explicit
remaining obligation; it is not a complete realloc or decoder theorem. -/
theorem realloc_oop_malloc_copy_funded [RlpTierCHeapPlaced]
    (h : HeapContext) (n : TierCFundingProfile) (sInit s0 : State)
    (γ : GhostName) (tp brkStart oldData : BitVec 64) (oldBs : List (BitVec 8))
    (bgt : MallocngBudget) (ivs : List (BitVec 64 × Nat)) (request : Nat)
    (hold : oldBs.length < 2^64) (hreq : request ≤ tierCFundingMaxRequest n)
    (hpc : s0.pc = tierCReallocPl31.base + 608#64) (hrun : s0.status = .Running)
    (hAl : s0.spAligned = true)
    (h19 : s0.readReg64 .x19 = oldData)
    (h21 : s0.readReg64 .x21 = BitVec.ofNat 64 request)
    (h23 : s0.readReg64 .x23 = oldData + BitVec.ofNat 64 oldBs.length)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem)
    (hf : TierCFundingResourcesFit h n sInit)
    (hcost : bgt.peakCost ≤ tierCFundingPeakCost h n) (hcount : bgt.peakCount ≤ tierCFundingPeakCount h n)
    (hcon : physPlusRw s0 = physPlusRw sInit)
    (hcov : HeapRwCover sInit.mem s0.mem ivs)
    (hmap : ∀ a, (s0.mem.perm a).mapped = true → MallocngInIntervals (h.staticIvs ++ ivs) a) :
    SepWP (tierCReallocPC31.rebase tierCReallocPl31.base (fun _ => none)) (nestedMpl.base 24) s0
      (MallocngEnv mallocngIface γ tierCEnframeStoreAddrs tp brkStart bgt ivs s0 ∗ stackFrame s0 704 ∗
        MallocngTightBlock γ oldData oldBs.length 16 ∗ (oldData ↦ₛ oldBs))
      (fun sf Q => sf.sp = s0.sp ∧ MallocngProcPreserved s0 sf ∧
        physPlusRw sf = physPlusRw sInit ∧ tierCFundingStepReserve h n ≤ sf.physMemAvail ∧
        sf.readReg64 .x0 = oldData ∧ sf.readReg64 .lr = tierCReallocPl31.base + 652#64 ∧
        ∃ roots : List (BitVec 64 × Nat), HeapRwCover sInit.mem sf.mem roots ∧
          (∀ a, (sf.mem.perm a).mapped = true → MallocngInIntervals (h.staticIvs ++ roots) a) ∧
        ∃ data : BitVec 64, MallocngBlockWf data request ∧
          CalleeSavedPreserved (s0.writeReg64 .x20 data) sf ∧
          (Q ⊢ ⌜MallocngNoOrphanMappings ivs roots s0.mem sf.mem⌝ ∗
            stackFrame s0 704 ∗ MallocngTightBlock γ oldData oldBs.length 16 ∗ (oldData ↦ₛ oldBs) ∗
            MallocngBlockTokenK γ data request 0 ∗ (data ↦ₛ oldBs.take request) ∗
            memRegion (data + BitVec.ofNat 64 (oldBs.take request).length)
              (request - (oldBs.take request).length) ∗
            MallocngEnv mallocngIface γ tierCEnframeStoreAddrs tp brkStart
              (mallocngAllocBudget true request bgt) roots sf)) := by
  have hreq64 : request < 2^64 := by
    have hb := Nat.le_trans hreq hf.1
    rw [mallocngMaxAllocSize_eq] at hb
    omega
  apply MultiPlacedLib.seq_codeLoaded (mid := tierCReallocPl31.base + 616#64) hcl
  have hMalloc := realloc_oop_malloc_funded h n sInit s0 γ tp brkStart bgt ivs request
    hreq hpc hrun hAl h21 hcl hf hcost hcount hcon hcov hmap
  refine SepWP.weaken_pre (by sep_entail) (heapVecU8_seq_frame hMalloc
    (F := MallocngTightBlock γ oldData oldBs.length 16 ∗ (oldData ↦ₛ oldBs)) ?_)
  rintro sm Qm hpcm hrunm ⟨roots, hspm, hcsm, hprocm, hconm, hresm, hcovm, hmapm, hQm⟩
  apply SepWP.done hpcm hrunm
  intro hclm
  apply SepWP.weaken_pre (sepConj_mono_left hQm)
  simp only [sepExists_sepConj_left, sepConj_assoc]
  apply SepWP.exists_elim
  intro freshBs
  apply SepWP.pure_elim
  rintro ⟨hw, hlen, hno⟩
  have h19m := hcsm.1.trans h19
  have h21m := hcsm.2.2.1.trans h21
  have h23m := hcsm.2.2.2.2.1.trans h23
  have hCopy := realloc_oop_copy sm oldData (sm.readReg64 .x0) oldBs request hold hreq64 hw.1
    hpcm hrunm (by simpa only [State.spAligned, hspm] using hAl) rfl h19m h21m h23m hclm
  refine SepWP.bind_sepPost hCopy
    (F := stackFrame s0 704 ∗ MallocngTightBlock γ oldData oldBs.length 16 ∗
      MallocngBlockTokenK γ (sm.readReg64 .x0) request 0 ∗
      MallocngEnv mallocngIface γ tierCEnframeStoreAddrs tp brkStart
        (mallocngAllocBudget true request bgt) roots sm)
    ?_ ?_
  · have hb := pointsToBytes_entails_memRegion (sm.readReg64 .x0) freshBs
    rw [hlen] at hb
    refine Entails.trans (Q := ((sm.readReg64 .x0) ↦ₛ freshBs) ∗ (oldData ↦ₛ oldBs) ∗
      stackFrame s0 704 ∗ MallocngTightBlock γ oldData oldBs.length 16 ∗
      MallocngBlockTokenK γ (sm.readReg64 .x0) request 0 ∗
      MallocngEnv mallocngIface γ tierCEnframeStoreAddrs tp brkStart
        (mallocngAllocBudget true request bgt) roots sm) ?_ ?_
    · simp only [stackFrame, hspm]
      sep_entail
    · apply Entails.trans (sepConj_mono_left hb)
      sep_entail
  · rintro sf hpcf hrunf ⟨hspf, hpermf, hphysf, hbrkf, hprocf, hcsf, h0f, hlrf⟩
    apply SepWP.done hpcf hrunf
    have hEnv : MallocngEnv mallocngIface γ tierCEnframeStoreAddrs tp brkStart
          (mallocngAllocBudget true request bgt) roots sm =
        MallocngEnv mallocngIface γ tierCEnframeStoreAddrs tp brkStart
          (mallocngAllocBudget true request bgt) roots sf := by
      unfold MallocngEnv
      rw [hbrkf, hprocf.2.2.1, hprocf.2.2.2.1]
    have hCS : CalleeSavedPreserved (s0.writeReg64 .x20 (sm.readReg64 .x0))
        (sm.writeReg64 .x20 (sm.readReg64 .x0)) := by
      simp only [CalleeSavedPreserved, arm64_norm]
      exact ⟨hcsm.1, hcsm.2.2⟩
    refine ⟨hspf.trans hspm, MallocngProcPreserved.trans hprocm hprocf,
      (by unfold physPlusRw; rw [hphysf, rwBytes_congr (congrFun hpermf)]; exact hconm),
      (by simpa only [hphysf] using hresm), h0f, hlrf, roots,
      heapRwCover_of_perm _ _ _ roots hcovm (congrFun hpermf),
      (by simpa only [hpermf] using hmapm), sm.readReg64 .x0, hw,
      CalleeSavedPreserved.trans hCS hcsf, ?_⟩
    apply Entails.pure_right (by simpa only [MallocngNoOrphanMappings, hpermf] using hno)
    rw [hEnv]
    sep_entail

end CaseStudies.AlloyRlp.Proofs.TierCRealloc
