module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorReallocMalloc
public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorReallocSmall

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.TierCRealloc
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 2000000
set_option Elab.async false

@[simp, arm64_norm, wp_norm] theorem realloc_malloc_target [RlpTierCHeapPlaced] :
    tierCReallocPl31.base + 612#64 +
      (tierCReallocPl31.ρ "__libc_malloc_impl" - tierCReallocPl31.base - 612#64) = nestedMpl.base 27 := by
  have hl : lookupBlockSym "__libc_malloc_impl" alloyRlpTierCHeapMultiLib.blocks = some (27, 0) := by decide
  have he : tierCReallocPl31.ρ "__libc_malloc_impl" = nestedMpl.base 27 := by
    simp [tierCReallocPl31, MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, hl]
  rw [he]
  bv_omega

/-- The actual out-of-place request setup and BL target. All caller resources
remain framed, and no allocator behavior is assumed by this instruction proof. -/
theorem realloc_oop_enter [RlpTierCHeapPlaced] (s0 : State) (request : Nat)
    (hpc : s0.pc = tierCReallocPl31.base + 608#64) (hrun : s0.status = .Running)
    (h21 : s0.readReg64 .x21 = BitVec.ofNat 64 request) :
    SepWP (tierCReallocPC31.rebase tierCReallocPl31.base (fun _ => none)) (nestedMpl.base 27) s0 emp
      (sepPost (fun sf =>
        sf.sp = s0.sp ∧ sf.spAligned = s0.spAligned ∧ sf.mem = s0.mem ∧
        sf.physMemAvail = s0.physMemAvail ∧ sf.brk = s0.brk ∧
        MallocngProcPreserved s0 sf ∧ CalleeSavedPreserved s0 sf ∧
        sf.readReg64 .x0 = BitVec.ofNat 64 request ∧
        sf.readReg64 .lr = tierCReallocPl31.base + 616#64) emp) := by
  simp only [Reg.x21] at h21
  unfold MallocngProcPreserved CalleeSavedPreserved
  wp_steps
  wp_done

/-- Actual realloc out-of-place malloc, with the complete implementation body
executed directly from reviewed caller resources. The old token and bytes are
an arbitrary separating frame, and the new initialized bytes/K0 token, exact
successor environment/roots, physical conservation and remaining reserve are
retained for the subsequent real memcpy and free. -/
theorem realloc_oop_malloc_funded [RlpTierCHeapPlaced]
    (h : HeapContext) (n : TierCFundingProfile) (sInit s0 : State)
    (γ : GhostName) (tp brkStart : BitVec 64)
    (bgt : MallocngBudget) (ivs : List (BitVec 64 × Nat)) (request : Nat)
    (hreq : request ≤ tierCFundingMaxRequest n)
    (hpc : s0.pc = tierCReallocPl31.base + 608#64) (hrun : s0.status = .Running)
    (hAl : s0.spAligned = true)
    (h21 : s0.readReg64 .x21 = BitVec.ofNat 64 request)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem)
    (hf : TierCFundingResourcesFit h n sInit)
    (hcost : bgt.peakCost ≤ tierCFundingPeakCost h n) (hcount : bgt.peakCount ≤ tierCFundingPeakCount h n)
    (hcon : physPlusRw s0 = physPlusRw sInit)
    (hcov : HeapRwCover sInit.mem s0.mem ivs)
    (hmap : ∀ a, (s0.mem.perm a).mapped = true → MallocngInIntervals (h.staticIvs ++ ivs) a) :
    SepWP (tierCReallocPC31.rebase tierCReallocPl31.base (fun _ => none))
      (tierCReallocPl31.base + 616#64) s0
      (MallocngEnv mallocngIface γ tierCEnframeStoreAddrs tp brkStart bgt ivs s0 ∗ stackFrame s0 704)
      (fun sf Q => ∃ roots : List (BitVec 64 × Nat), sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧
        MallocngProcPreserved s0 sf ∧ physPlusRw sf = physPlusRw sInit ∧
        tierCFundingStepReserve h n ≤ sf.physMemAvail ∧
        HeapRwCover sInit.mem sf.mem roots ∧
        (∀ a, (sf.mem.perm a).mapped = true → MallocngInIntervals (h.staticIvs ++ roots) a) ∧
        (Q ⊢ ∃∗ bs : List (BitVec 8),
          ⌜MallocngBlockWf (sf.readReg64 .x0) request ∧ bs.length = request ∧
            MallocngNoOrphanMappings ivs roots s0.mem sf.mem⌝ ∗
          stackFrame s0 704 ∗ MallocngBlockTokenK γ (sf.readReg64 .x0) request 0 ∗
          ((sf.readReg64 .x0) ↦ₛ bs) ∗
          MallocngEnv mallocngIface γ tierCEnframeStoreAddrs tp brkStart
            (mallocngAllocBudget true request bgt) roots sf)) := by
  have hreq64 : request < 2^64 := by
    have hMax := Nat.le_trans hreq hf.1
    rw [mallocngMaxAllocSize_eq] at hMax
    omega
  refine SepWP.bind_sepPost (realloc_oop_enter s0 request hpc hrun h21)
    (by simp only [emp_sepConj]; exact Entails.refl _) ?_
  rintro sm hpcm hrunm ⟨hspm, halm, hmem, hphys, hbrk, hproc, hcsm, h0m, hlrm⟩
  have hEnv : MallocngEnv mallocngIface γ tierCEnframeStoreAddrs tp brkStart bgt ivs s0 =
      MallocngEnv mallocngIface γ tierCEnframeStoreAddrs tp brkStart bgt ivs sm := by
    unfold MallocngEnv
    rw [hbrk, hproc.2.2.1, hproc.2.2.2.1]
  have hRun := tierCAllocatorVm_malloc_impl_funded_tight
    (tierCReallocPC31.rebase tierCReallocPl31.base (fun _ => none))
    (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _) rfl
    h n sInit sm γ tp brkStart bgt ivs request hreq
    (by rw [h0m, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hreq64])
    hpcm hrunm (halm.trans hAl) (by simpa only [hmem] using hcl) hf hcost hcount
    (by simpa only [physPlusRw, hphys, hmem] using hcon)
    (by simpa only [hmem] using hcov) (by simpa only [hmem] using hmap)
  rw [hlrm] at hRun
  refine SepWP.mono (SepWP.weaken_pre ?_ hRun) ?_
  · simp only [hEnv, stackFrame, hspm, emp_sepConj]
    exact Entails.refl _
  · rintro sf Q _ _ ⟨roots, hsp, hcs, hpr, hph, hreserve, hcv, hmp, hQ⟩
    refine ⟨roots, hsp.trans hspm, CalleeSavedPreserved.trans hcsm hcs,
      MallocngProcPreserved.trans hproc hpr, hph, hreserve, hcv, hmp, ?_⟩
    simpa only [stackFrame, hspm, MallocngNoOrphanMappings, hmem] using hQ

end CaseStudies.AlloyRlp.Proofs.TierCRealloc
