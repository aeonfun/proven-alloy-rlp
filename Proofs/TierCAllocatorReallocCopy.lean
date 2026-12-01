module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorReallocCopyEntry

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.TierCRealloc
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 2000000
set_option Elab.async false

/-- Complete out-of-place copy from malloc's real return through the actual
memcpy body to the real free entry. It copies all min(oldSize,newSize) bytes,
retains the initialized destination prefix and every old byte, and preserves
physical capacity/permissions and the next environment's process fields. -/
theorem realloc_oop_copy [RlpTierCHeapPlaced]
    (s0 : State) (oldData data : BitVec 64) (oldBs : List (BitVec 8)) (request : Nat)
    (hold : oldBs.length < 2^64) (hreq : request < 2^64) (hne : data ≠ 0#64)
    (hpc : s0.pc = tierCReallocPl31.base + 616#64) (hrun : s0.status = .Running)
    (hal : s0.spAligned = true)
    (h0 : s0.readReg64 .x0 = data) (h19 : s0.readReg64 .x19 = oldData)
    (h21 : s0.readReg64 .x21 = BitVec.ofNat 64 request)
    (h23 : s0.readReg64 .x23 = oldData + BitVec.ofNat 64 oldBs.length)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem) :
    SepWP (tierCReallocPC31.rebase tierCReallocPl31.base (fun _ => none)) (nestedMpl.base 24) s0
      (memRegion data request ∗ (oldData ↦ₛ oldBs))
      (sepPost (fun sf =>
        sf.sp = s0.sp ∧ sf.mem.perm = s0.mem.perm ∧ sf.physMemAvail = s0.physMemAvail ∧
        sf.brk = s0.brk ∧ MallocngProcPreserved s0 sf ∧
        CalleeSavedPreserved (s0.writeReg64 .x20 data) sf ∧
        sf.readReg64 .x0 = oldData ∧ sf.readReg64 .lr = tierCReallocPl31.base + 652#64)
        ((data ↦ₛ oldBs.take request) ∗
          memRegion (data + BitVec.ofNat 64 (oldBs.take request).length)
            (request - (oldBs.take request).length) ∗ (oldData ↦ₛ oldBs))) := by
  let copied := oldBs.take request
  let rest := oldBs.drop request
  have hcp : copied.length ≤ request := by simp only [copied, List.length_take]; omega
  have hcopy64 : copied.length < 2^64 := by omega
  have hNewSplit : memRegion data request = memRegion data copied.length ∗
      memRegion (data + BitVec.ofNat 64 copied.length) (request - copied.length) := by
    have hs := memRegion_split data copied.length (request - copied.length) (by omega)
    simpa only [Nat.add_sub_of_le hcp] using hs
  have hOldSplit : (oldData ↦ₛ oldBs) = (oldData ↦ₛ copied) ∗
      ((oldData + BitVec.ofNat 64 copied.length) ↦ₛ rest) := by
    rw [← pointsToBytes_append]
    congr 1
    exact (List.take_append_drop request oldBs).symm
  refine SepWP.bind_sepPost (realloc_copy_enter s0 oldData data oldBs.length request hold hreq hne
    hpc hrun h0 h19 h21 h23) (by simp only [emp_sepConj]; exact Entails.refl _) ?_
  rintro sm hpcm hrunm ⟨hspm, halm, hmemm, hphysm, hbrkm, hprocm, hcsm, h0m, h1m, h2m, hlrm⟩
  have hCall := tierCHeap_memcpy_call
    (tierCReallocPC31.rebase tierCReallocPl31.base (fun _ => none))
    (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _) rfl
    sm data oldData copied hcopy64 hpcm hrunm (halm.trans hal) h0m h1m
    (by simpa only [copied, List.length_take, Nat.min_comm] using h2m)
    (by simpa only [hmemm] using hcl)
  rw [hlrm] at hCall
  refine SepWP.bind_sepPost hCall
    (F := memRegion (data + BitVec.ofNat 64 copied.length) (request - copied.length) ∗
      ((oldData + BitVec.ofNat 64 copied.length) ↦ₛ rest))
    (by simp only [emp_sepConj]; rw [hNewSplit, hOldSplit]; sep_entail) ?_
  rintro sc hpcc hrunc ⟨hvm, h0c, hspc, hcsc, hstdc, hprocc⟩
  have h19c : sc.readReg64 .x19 = oldData := by
    rw [hcsc.1, hcsm.1]
    simpa only [arm64_norm] using h19
  have hTail := realloc_copy_to_free sc oldData hpcc hrunc h19c
  refine SepWP.bind_sepPost hTail
    (F := ((data ↦ₛ copied) ∗ (oldData ↦ₛ copied)) ∗
      memRegion (data + BitVec.ofNat 64 copied.length) (request - copied.length) ∗
      ((oldData + BitVec.ofNat 64 copied.length) ↦ₛ rest))
    (by simp only [emp_sepConj]; sep_entail) ?_
  rintro sf hpcf hrunf ⟨hspf, half, hmemf, hphysf, hbrkf, hprocf, hcsf, h0f, hlrf⟩
  apply SepWP.done hpcf hrunf
  refine ⟨⟨hspf.trans (hspc.trans hspm),
    (congrArg Memory.perm hmemf).trans (hvm.2.1.trans (congrArg Memory.perm hmemm)),
    hphysf.trans (hvm.2.2.2.2.1.trans hphysm), hbrkf.trans (hvm.2.2.1.trans hbrkm),
    MallocngProcPreserved.trans hprocm (MallocngProcPreserved.trans hprocc hprocf),
    CalleeSavedPreserved.trans hcsm (CalleeSavedPreserved.trans hcsc hcsf), h0f, hlrf⟩, ?_⟩
  rw [hOldSplit]
  sep_entail

end CaseStudies.AlloyRlp.Proofs.TierCRealloc
