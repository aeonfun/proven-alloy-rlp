module
public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorReallocMremapHeap
public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorReallocMremapFunding

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.TierCRealloc
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs
arm64_proof_prelude
set_option maxHeartbeats 2000000
set_option Elab.async false

/-- The actual mremap BL, full funded stock wrapper/syscall/errno return,
and original branch back to the realloc result join. The concrete outcome
post and every callee-saved register survive the branch, as does code loading. -/
theorem realloc_mremap_invoke [RlpTierCHeapPlaced]
    (s0 : State) (addr : BitVec 64) (errno : BitVec 32) (bs : List (BitVec 8))
    (oldLen newLen : Nat)
    (hbs : bs.length = oldLen) (hpos : 0 < oldLen) (halOld : 4096 ∣ oldLen)
    (halAddr : 4096 ∣ addr.toNat) (hfit : addr.toNat + oldLen ≤ 2^48)
    (hnew : 0 < newLen) (hfund : pageAlignUp newLen ≤ s0.physMemAvail + oldLen)
    (hpc : s0.pc = tierCReallocPl31.base + 988#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (h0 : s0.readReg64 .x0 = addr) (h1 : (s0.readReg64 .x1).toNat = oldLen)
    (h2 : (s0.readReg64 .x2).toNat = newLen) (h3 : s0.readReg32 .x3 = 1#32)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem) :
    SepWP (tierCReallocPC31.rebase tierCReallocPl31.base (fun _ => none))
      (tierCReallocPl31.base + 860#64) s0
      (stackFrame s0 144 ∗ ((s0.tpidrEl0 - 0xa4#64) ↦₃₂ errno) ∗
        (addr ↦ₛ bs) ∗ memMapped addr oldLen)
      (fun sf Q => sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧
        alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl sf.mem ∧
        (Q ⊢ (tierCAllocatorVmMremapSpec s0.tpidrEl0 addr errno bs oldLen newLen).post () s0 sf)) := by
  have hCall := realloc_mremap_call_funded s0 addr errno bs oldLen newLen
    hbs hpos halOld halAddr hfit hnew hfund hpc hrun hsp h0 h1 h2 h3 hcl
  refine SepWP.seq_multiCodeLoaded (mid := tierCReallocPl31.base + 992#64) hcl
    (SepWP.seq hCall ?_)
  rintro sm Q hpcm hrunm ⟨hspm, hcsm, hQ⟩
  apply SepWP.done hpcm hrunm
  intro hclm
  apply SepWP.weaken_pre hQ
  refine SepWP.bind_sepPost (realloc_mremap_call_join sm hpcm hrunm)
    (by simp only [emp_sepConj]; exact Entails.refl _) ?_
  intro sf hpcf hrunf heq
  subst sf
  apply SepWP.done hpcf hrunf
  refine ⟨hspm, hcsm, hclm, ?_⟩
  simpa only [emp_sepConj, tierCAllocatorVmMremapSpec, MallocngProcPreserved,
    stackFrame, arm64_norm] using Entails.refl
      ((tierCAllocatorVmMremapSpec s0.tpidrEl0 addr errno bs oldLen newLen).post () s0 sm)

end CaseStudies.AlloyRlp.Proofs.TierCRealloc
