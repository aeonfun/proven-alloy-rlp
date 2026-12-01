module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawMallocTryAvail

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

/-- Actual nonzero availability claim, including the zero-mask branch
exclusion, mask store, context counter load and de Bruijn byte lookup.
This reaches the real unlock BL with exact slot index and complete frame. -/
theorem raw_malloc_claim_available [RlpRawPlaced] (s0 : State)
    (metaPtr : BitVec 64) (metaBs ctxBs debBs : List (BitVec 8)) (av mmc : BitVec 32)
    (F : SepProp) (hMetaNe : metaPtr ≠ 0#64) (hAvNe : av ≠ 0#32)
    (hmLen : metaBs.length = 40) (hCtxLen : ctxBs.length = 928) (hDebLen : debBs.length = 32)
    (hPkAv : pack32 (metaBs.getD 24 0#8) (metaBs.getD 25 0#8)
      (metaBs.getD 26 0#8) (metaBs.getD 27 0#8) = av)
    (hPkMmc : pack32 (ctxBs.getD 12 0#8) (ctxBs.getD 13 0#8)
      (ctxBs.getD 14 0#8) (ctxBs.getD 15 0#8) = mmc)
    (hpc : s0.pc = rawPl27.base + 336#64) (hrun : s0.status = .Running)
    (hx22 : s0.readReg64 .x22 = metaPtr)
    (hx24 : s0.readReg64 .x24 = pageOf (rawAllocatorAddrs rawMpl).lock)
    (hx25 : s0.readReg64 .x25 = pageOf (rawAllocatorAddrs rawMpl).ctx)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl s0.mem) :
    let idx := (debBs.getD (((((-av) &&& av) * 0x076be629#32) >>> 27).toNat) 0#8).toNat
    SepWP (rawPC27.rebase rawPl27.base (fun _ => none)) (rawPl27.base + 416#64) s0
      ((metaPtr ↦ₛ metaBs) ∗ ((rawAllocatorAddrs rawMpl).ctx ↦ₛ ctxBs) ∗
        ((rawAllocatorAddrs rawMpl).debruijnFree ↦ᵣ debBs) ∗ F)
      (sepPost (fun sf => sf.sp = s0.sp ∧ sf.brk = s0.brk ∧ sf.mem.perm = s0.mem.perm ∧
        MallocngProcPreserved s0 sf ∧ RawMallocEnframePreserved s0 sf (s0.readReg64 .fp) s0.physMemAvail ∧
        sf.readReg64 .x0 = (rawAllocatorAddrs rawMpl).lock ∧
        sf.readReg64 .x19 = BitVec.zeroExtend 64 mmc ∧ sf.readReg64 .x20 = s0.readReg64 .x20 ∧
        sf.readReg64 .x21 = BitVec.ofNat 64 idx ∧ sf.readReg64 .x22 = metaPtr ∧
        sf.readReg64 .x23 = BitVec.ofNat 64 idx ∧
        alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl sf.mem)
        ((metaPtr ↦ₛ ByteSlice.write32 metaBs 24 (av - ((-av) &&& av))) ∗
          ((rawAllocatorAddrs rawMpl).ctx ↦ₛ ctxBs) ∗
          ((rawAllocatorAddrs rawMpl).debruijnFree ↦ᵣ debBs) ∗ F)) := by
  intro idx
  refine raw_malloc_try_avail_nonnull (s0 := s0) (s := s0)
    (framePtr := s0.readReg64 .fp) (phys := s0.physMemAvail) hMetaNe hmLen hCtxLen hDebLen hPkAv hPkMmc
    hcl hpc hrun (by simp [MallocngProcPreserved])
    (by simp [RawMallocEnframePreserved, MallocImplUntouchedCS]) hx22 hx24 hx25
    (fun hz => False.elim (hAvNe hz)) ?_
  intro _ sf hclF hpcF hrunF hspF hbrkF hpF hprocF hcsF h0F h19F h20F h21F h22F h23F
  apply SepWP.done hpcF hrunF
  exact ⟨⟨hspF, hbrkF, hpF, hprocF, hcsF, h0F, h19F, h20F, h21F, h22F, h23F, hclF⟩,
    Entails.refl _⟩

end CaseStudies.AlloyRlp.Proofs.Raw
