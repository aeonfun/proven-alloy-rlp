module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorMetaInit
public import CaseStudies.AlloyRlp.Proofs.TierCHeapMemcpyCall

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

/-- Complete actual metadata random-secret copy, including the original BL,
all stock memcpy instructions and caller backedge. Exactly eight borrowed
source bytes are copied; the original auxv/libc words remain owned and all
permissions, physical bytes, brk, process fields and saved registers survive. -/
theorem tierCAllocatorVm_meta_auxv_copy [RlpTierCHeapPlaced] (s0 : State)
    (auxv offset random dest : BitVec 64) (bs : List (BitVec 8)) (hbs : bs.length = 8)
    (hpc : s0.pc = tierCMetaInitPl25.base + 140#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem)
    (hx0 : s0.readReg64 .x0 = auxv) (hx19 : s0.readReg64 .x19 = offset)
    (hx21 : s0.readReg64 .x21 = dest) (hx22 : s0.readReg64 .x22 = nestedMpl.ρ "__libc") :
    SepWP (tierCMetaInitPC25.rebase tierCMetaInitPl25.base (fun _ => none))
      (tierCMetaInitPl25.base + 172#64) s0
      (((auxv + offset + 8#64) ↦₆₄ random) ∗ memRegion dest 8 ∗
        pointsToBytesRO (random + 8#64) bs ∗ ((nestedMpl.ρ "__libc" + 8#64) ↦₆₄ auxv))
      (sepPost (fun sf => sf.readReg64 .x0 = auxv ∧ sf.readReg64 .x19 = offset + 16#64 ∧
        sf.sp = s0.sp ∧ CalleeSavedPreserved (s0.writeReg64 .x19 (offset + 16#64)) sf ∧
        MallocngProcPreserved s0 sf ∧ sf.mem.perm = s0.mem.perm ∧
        sf.physMemAvail = s0.physMemAvail ∧ sf.brk = s0.brk)
        (((auxv + offset + 8#64) ↦₆₄ random) ∗ pointsToBytes dest bs ∗
          pointsToBytesRO (random + 8#64) bs ∗ ((nestedMpl.ρ "__libc" + 8#64) ↦₆₄ auxv))) := by
  refine SepWP.bind_sepPost
    (tierCAllocatorVm_meta_auxv_copy_entry s0 auxv offset random dest hpc hrun hx0 hx19 hx21)
    (F := memRegion dest 8 ∗ pointsToBytesRO (random + 8#64) bs ∗
      ((nestedMpl.ρ "__libc" + 8#64) ↦₆₄ auxv)) (Entails.refl _) ?_
  intro sc hpcc hrunc hp
  rcases hp with ⟨h0c, h1c, h2c, hlrc, hspc, hcsc, hprocc, hmemc, hphysc, hbrkc⟩
  have hcopy := tierCHeap_memcpyRO_call
    (tierCMetaInitPC25.rebase tierCMetaInitPl25.base (fun _ => none))
    (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _) rfl
    sc dest (random + 8#64) bs (by omega) hpcc hrunc
    (by simpa only [State.spAligned, hspc] using hsp) h0c h1c
    (by simpa only [hbs] using h2c) (by rwa [hmemc])
  rw [hlrc] at hcopy
  refine SepWP.bind_sepPost hcopy
    (F := ((auxv + offset + 8#64) ↦₆₄ random) ∗
      ((nestedMpl.ρ "__libc" + 8#64) ↦₆₄ auxv)) (by rw [hbs]; sep_entail) ?_
  intro sm hpcm hrunm hm
  rcases hm with ⟨hvm, h0m, hspm, hcsm, hstdm, hprocm⟩
  have hcso : CalleeSavedPreserved s0 sm := CalleeSavedPreserved.trans hcsc hcsm
  have hx19m : sm.readReg64 .x19 = offset := hcso.readReg64_x19.trans hx19
  have hx22m : sm.readReg64 .x22 = nestedMpl.ρ "__libc" := hcso.readReg64_x22.trans hx22
  have hresume := tierCAllocatorVm_meta_auxv_copy_resume sm auxv offset hpcm hrunm hx19m hx22m
  refine SepWP.done_sepPost hresume
    (F := pointsToBytes dest bs ∗ pointsToBytesRO (random + 8#64) bs ∗
      ((auxv + offset + 8#64) ↦₆₄ random)) (by sep_entail) ?_ (by sep_entail)
  intro sf hpcf hrunf hf
  rcases hf with ⟨h0f, h19f, hspf, hcsf, hprocf, hmemf, hphysf, hbrkf⟩
  have hcsp : CalleeSavedPreserved (s0.writeReg64 .x19 (offset + 16#64))
      (sm.writeReg64 .x19 (offset + 16#64)) := by
    simp only [CalleeSavedPreserved, arm64_norm] at hcso ⊢
    exact hcso.2
  have hprocAll : MallocngProcPreserved s0 sf := by
    rcases hprocc with ⟨hc1, hc2, hc3, hc4, hc5, hc6, hc7⟩
    rcases hprocm with ⟨hm1, hm2, hm3, hm4, hm5, hm6, hm7⟩
    rcases hprocf with ⟨hf1, hf2, hf3, hf4, hf5, hf6, hf7⟩
    exact ⟨hf1.trans (hm1.trans hc1), hf2.trans (hm2.trans hc2),
      hf3.trans (hm3.trans hc3), hf4.trans (hm4.trans hc4),
      hf5.trans (hm5.trans hc5), hf6.trans (hm6.trans hc6), hf7.trans (hm7.trans hc7)⟩
  refine ⟨h0f, h19f, hspf.trans (hspm.trans hspc),
    CalleeSavedPreserved.trans hcsp hcsf,
    hprocAll, ?_, ?_, ?_⟩
  · exact (congrArg Memory.perm hmemf).trans (hvm.2.1.trans (congrArg Memory.perm hmemc))
  · exact hphysf.trans (hvm.2.2.2.2.1.trans hphysc)
  · exact hbrkf.trans (hvm.2.2.1.trans hbrkc)

end CaseStudies.AlloyRlp.Proofs
