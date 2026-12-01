module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawMetaDispatch
public import CaseStudies.AlloyRlp.Proofs.HeaderRawMetaActivationSaved

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs
open VerifiedLibraries.Mallocng.Proofs.AllocMetaFullH

set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Complete available-metadata-page dispatch and activation over the
actual code. High registers are proved preserved across the real mprotect
call; the context cursor and every owned page byte survive normal return. -/
theorem raw_meta_available_activate [RlpRawPlaced] (s0 : State)
    (ctx pages ap : BitVec 64) (bs : List (BitVec 8))
    (hnz : pages ≠ 0#64) (hbs : bs.length = 4096)
    (halign : 4096 ∣ ap.toNat) (hfit : ap.toNat + 4096 ≤ 2^48)
    (hpc : s0.pc = rawPl25.base + 260#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hx1 : s0.readReg64 .x1 = ctx) (hx2 : s0.readReg64 .x2 = pages)
    (hx24 : s0.readReg64 .x24 = 4096#64)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl s0.mem) :
    SepWP (rawPC25.rebase rawPl25.base (fun _ => none)) (rawPl25.base + 672#64) s0
      (((ctx + 72#64) ↦₆₄ ap) ∗ (stackFrame s0 48 ∗
        ((rawMpl.ρ "__libc" + 48#64) ↦₆₄ 4096#64) ∗ (ap ↦ₙ bs)))
      (sepPost (fun sf => sf.sp = s0.sp ∧
        sf.readReg64 .x20 = s0.readReg64 .x20 ∧ sf.readReg64 .x21 = ap ∧
        sf.readReg64 .x24 = 4096#64 ∧ Cs25Preserved s0 sf ∧
        MallocngProcPreserved s0 sf ∧ sf.brk = s0.brk ∧
        physPlusRw s0 ≤ physPlusRw sf ∧
        HeapRwUpgrade s0.mem sf.mem [(ap, 4096)] ∧
        alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl sf.mem ∧
        MallocngMappedDelta 0 0 s0.mem sf.mem)
        ((stackFrame s0 48 ∗ ((rawMpl.ρ "__libc" + 48#64) ↦₆₄ 4096#64) ∗
          (ap ↦ₛ bs)) ∗ ((ctx + 72#64) ↦₆₄ ap)))
      (fun sf => ⌜physPlusRw sf = physPlusRw s0 ∧ sf.mem.perm = s0.mem.perm ∧
        sf.physMemAvail = s0.physMemAvail ∧ sf.physMemAvail < 4096 ∧
        HeapRwUpgrade s0.mem sf.mem []⌝) := by
  have hreq := raw_meta_dispatch_available s0 ctx pages ap hnz halign hpc hrun hx1 hx2 hx24
  refine heapVecU8_seq_frame (SepWP.mono hreq (fun _ _ _ _ hp => hp)) ?_
  intro sm Q hpcm hrunm ⟨⟨hst, hap⟩, hQ⟩
  rcases hst with ⟨hspm, hx20, h24, hcs, hproc, hbrk, hmem, hphys⟩
  have hspA : sm.spAligned = true := by simpa only [State.spAligned, hspm] using hsp
  have hclM : alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl sm.mem := by rwa [hmem]
  have hpot : physPlusRw sm = physPlusRw s0 := by simp only [physPlusRw, hmem, hphys]
  apply SepWP.weaken_pre (sepConj_mono_left hQ)
  rw [sepConj_comm ((ctx + 72#64) ↦₆₄ ap)]
  have hcall := raw_meta_activate_complete_saved sm ap bs 4096 hbs (by decide)
    (Nat.dvd_refl _) halign hfit hpcm hrunm hspA hap (h24.trans hx24) hclM
  have hcall' := SepWP.mono hcall (fun _ _ _ _ hp => hp)
    (oom' := fun sf => ⌜physPlusRw sf = physPlusRw s0 ∧ sf.mem.perm = s0.mem.perm ∧
      sf.physMemAvail = s0.physMemAvail ∧ sf.physMemAvail < 4096 ∧
      HeapRwUpgrade s0.mem sf.mem []⌝) (by
        intro sf R _ hm
        rw [satisfies_pure_sepConj] at hm ⊢
        rcases hm with ⟨⟨hpotF, hpermF, hphysF, hshort, hup⟩, hR⟩
        exact ⟨⟨hpotF.trans hpot, by simpa only [hmem] using hpermF,
          hphysF.trans hphys, hshort, by simpa only [HeapRwUpgrade, hmem] using hup⟩, hR⟩)
  simp only [stackFrame, hspm] at hcall' ⊢
  refine heapVecU8_seq_frame hcall' ?_
  intro sf T hpcf hrunf ⟨⟨hpotF, hspF, hcsF, hprocF, hx20F, hx21F, hx24F,
    hpermF, _, hup, hclF, hbrkF⟩, hT⟩
  have hcs0 : Cs25Preserved s0 sf := by
    rcases hcs with ⟨h25, h26, h27, h28, hv⟩
    rcases hcsF with ⟨_, _, _, _, _, _, h25F, h26F, h27F, h28F, _, hvF⟩
    exact ⟨h25F.trans h25, h26F.trans h26, h27F.trans h27, h28F.trans h28, hvF.trans hv⟩
  have hproc0 : MallocngProcPreserved s0 sf := by
    rcases hproc with ⟨hf, ht, hp, hb, ho, hs, ha⟩
    simpa only [MallocngProcPreserved, hf, ht, hp, hb, ho, hs, ha] using hprocF
  apply SepWP.done hpcf hrunf
  exact ⟨⟨hspF, hx20F.trans hx20, hx21F, hx24F, hcs0, hproc0, hbrkF.trans hbrk,
    by rwa [hpot] at hpotF, by simpa only [HeapRwUpgrade, hmem] using hup, hclF, by
      have hd := mappedDelta_setPermNonFrozen sm.mem ap 4096 Perm.rw
      simpa only [MallocngMappedDelta, hpermF, hmem] using hd⟩,
    sepConj_mono_left hT⟩

end CaseStudies.AlloyRlp.Proofs.Raw
