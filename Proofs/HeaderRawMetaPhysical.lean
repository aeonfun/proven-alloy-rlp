module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawAllocatorPolicy
public import CaseStudies.AlloyRlp.Proofs.HeaderRawMprotectPhysical

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

/-- Invoke the complete real mprotect wrapper from the metadata allocator.
The physical potential is retained on both return and terminal OOM, rather
than inferred from the allocator's coarse mapped-delta postcondition. -/
theorem raw_meta_mprotect_call [RlpRawPlaced] (s0 : State)
    (addr : BitVec 64) (bs : List (BitVec 8)) (len : Nat)
    (hbs : bs.length = len) (hpos : 0 < len)
    (hl_al : 4096 ∣ len) (ha_al : 4096 ∣ addr.toNat)
    (hfit : addr.toNat + len ≤ 2^48)
    (hpc : s0.pc = rawPl35.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hx0 : s0.readReg64 .x0 = addr) (hx1 : (s0.readReg64 .x1).toNat = len)
    (hx2 : s0.readReg32 .x2 = 3#32)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl s0.mem) :
    SepWP (rawPC25.rebase rawPl25.base (fun _ => none)) (s0.readReg64 .lr) s0
      (stackFrame s0 48 ∗ ((rawMpl.ρ "__libc" + 48#64) ↦₆₄ 4096#64) ∗ (addr ↦ₙ bs))
      (fun sf Q => sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧
        physPlusRw s0 ≤ physPlusRw sf ∧
        (Q ⊢ (rawAllocatorMprotectSpec rawMpl addr bs len).post () s0 sf))
      (fun sf => ⌜physPlusRw sf = physPlusRw s0⌝ ∗
        (rawAllocatorMprotectSpec rawMpl addr bs len).onOom () s0 sf) := by
  have hcall := MultiPlacedLib.subroutine_ok_of_block (by decide : 35 <
      alloyRlpTierCHeapMultiLib.blocks.length)
    (rawAllocator_mprotect_physical_ok addr bs len hbs hpos hl_al ha_al hfit)
    (P := rawPC25.rebase rawPl25.base (fun _ => none))
    (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _) rfl
  refine SepWP.call_subroutine_frame hcall (x := ()) (F := emp)
    hpc hrun hsp rfl ?_ ?_ ?_ ?_ ?_
  · intro R hm
    simpa [MultiPlacedLib.withCodeLoaded, rawMprotectPhysicalSpec,
      rawAllocatorMprotectSpec, hcl, hx0, hx1, hx2, sepConj_assoc] using hm
  · intro R sf hs hm
    simp [MultiPlacedLib.withCodeLoaded, rawMprotectPhysicalSpec,
      rawAllocatorMprotectSpec] at hm
  · intro R code sf hs hm
    simp [MultiPlacedLib.withCodeLoaded, rawMprotectPhysicalSpec,
      rawAllocatorMprotectSpec] at hm
  · intro sf hpcf hrunf hspf hcsf
    simp only [MultiPlacedLib.withCodeLoaded, rawMprotectPhysicalSpec, sepConj_emp]
    apply SepWP.pure_elim
    intro hphys
    apply SepWP.done hpcf hrunf
    exact ⟨hspf, hcsf, hphys, Entails.refl _⟩
  · intro R sf hs hm
    simpa [MultiPlacedLib.withCodeLoaded, rawMprotectPhysicalSpec, sepConj_assoc] using hm

/-- The metadata allocator's actual four-instruction activation request,
the complete musl wrapper and syscall-return helper compose through the
real return address. No incoming protection-register premise is needed. -/
theorem raw_meta_activate_physical [RlpRawPlaced] (s0 : State)
    (addr : BitVec 64) (bs : List (BitVec 8)) (len : Nat)
    (hbs : bs.length = len) (hpos : 0 < len)
    (hl_al : 4096 ∣ len) (ha_al : 4096 ∣ addr.toNat)
    (hfit : addr.toNat + len ≤ 2^48)
    (hpc : s0.pc = rawPl25.base + 548#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (ha : s0.readReg64 .x21 = addr) (hl : s0.readReg64 .x24 = BitVec.ofNat 64 len)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl s0.mem) :
    SepWP (rawPC25.rebase rawPl25.base (fun _ => none)) (rawPl25.base + 564#64) s0
      (stackFrame s0 48 ∗ ((rawMpl.ρ "__libc" + 48#64) ↦₆₄ 4096#64) ∗ (addr ↦ₙ bs))
      (fun sf Q => physPlusRw s0 ≤ physPlusRw sf ∧ sf.sp = s0.sp ∧
        (Q ⊢ ⌜MallocngProcPreserved s0 sf ∧ sf.readReg64 .x0 = 0#64 ∧
          sf.mem.perm = (s0.mem.setPermNonFrozen addr len Perm.rw).perm ∧
          sf.physMemAvail = s0.physMemAvail - (len - s0.mem.countRw addr len) ∧
          sf.readReg64 .x20 = s0.readReg64 .x20 ∧
          sf.readReg64 .x21 = addr ∧ sf.readReg64 .x24 = BitVec.ofNat 64 len ∧
          sf.brk = s0.brk⌝ ∗
          stackFrame s0 48 ∗ ((rawMpl.ρ "__libc" + 48#64) ↦₆₄ 4096#64) ∗ (addr ↦ₛ bs)))
      (fun sf => ⌜physPlusRw sf = physPlusRw s0 ∧
        sf.mem.perm = s0.mem.perm ∧ sf.physMemAvail = s0.physMemAvail ∧
        sf.physMemAvail < len⌝) := by
  have hreq := raw_meta_mprotect_request s0 addr (BitVec.ofNat 64 len) hpc hrun ha hl
  have hlen : (BitVec.ofNat 64 len).toNat = len := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [← emp_sepConj (stackFrame s0 48 ∗
    ((rawMpl.ρ "__libc" + 48#64) ↦₆₄ 4096#64) ∗ (addr ↦ₙ bs))]
  refine heapVecU8_seq_frame (SepWP.mono hreq (fun _ _ _ _ h => h)) ?_
  intro sm Q hpcm hrunm ⟨⟨hx0, hx1, hx2, hlr, hfp, hspm, hmem, hphys, hproc, hx20, hx21, hx24, hbrk⟩, hQ⟩
  apply SepWP.weaken_pre (sepConj_mono_left hQ)
  rw [emp_sepConj]
  have hspA : sm.spAligned = true := by simpa only [State.spAligned, hspm] using hsp
  have hx2w : sm.readReg32 .x2 = 3#32 := by simp only [State.readReg32, hx2]; rfl
  have hc : alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl sm.mem := by rwa [hmem]
  have heq : physPlusRw sm = physPlusRw s0 := by simp only [physPlusRw, hmem, hphys]
  have hcall := raw_meta_mprotect_call sm addr bs len hbs hpos hl_al ha_al hfit
    hpcm hrunm hspA hx0 (by rw [hx1, hlen]) hx2w hc
  rw [hlr] at hcall
  simp only [stackFrame, hspm] at hcall ⊢
  refine SepWP.mono hcall ?_ ?_
  · intro sf T _ _ ⟨hspf, hcs, hpotential, hT⟩
    refine ⟨by rwa [heq] at hpotential, hspf, Entails.trans hT ?_⟩
    simp only [rawAllocatorMprotectSpec]
    apply Entails.pure_left
    rintro ⟨hprocF, hbrkF, hx0F, _, hpermF, hphysF⟩
    have hproc0 : MallocngProcPreserved s0 sf := by
      rcases hproc with ⟨hf, ht, hp, hb, ho, hs, ha⟩
      simpa only [MallocngProcPreserved, hf, ht, hp, hb, ho, hs, ha] using hprocF
    apply Entails.pure_right
      ⟨hproc0, hx0F,
        by simpa only [hmem] using hpermF,
        by simpa only [hmem, hphys] using hphysF,
        hcs.2.1.trans hx20, hcs.2.2.1.trans hx21, hcs.2.2.2.2.2.1.trans hx24, hbrkF.trans hbrk⟩
    simp only [stackFrame, hspm]
    exact Entails.refl _
  · intro sf R _ ho
    simp only [rawAllocatorMprotectSpec, sepConj_assoc, satisfies_pure_sepConj] at ho ⊢
    rcases ho with ⟨hpotential, ⟨_, _, _, hpermF, _, hphysF, hshort⟩, hR⟩
    exact ⟨⟨hpotential.trans heq, by simpa only [hmem] using hpermF,
      hphysF.trans hphys, by simpa only [hphys] using hshort⟩, hR⟩

end CaseStudies.AlloyRlp.Proofs.Raw
