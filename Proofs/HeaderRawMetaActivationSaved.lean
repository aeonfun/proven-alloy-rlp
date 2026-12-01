module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawMetaPhysical
public import VerifiedLibraries.Mallocng.Proofs.PlacedAllocMetaFullStage1

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs
open VerifiedLibraries.Mallocng.Proofs.AllocMetaFullH
open ProofLib.ProgramReflection ProofLib.GenPlacedFetches

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- The actual activation request retains the complete callee-saved
register state, needed to connect allocation to the real return epilogue. -/
theorem raw_meta_mprotect_request_saved [RlpRawPlaced] (s0 : State)
    (addr len : BitVec 64)
    (hpc : s0.pc = rawPl25.base + 548#64) (hrun : s0.status = .Running)
    (ha : s0.readReg64 .x21 = addr) (hl : s0.readReg64 .x24 = len) :
    SepWP (rawPC25.rebase rawPl25.base (fun _ => none)) rawPl35.base s0 emp
      (sepPost (fun sf =>
        sf.readReg64 .x0 = addr ∧ sf.readReg64 .x1 = len ∧
        sf.readReg64 .x2 = 3#64 ∧ sf.readReg64 .lr = rawPl25.base + 564#64 ∧
        sf.readReg64 .fp = s0.readReg64 .fp ∧
        sf.sp = s0.sp ∧ sf.mem = s0.mem ∧ sf.physMemAvail = s0.physMemAvail ∧
        MallocngProcPreserved s0 sf ∧
        sf.readReg64 .x20 = s0.readReg64 .x20 ∧
        sf.readReg64 .x21 = addr ∧ sf.readReg64 .x24 = len ∧
        sf.brk = s0.brk ∧ CalleeSavedPreserved s0 sf) emp) := by
  unfold MallocngProcPreserved CalleeSavedPreserved
  wp_steps
  wp_done

/-- Full actual mprotect execution with callee-saved registers and physical
potential retained. The original spatial normal and terminal clauses are
unchanged; no register preservation is assumed for the callee. -/
theorem raw_meta_activate_physical_saved [RlpRawPlaced] (s0 : State)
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
      (fun sf Q => physPlusRw s0 ≤ physPlusRw sf ∧ sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧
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
  have hreq := raw_meta_mprotect_request_saved s0 addr (BitVec.ofNat 64 len) hpc hrun ha hl
  have hlen : (BitVec.ofNat 64 len).toNat = len := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [← emp_sepConj (stackFrame s0 48 ∗
    ((rawMpl.ρ "__libc" + 48#64) ↦₆₄ 4096#64) ∗ (addr ↦ₙ bs))]
  refine heapVecU8_seq_frame (SepWP.mono hreq (fun _ _ _ _ h => h)) ?_
  intro sm Q hpcm hrunm ⟨⟨hx0, hx1, hx2, hlr, hfp, hspm, hmem, hphys, hproc, hx20, hx21, hx24, hbrk, hcsReq⟩, hQ⟩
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
    have hcs0 : CalleeSavedPreserved s0 sf := by
      rcases hcsReq with ⟨h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, hfp, hv⟩
      simpa only [CalleeSavedPreserved, h19, h20, h21, h22, h23, h24, h25, h26,
        h27, h28, hfp, hv] using hcs
    refine ⟨by rwa [heq] at hpotential, hspf, hcs0, Entails.trans hT ?_⟩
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

theorem raw_meta_activation_return_saved [RlpRawPlaced] (s0 : State)
    (hpc : s0.pc = rawPl25.base + 564#64) (hrun : s0.status = .Running)
    (hzero : s0.readReg32 .x0 = 0#32) :
    SepWP (rawPC25.rebase rawPl25.base (fun _ => none)) (rawPl25.base + 672#64) s0 emp
      (sepPost (fun sf => sf.sp = s0.sp ∧ sf.mem = s0.mem ∧
        sf.brk = s0.brk ∧ sf.physMemAvail = s0.physMemAvail ∧
        (∀ r : Reg, sf.readReg64 r = s0.readReg64 r) ∧
        MallocngProcPreserved s0 sf ∧ calleeSavedVRegs sf = calleeSavedVRegs s0) emp) := by
  have hz : BitVec.zeroExtend 64 (BitVec.truncate 32 (s0.readReg64 .x0)) = 0#64 := by
    change BitVec.zeroExtend 64 (s0.readReg32 .x0) = 0#64
    rw [hzero]; rfl
  unfold MallocngProcPreserved
  wp_step
  apply SepWP.done (by simp [arm64_norm]) (by simp [arm64_norm, hrun])
  constructor
  · simp [arm64_norm]
  · exact Entails.refl _

/-- Metadata activation executes the real request, complete mprotect
wrapper and result branch through +672. Upgrades are confined to the
owned activation range, and physical potential cannot decrease. -/
theorem raw_meta_activate_complete_saved [RlpRawPlaced] (s0 : State)
    (addr : BitVec 64) (bs : List (BitVec 8)) (len : Nat)
    (hbs : bs.length = len) (hpos : 0 < len)
    (hl_al : 4096 ∣ len) (ha_al : 4096 ∣ addr.toNat)
    (hfit : addr.toNat + len ≤ 2^48)
    (hpc : s0.pc = rawPl25.base + 548#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (ha : s0.readReg64 .x21 = addr) (hl : s0.readReg64 .x24 = BitVec.ofNat 64 len)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl s0.mem) :
    SepWP (rawPC25.rebase rawPl25.base (fun _ => none)) (rawPl25.base + 672#64) s0
      (stackFrame s0 48 ∗ ((rawMpl.ρ "__libc" + 48#64) ↦₆₄ 4096#64) ∗ (addr ↦ₙ bs))
      (sepPost (fun sf => physPlusRw s0 ≤ physPlusRw sf ∧ sf.sp = s0.sp ∧
        CalleeSavedPreserved s0 sf ∧ MallocngProcPreserved s0 sf ∧ sf.readReg64 .x20 = s0.readReg64 .x20 ∧
        sf.readReg64 .x21 = addr ∧ sf.readReg64 .x24 = BitVec.ofNat 64 len ∧
        sf.mem.perm = (s0.mem.setPermNonFrozen addr len Perm.rw).perm ∧
        sf.physMemAvail = s0.physMemAvail - (len - s0.mem.countRw addr len) ∧
        HeapRwUpgrade s0.mem sf.mem [(addr, len)] ∧
        alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl sf.mem ∧ sf.brk = s0.brk)
        (stackFrame s0 48 ∗ ((rawMpl.ρ "__libc" + 48#64) ↦₆₄ 4096#64) ∗ (addr ↦ₛ bs)))
      (fun sf => ⌜physPlusRw sf = physPlusRw s0 ∧
        sf.mem.perm = s0.mem.perm ∧ sf.physMemAvail = s0.physMemAvail ∧
        sf.physMemAvail < len ∧ HeapRwUpgrade s0.mem sf.mem []⌝) := by
  have hcall := raw_meta_activate_physical_saved s0 addr bs len hbs hpos hl_al ha_al hfit
    hpc hrun hsp ha hl hcl
  have hcall' := SepWP.mono hcall (fun _ _ _ _ hp => hp)
    (oom' := fun sf => ⌜physPlusRw sf = physPlusRw s0 ∧
      sf.mem.perm = s0.mem.perm ∧ sf.physMemAvail = s0.physMemAvail ∧
      sf.physMemAvail < len ∧ HeapRwUpgrade s0.mem sf.mem []⌝) (by
    intro sf R _ hm
    rw [satisfies_pure_sepConj] at hm ⊢
    rcases hm with ⟨⟨hpot, hperm, hphys, hshort⟩, hR⟩
    exact ⟨⟨hpot, hperm, hphys, hshort,
      heapRwUpgrade_of_perm _ _ [] (fun a => congrFun hperm a)⟩, hR⟩)
  have hcallCL := SepWP.mono_frozen
    (Φ := alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl)
    (fun _ _ h hf => h.of_keepsFrozen hf) hcl hcall'
    (fun sf T _ _ hclF hp => And.intro hclF hp)
  refine SepWP.seq hcallCL ?_
  intro sm Q hpcm hrunm ⟨hclM, hpot, hspm, hcsM, hQ⟩
  apply SepWP.weaken_pre hQ
  apply SepWP.pure_elim
  rintro ⟨hproc, hx0, hperm, hphys, hx20, hx21, hx24, hbrk⟩
  have hz : sm.readReg32 .x0 = 0#32 := by simp only [State.readReg32, hx0]; rfl
  have hret := raw_meta_activation_return_saved sm hpcm hrunm hz
  rw [← emp_sepConj (stackFrame s0 48 ∗
    ((rawMpl.ρ "__libc" + 48#64) ↦₆₄ 4096#64) ∗ (addr ↦ₛ bs))]
  refine heapVecU8_seq_frame (SepWP.mono hret (fun _ _ _ _ hp => hp)) ?_
  intro sf T hpcf hrunf ⟨⟨hspF, hmemF, hbrkF, hphysF, hregs, hprocF, hv⟩, hT⟩
  have hproc0 : MallocngProcPreserved s0 sf := by
    rcases hproc with ⟨hf, ht, hp, hb, ho, hs, ha⟩
    simpa only [MallocngProcPreserved, hf, ht, hp, hb, ho, hs, ha] using hprocF
  have hcs0 : CalleeSavedPreserved s0 sf := by
    simpa only [CalleeSavedPreserved, hregs, hv] using hcsM
  have hpermF : sf.mem.perm = (s0.mem.setPermNonFrozen addr len Perm.rw).perm := by
    rw [hmemF]; exact hperm
  have hpotF : physPlusRw sf = physPlusRw sm := by simp only [physPlusRw, hmemF, hphysF]
  have hup : HeapRwUpgrade s0.mem sf.mem [(addr, len)] := by
    rw [HeapRwUpgrade, hpermF]
    exact heapRwUpgrade_setPermNonFrozen _ _ _ _ _
      (fun a hin => ⟨(addr, len), by simp, hin⟩)
  apply SepWP.done hpcf hrunf
  exact ⟨⟨by rwa [hpotF], hspF.trans hspm, hcs0, hproc0, (hregs .x20).trans hx20,
    (hregs .x21).trans hx21, (hregs .x24).trans hx24, hpermF, hphysF.trans hphys,
    hup, by rwa [hmemF], hbrkF.trans hbrk⟩, by simpa only [emp_sepConj] using
      (sepConj_mono_left (Q := stackFrame s0 48 ∗
        ((rawMpl.ρ "__libc" + 48#64) ↦₆₄ 4096#64) ∗ (addr ↦ₛ bs)) hT)⟩


end CaseStudies.AlloyRlp.Proofs.Raw
