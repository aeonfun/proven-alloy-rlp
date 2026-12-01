module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawBrkInitialRun
public import CaseStudies.AlloyRlp.Proofs.HeaderRawMetaPhysical

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs
open ProofLib.ProgramReflection ProofLib.GenPlacedFetches

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- The actual normal mmap-return continuation computes the metadata page,
updates the available-page count, shift and cursor, and takes the real
alignment branch to mprotect. No incoming condition flags are assumed. -/
theorem raw_meta_reserve_to_activation [RlpRawPlaced] (s0 : State)
    (ctx mb pages shift priorCount priorArea : BitVec 64)
    (hpc : s0.pc = rawPl25.base + 368#64) (hrun : s0.status = .Running)
    (hmb : s0.readReg64 .x0 = mb) (hne : mb ≠ BitVec.allOnes 64)
    (halign : 4096 ∣ mb.toNat)
    (hpages : s0.readReg64 .x22 = pages) (hctx : s0.readReg64 .x23 = ctx)
    (hpage : s0.readReg64 .x24 = 4096#64)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl s0.mem) :
    SepWP (rawPC25.rebase rawPl25.base (fun _ => none)) (rawPl25.base + 548#64) s0
      (((ctx + 40#64) ↦₆₄ priorCount) ∗ ((ctx + 48#64) ↦₆₄ shift) ∗
        ((ctx + 72#64) ↦₆₄ priorArea))
      (sepPost (fun sf => sf.readReg64 .x20 = s0.readReg64 .x20 ∧
        sf.readReg64 .x21 = mb + 4096#64 ∧ sf.readReg64 .x23 = ctx ∧
        sf.readReg64 .x24 = 4096#64 ∧ sf.sp = s0.sp ∧ sf.brk = s0.brk ∧
        sf.mem.perm = s0.mem.perm ∧ sf.physMemAvail = s0.physMemAvail ∧
        physPlusRw sf = physPlusRw s0 ∧ MallocngProcPreserved s0 sf ∧
        alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl sf.mem)
        (((ctx + 40#64) ↦₆₄ (pages - 1#64)) ∗ ((ctx + 48#64) ↦₆₄ (shift + 1#64)) ∗
          ((ctx + 72#64) ↦₆₄ (mb + 4096#64)))) := by
  have hmbAdd1 : (mb + 1#64 == 0#64) = false := by
    apply beq_false_of_ne
    intro he
    have hm : mb = -1#64 := by bv_arith
    exact hne (hm.trans (by decide))
  have hApMod : (mb + 4096#64).toNat % 4096 = 0 := by
    have hm := Nat.mod_eq_zero_of_dvd halign
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have hmaskVal : (mb + 4096#64) &&& 4095#64 = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, BitVec.toNat_ofNat]
    change (mb + 4096#64).toNat &&& (2^12 - 1) = 0
    rw [Nat.and_two_pow_sub_one_eq_mod]
    exact hApMod
  have hmask : ((mb + 4096#64) &&& 4095#64 == 0#64) = true := beq_iff_eq.mpr hmaskVal
  iterate 11 wp_step
  wp_stp64_cl m1 hm1 hcl hcl1
  wp_str64_cl m2 hm2 hcl1 hcl2
  wp_step; wp_step
  have hperm : m2.perm = s0.mem.perm := hm2.trans hm1
  have hphysical : rwBytes m2 = rwBytes s0.mem := rwBytes_congr (fun a => congrFun hperm a)
  apply SepWP.done (by simp [arm64_norm]) (by simp [arm64_norm, hrun])
  constructor
  · simp [arm64_norm, hperm, hphysical, physPlusRw, MallocngProcPreserved, hcl2, hctx, hpage]
  · sep_frame

/-- Successful real mprotect returns W0=0 and the actual following branch
reaches the common metadata entry without changing memory or resources. -/
theorem raw_meta_activation_return [RlpRawPlaced] (s0 : State)
    (hpc : s0.pc = rawPl25.base + 564#64) (hrun : s0.status = .Running)
    (hzero : s0.readReg32 .x0 = 0#32) :
    SepWP (rawPC25.rebase rawPl25.base (fun _ => none)) (rawPl25.base + 672#64) s0 emp
      (sepPost (fun sf => sf.sp = s0.sp ∧ sf.mem = s0.mem ∧
        sf.brk = s0.brk ∧ sf.physMemAvail = s0.physMemAvail ∧
        (∀ r : Reg, sf.readReg64 r = s0.readReg64 r) ∧
        MallocngProcPreserved s0 sf) emp) := by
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
theorem raw_meta_activate_complete [RlpRawPlaced] (s0 : State)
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
        MallocngProcPreserved s0 sf ∧ sf.readReg64 .x20 = s0.readReg64 .x20 ∧
        sf.readReg64 .x21 = addr ∧ sf.readReg64 .x24 = BitVec.ofNat 64 len ∧
        sf.mem.perm = (s0.mem.setPermNonFrozen addr len Perm.rw).perm ∧
        sf.physMemAvail = s0.physMemAvail - (len - s0.mem.countRw addr len) ∧
        HeapRwUpgrade s0.mem sf.mem [(addr, len)] ∧
        alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl sf.mem ∧ sf.brk = s0.brk)
        (stackFrame s0 48 ∗ ((rawMpl.ρ "__libc" + 48#64) ↦₆₄ 4096#64) ∗ (addr ↦ₛ bs)))
      (fun sf => ⌜physPlusRw sf = physPlusRw s0 ∧
        sf.mem.perm = s0.mem.perm ∧ sf.physMemAvail = s0.physMemAvail ∧
        sf.physMemAvail < len ∧ HeapRwUpgrade s0.mem sf.mem []⌝) := by
  have hcall := raw_meta_activate_physical s0 addr bs len hbs hpos hl_al ha_al hfit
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
  intro sm Q hpcm hrunm ⟨hclM, hpot, hspm, hQ⟩
  apply SepWP.weaken_pre hQ
  apply SepWP.pure_elim
  rintro ⟨hproc, hx0, hperm, hphys, hx20, hx21, hx24, hbrk⟩
  have hz : sm.readReg32 .x0 = 0#32 := by simp only [State.readReg32, hx0]; rfl
  have hret := raw_meta_activation_return sm hpcm hrunm hz
  rw [← emp_sepConj (stackFrame s0 48 ∗
    ((rawMpl.ρ "__libc" + 48#64) ↦₆₄ 4096#64) ∗ (addr ↦ₛ bs))]
  refine heapVecU8_seq_frame (SepWP.mono hret (fun _ _ _ _ hp => hp)) ?_
  intro sf T hpcf hrunf ⟨⟨hspF, hmemF, hbrkF, hphysF, hregs, hprocF⟩, hT⟩
  have hproc0 : MallocngProcPreserved s0 sf := by
    rcases hproc with ⟨hf, ht, hp, hb, ho, hs, ha⟩
    simpa only [MallocngProcPreserved, hf, ht, hp, hb, ho, hs, ha] using hprocF
  have hpermF : sf.mem.perm = (s0.mem.setPermNonFrozen addr len Perm.rw).perm := by
    rw [hmemF]; exact hperm
  have hpotF : physPlusRw sf = physPlusRw sm := by simp only [physPlusRw, hmemF, hphysF]
  have hup : HeapRwUpgrade s0.mem sf.mem [(addr, len)] := by
    rw [HeapRwUpgrade, hpermF]
    exact heapRwUpgrade_setPermNonFrozen _ _ _ _ _
      (fun a hin => ⟨(addr, len), by simp, hin⟩)
  apply SepWP.done hpcf hrunf
  exact ⟨⟨by rwa [hpotF], hspF.trans hspm, hproc0, (hregs .x20).trans hx20,
    (hregs .x21).trans hx21, (hregs .x24).trans hx24, hpermF, hphysF.trans hphys,
    hup, by rwa [hmemF], hbrkF.trans hbrk⟩, by simpa only [emp_sepConj] using
      (sepConj_mono_left (Q := stackFrame s0 48 ∗
        ((rawMpl.ρ "__libc" + 48#64) ↦₆₄ 4096#64) ∗ (addr ↦ₛ bs)) hT)⟩

/-- From the real normal reservation return through context updates,
activation request, mprotect SVC, syscall-return/RET and branch to +672.
The only old mapped bytes that can become RW are the owned metadata page;
all caller context cells and physical accounting survive terminal OOM. -/
theorem raw_meta_reserve_finish [RlpRawPlaced] (s0 : State)
    (ctx mb pages shift priorCount priorArea : BitVec 64) (bs : List (BitVec 8))
    (hbs : bs.length = 4096)
    (hpc : s0.pc = rawPl25.base + 368#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hmb : s0.readReg64 .x0 = mb) (hne : mb ≠ BitVec.allOnes 64)
    (halign : 4096 ∣ mb.toNat) (hfit : (mb + 4096#64).toNat + 4096 ≤ 2^48)
    (hpages : s0.readReg64 .x22 = pages) (hctx : s0.readReg64 .x23 = ctx)
    (hpage : s0.readReg64 .x24 = 4096#64)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl s0.mem) :
    SepWP (rawPC25.rebase rawPl25.base (fun _ => none)) (rawPl25.base + 672#64) s0
      ((((ctx + 40#64) ↦₆₄ priorCount) ∗ ((ctx + 48#64) ↦₆₄ shift) ∗
        ((ctx + 72#64) ↦₆₄ priorArea)) ∗
        (stackFrame s0 48 ∗ ((rawMpl.ρ "__libc" + 48#64) ↦₆₄ 4096#64) ∗
          ((mb + 4096#64) ↦ₙ bs)))
      (sepPost (fun sf => physPlusRw s0 ≤ physPlusRw sf ∧ sf.sp = s0.sp ∧
        MallocngProcPreserved s0 sf ∧ sf.readReg64 .x20 = s0.readReg64 .x20 ∧
        sf.readReg64 .x21 = mb + 4096#64 ∧ sf.readReg64 .x24 = 4096#64 ∧
        HeapRwUpgrade s0.mem sf.mem [(mb + 4096#64, 4096)] ∧
        alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl sf.mem ∧ sf.brk = s0.brk)
        ((stackFrame s0 48 ∗ ((rawMpl.ρ "__libc" + 48#64) ↦₆₄ 4096#64) ∗
          ((mb + 4096#64) ↦ₛ bs)) ∗
          (((ctx + 40#64) ↦₆₄ (pages - 1#64)) ∗ ((ctx + 48#64) ↦₆₄ (shift + 1#64)) ∗
            ((ctx + 72#64) ↦₆₄ (mb + 4096#64)))))
      (fun sf => ⌜physPlusRw sf = physPlusRw s0 ∧ sf.mem.perm = s0.mem.perm ∧
        sf.physMemAvail = s0.physMemAvail ∧ sf.physMemAvail < 4096 ∧
        HeapRwUpgrade s0.mem sf.mem []⌝) := by
  have hreq := raw_meta_reserve_to_activation s0 ctx mb pages shift priorCount priorArea
    hpc hrun hmb hne halign hpages hctx hpage hcl
  refine heapVecU8_seq_frame (SepWP.mono hreq (fun _ _ _ _ hp => hp)) ?_
  intro sm Q hpcm hrunm
    ⟨⟨hx20, hx21, _, hx24, hspm, hbrk, hperm, hphys, hpot, hproc, hclM⟩, hQ⟩
  apply SepWP.weaken_pre (sepConj_mono_left hQ)
  rw [sepConj_comm (((ctx + 40#64) ↦₆₄ (pages - 1#64)) ∗
    ((ctx + 48#64) ↦₆₄ (shift + 1#64)) ∗ ((ctx + 72#64) ↦₆₄ (mb + 4096#64)))]
  have hspA : sm.spAligned = true := by simpa only [State.spAligned, hspm] using hsp
  have hmod : (mb + 4096#64).toNat % 4096 = 0 := by
    have hm := Nat.mod_eq_zero_of_dvd halign
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have hcall := raw_meta_activate_complete sm (mb + 4096#64) bs 4096 hbs (by decide)
    (Nat.dvd_refl _) (Nat.dvd_of_mod_eq_zero hmod) hfit
    hpcm hrunm hspA hx21 hx24 hclM
  have hcall' := SepWP.mono hcall (fun _ _ _ _ hp => hp)
    (oom' := fun sf => ⌜physPlusRw sf = physPlusRw s0 ∧ sf.mem.perm = s0.mem.perm ∧
      sf.physMemAvail = s0.physMemAvail ∧ sf.physMemAvail < 4096 ∧
      HeapRwUpgrade s0.mem sf.mem []⌝) (by
        intro sf R _ hm
        rw [satisfies_pure_sepConj] at hm ⊢
        rcases hm with ⟨⟨hpotF, hpermF, hphysF, hshort, hup⟩, hR⟩
        exact ⟨⟨hpotF.trans hpot, hpermF.trans hperm, hphysF.trans hphys,
          hshort, by simpa only [HeapRwUpgrade, hperm] using hup⟩, hR⟩)
  simp only [stackFrame, hspm] at hcall' ⊢
  refine heapVecU8_seq_frame hcall' ?_
  intro sf T hpcf hrunf
    ⟨⟨hpotF, hspF, hprocF, hx20F, hx21F, hx24F, _, _, hup, hclF, hbrkF⟩, hT⟩
  have hproc0 : MallocngProcPreserved s0 sf := by
    rcases hproc with ⟨hf, ht, hp, hb, ho, hs, ha⟩
    simpa only [MallocngProcPreserved, hf, ht, hp, hb, ho, hs, ha] using hprocF
  apply SepWP.done hpcf hrunf
  exact ⟨⟨by rwa [hpot] at hpotF, hspF, hproc0, hx20F.trans hx20, hx21F, hx24F,
    by simpa only [HeapRwUpgrade, hperm] using hup, hclF, hbrkF.trans hbrk⟩,
    sepConj_mono_left hT⟩

end CaseStudies.AlloyRlp.Proofs.Raw
