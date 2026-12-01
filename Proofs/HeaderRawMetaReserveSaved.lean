module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawMetaReserveAllocate
public import CaseStudies.AlloyRlp.Proofs.HeaderRawMetaActivationSaved

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs
open VerifiedLibraries.Mallocng.Proofs.AllocMetaFullH
open ProofLib.ProgramReflection ProofLib.GenPlacedFetches

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Restrict the full ABI guarantee to the high registers not saved by metadata allocation. -/
theorem raw_meta_cs25_of_callee {s0 sf : State} (h : CalleeSavedPreserved s0 sf) :
    Cs25Preserved s0 sf := by
  rcases h with ⟨_, _, _, _, _, _, h25, h26, h27, h28, _, hv⟩
  exact ⟨h25, h26, h27, h28, hv⟩

theorem raw_meta_cs25_trans {s0 sm sf : State} (h : Cs25Preserved s0 sm)
    (h' : Cs25Preserved sm sf) : Cs25Preserved s0 sf := by
  rcases h with ⟨h25, h26, h27, h28, hv⟩
  rcases h' with ⟨h25', h26', h27', h28', hv'⟩
  exact ⟨h25'.trans h25, h26'.trans h26, h27'.trans h27, h28'.trans h28, hv'.trans hv⟩

theorem raw_meta_mmap_reserve_request_saved [RlpRawPlaced] (s0 : State)
    (ctx shift : BitVec 64)
    (hpc : s0.pc = rawPl25.base + 332#64) (hrun : s0.status = .Running)
    (hctx : s0.readReg64 .x23 = ctx) (hpage : s0.readReg64 .x24 = 4096#64)
    (htwo : s0.readReg64 .x22 = 2#64) :
    SepWP (rawPC25.rebase rawPl25.base (fun _ => none)) rawPl33.base s0
      ((ctx + 48#64) ↦₆₄ shift)
      (sepPost (fun sf => sf.readReg64 .x0 = 0#64 ∧
        sf.readReg64 .x1 = 4096#64 * (2#64 <<< (shift.toNat % 64)) ∧
        sf.readReg64 .x2 = 0#64 ∧ sf.readReg64 .x3 = 0x22#64 ∧
        sf.readReg32 .x4 = BitVec.allOnes 32 ∧ sf.readReg64 .x5 = 0#64 ∧
        sf.readReg64 .x22 = 2#64 <<< (shift.toNat % 64) ∧
        sf.readReg64 .lr = rawPl25.base + 368#64 ∧
        sf.sp = s0.sp ∧ sf.mem = s0.mem ∧ sf.physMemAvail = s0.physMemAvail ∧
        sf.brk = s0.brk ∧ MallocngProcPreserved s0 sf ∧
        sf.readReg64 .x20 = s0.readReg64 .x20 ∧ sf.readReg64 .x23 = ctx ∧
        sf.readReg64 .x24 = 4096#64 ∧ Cs25Preserved s0 sf)
        ((ctx + 48#64) ↦₆₄ shift)) := by
  unfold MallocngProcPreserved Cs25Preserved
  wp_steps
  wp_done

theorem raw_meta_reserve_to_activation_saved [RlpRawPlaced] (s0 : State)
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
        alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl sf.mem ∧ Cs25Preserved s0 sf)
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
  · simp [arm64_norm, hperm, hphysical, physPlusRw, MallocngProcPreserved, Cs25Preserved, hcl2, hctx, hpage]
  · sep_frame

theorem raw_meta_reserve_finish_saved [RlpRawPlaced] (s0 : State)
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
        alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl sf.mem ∧ sf.brk = s0.brk ∧
        Cs25Preserved s0 sf ∧ MallocngMappedDelta 0 0 s0.mem sf.mem)
        ((stackFrame s0 48 ∗ ((rawMpl.ρ "__libc" + 48#64) ↦₆₄ 4096#64) ∗
          ((mb + 4096#64) ↦ₛ bs)) ∗
          (((ctx + 40#64) ↦₆₄ (pages - 1#64)) ∗ ((ctx + 48#64) ↦₆₄ (shift + 1#64)) ∗
            ((ctx + 72#64) ↦₆₄ (mb + 4096#64)))))
      (fun sf => ⌜physPlusRw sf = physPlusRw s0 ∧ sf.mem.perm = s0.mem.perm ∧
        sf.physMemAvail = s0.physMemAvail ∧ sf.physMemAvail < 4096 ∧
        HeapRwUpgrade s0.mem sf.mem []⌝) := by
  have hreq := raw_meta_reserve_to_activation_saved s0 ctx mb pages shift priorCount priorArea
    hpc hrun hmb hne halign hpages hctx hpage hcl
  refine heapVecU8_seq_frame (SepWP.mono hreq (fun _ _ _ _ hp => hp)) ?_
  intro sm Q hpcm hrunm
    ⟨⟨hx20, hx21, _, hx24, hspm, hbrk, hperm, hphys, hpot, hproc, hclM, hcsM⟩, hQ⟩
  apply SepWP.weaken_pre (sepConj_mono_left hQ)
  rw [sepConj_comm (((ctx + 40#64) ↦₆₄ (pages - 1#64)) ∗
    ((ctx + 48#64) ↦₆₄ (shift + 1#64)) ∗ ((ctx + 72#64) ↦₆₄ (mb + 4096#64)))]
  have hspA : sm.spAligned = true := by simpa only [State.spAligned, hspm] using hsp
  have hmod : (mb + 4096#64).toNat % 4096 = 0 := by
    have hm := Nat.mod_eq_zero_of_dvd halign
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have hcall := raw_meta_activate_complete_saved sm (mb + 4096#64) bs 4096 hbs (by decide)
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
    ⟨⟨hpotF, hspF, hcsF, hprocF, hx20F, hx21F, hx24F, hpermF, _, hup, hclF, hbrkF⟩, hT⟩
  have hproc0 : MallocngProcPreserved s0 sf := by
    rcases hproc with ⟨hf, ht, hp, hb, ho, hs, ha⟩
    simpa only [MallocngProcPreserved, hf, ht, hp, hb, ho, hs, ha] using hprocF
  apply SepWP.done hpcf hrunf
  exact ⟨⟨by rwa [hpot] at hpotF, hspF, hproc0, hx20F.trans hx20, hx21F, hx24F,
    by simpa only [HeapRwUpgrade, hperm] using hup, hclF, hbrkF.trans hbrk,
    raw_meta_cs25_trans hcsM (raw_meta_cs25_of_callee hcsF), by
      have hd := mappedDelta_setPermNonFrozen sm.mem (mb + 4096#64) 4096 Perm.rw
      simpa only [MallocngMappedDelta, hpermF, hperm] using hd⟩,
    sepConj_mono_left hT⟩

end CaseStudies.AlloyRlp.Proofs.Raw
