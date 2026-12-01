module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawBrkSaved
public import CaseStudies.AlloyRlp.Proofs.HeaderRawBrkInitialGrow

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs
open VerifiedLibraries.Mallocng.Proofs.AllocMetaFullH
open ProofLib.ProgramReflection ProofLib.GenPlacedFetches

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

theorem raw_meta_brk_initial_request_saved [RlpRawPlaced] (s0 : State)
    (ctx prior : BitVec 64)
    (hpc : s0.pc = rawPl25.base + 424#64) (hrun : s0.status = .Running)
    (hctx : s0.readReg64 .x1 = ctx) (hpage : s0.readReg64 .x24 = 4096#64)
    (halign : 4096 ∣ s0.brk.toNat)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl s0.mem) :
    SepWP (rawPC25.rebase rawPl25.base (fun _ => none)) (rawPl25.base + 464#64) s0
      ((ctx + 920#64) ↦₆₄ prior)
      (sepPost (fun sf =>
        HeapAllocSvcState sf ∧ sf.readReg64 .x8 = SYS_BRK ∧
        sf.readReg64 .x0 = s0.brk + 8192#64 ∧
        sf.readReg64 .x22 = s0.brk + 8192#64 ∧ sf.readReg64 .x1 = ctx ∧
        sf.readReg64 .x24 = 4096#64 ∧ sf.brk = s0.brk ∧
        sf.sp = s0.sp ∧ sf.mem.perm = s0.mem.perm ∧
        sf.physMemAvail = s0.physMemAvail ∧ physPlusRw sf = physPlusRw s0 ∧
        MallocngProcPreserved s0 sf ∧
        alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl sf.mem ∧
        sf.readReg64 .x20 = s0.readReg64 .x20 ∧ Cs25Preserved s0 sf)
        ((ctx + 920#64) ↦₆₄ s0.brk)) := by
  have hneg : (-s0.brk) &&& 4095#64 = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, BitVec.toNat_ofNat]
    change (-s0.brk).toNat &&& (2^12 - 1) = 0
    rw [Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_neg]
    have := Nat.mod_eq_zero_of_dvd halign
    have := s0.brk.isLt
    omega
  wp_step; wp_step
  refine SepWP.step_svc_brk_query (by wp_norm_lhs) (by simp [arm64_norm, hrun])
    (by wp_close_fetch_cl) (by simp [arm64_norm]) (by simp [arm64_norm]) ?_ ?_
  · unfold MallocngProcPreserved
    iterate 4 wp_step
    simp only [hneg] at *
    wp_str64_cl m1 hm1 hcl hcl1
    wp_step; wp_step
    have hphysical : rwBytes m1 = rwBytes s0.mem :=
      rwBytes_congr (fun a => congrFun hm1 a)
    apply SepWP.done (by simp [arm64_norm]) (by simp [arm64_norm, hrun])
    constructor
    · refine ⟨raw_brk_svc_policy _ (by simp [arm64_norm, SYS_BRK]), ?_⟩
      simp [arm64_norm, hm1, hctx, hpage, physPlusRw, hphysical, SYS_BRK, hcl1, Cs25Preserved]
    · exact Entails.refl _
  · change evalSvc Syscall.standard _ = _
    rw [evalSvc_standard]
    exact execSyscall_brk _ (by simp [arm64_norm])

theorem raw_meta_brk_initial_svc_saved [RlpRawPlaced] (s0 : State) (newBrk : BitVec 64)
    (hpc : s0.pc = rawPl25.base + 464#64) (hrun : s0.status = .Running)
    (hx8 : s0.readReg64 .x8 = SYS_BRK)
    (hnew : s0.readReg64 .x0 = newBrk) (hne : newBrk ≠ 0#64)
    (hmin : s0.brkStart.toNat ≤ newBrk.toNat) (hlt : s0.brk.toNat < newBrk.toNat)
    (hold : 4096 ∣ s0.brk.toNat) (halign : 4096 ∣ newBrk.toNat) :
    SepWP (rawPC25.rebase rawPl25.base (fun _ => none)) (rawPl25.base + 468#64) s0 emp
      (fun sf Q => sf.sp = s0.sp ∧ MallocngProcPreserved s0 sf ∧
        (∀ r : Reg, r ≠ .x0 → sf.readReg64 r = s0.readReg64 r) ∧ physPlusRw sf = physPlusRw s0 ∧ HeapRwUpgrade s0.mem sf.mem [] ∧ Cs25Preserved s0 sf ∧
        ((sf.readReg64 .x0 = newBrk ∧ sf.brk = newBrk ∧
          sf.physMemAvail = s0.physMemAvail - (newBrk.toNat - s0.brk.toNat) ∧
          sf.mem = s0.mem.mapZero s0.brk (newBrk.toNat - s0.brk.toNat) ∧
          newBrk.toNat ≤ 2^48 ∧
          newBrk.toNat - s0.brk.toNat ≤ s0.physMemAvail ∧
          (Q ⊢ (s0.brk ↦ₛ List.replicate (newBrk.toNat - s0.brk.toNat) 0#8) ∗
            memMapped s0.brk (newBrk.toNat - s0.brk.toNat))) ∨
         (sf.readReg64 .x0 = s0.brk ∧ sf.brk = s0.brk ∧ sf.physMemAvail = s0.physMemAvail ∧ sf.mem = s0.mem ∧
          (Q ⊢ emp))))
      (fun sf => ⌜sf.mem = s0.mem ∧ sf.physMemAvail = s0.physMemAvail ∧
        physPlusRw sf = physPlusRw s0 ∧
        s0.physMemAvail < newBrk.toNat - s0.brk.toNat⌝) := by
  refine raw_step_svc_brk_grow (newBrk := newBrk)
    (by wp_norm_lhs) (by simp [arm64_norm, hrun]) (by wp_close_fetch_cl)
    (by simpa only using hnew) hne (by simpa [arm64_norm] using hmin)
    (by simpa [arm64_norm] using hlt) (by simpa [arm64_norm] using hold)
    halign ?_ ?_ ?_ ?_
  · change evalSvc Syscall.standard _ = _
    rw [evalSvc_standard]
    exact execSyscall_brk _ hx8
  · intro m' hfit hphys hcan hm' _
    subst m'
    have hb := raw_vm_map_balance (by omega : s0.brk.toNat +
      (newBrk.toNat - s0.brk.toNat) ≤ 2^64) hcan
    apply SepWP.done (by simp [arm64_norm]) (by simp [arm64_norm, hrun])
    refine ⟨by simp [arm64_norm], ?_, ?_, ?_, ?_, ?_, Or.inl ?_⟩
    · simp [MallocngProcPreserved, arm64_norm]
    · intro r hr
      exact State.readReg64_writeReg64_ne _ _ _ _ hr
    · simp only [physPlusRw, arm64_norm, hb]
      omega
    · exact heapRwUpgrade_mapZero _ _ _ []
    · simp [Cs25Preserved, arm64_norm]
    · exact ⟨by simp [arm64_norm], rfl, rfl, rfl, hfit, hphys, by simpa only [arm64_norm, sepConj_emp] using
        (Entails.refl ((s0.brk ↦ₛ List.replicate (newBrk.toNat - s0.brk.toNat) 0#8) ∗
          memMapped s0.brk (newBrk.toNat - s0.brk.toNat)))⟩
  · apply SepWP.done (by simp [arm64_norm]) (by simp [arm64_norm, hrun])
    exact ⟨by simp [arm64_norm], by simp [MallocngProcPreserved, arm64_norm],
      by intro r hr; exact State.readReg64_writeReg64_ne _ _ _ _ hr,
      rfl, heapRwUpgrade_of_perm _ _ [] (fun _ => rfl),
      by simp [Cs25Preserved, arm64_norm], Or.inr ⟨by simp [arm64_norm], rfl, rfl, rfl, Entails.refl _⟩⟩
  · intro hshort R hmR
    exact Satisfies.pure_intro ⟨rfl, rfl, rfl, by simpa [arm64_norm] using hshort⟩
      (Satisfies.drop_left hmR)


theorem raw_meta_brk_initial_complete_saved [RlpRawPlaced] (s0 : State)
    (ctx prior : BitVec 64)
    (hpc : s0.pc = rawPl25.base + 424#64) (hrun : s0.status = .Running)
    (hctx : s0.readReg64 .x1 = ctx) (hpage : s0.readReg64 .x24 = 4096#64)
    (halign : 4096 ∣ s0.brk.toNat)
    (hmin : s0.brkStart.toNat ≤ s0.brk.toNat) (hfit : s0.brk.toNat ≤ 2^48)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl s0.mem) :
    SepWP (rawPC25.rebase rawPl25.base (fun _ => none)) (rawPl25.base + 468#64) s0
      ((ctx + 920#64) ↦₆₄ prior)
      (fun sf Q => sf.sp = s0.sp ∧ MallocngProcPreserved s0 sf ∧
        sf.readReg64 .x1 = ctx ∧ sf.readReg64 .x24 = 4096#64 ∧
        sf.readReg64 .x22 = s0.brk + 8192#64 ∧
        physPlusRw sf = physPlusRw s0 ∧ HeapRwUpgrade s0.mem sf.mem [] ∧
        alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl sf.mem ∧
        sf.readReg64 .x20 = s0.readReg64 .x20 ∧ Cs25Preserved s0 sf ∧
        ((sf.readReg64 .x0 = s0.brk + 8192#64 ∧ sf.brk = s0.brk + 8192#64 ∧
          sf.physMemAvail = s0.physMemAvail - 8192 ∧
          sf.mem.perm = (s0.mem.mapZero s0.brk 8192).perm ∧
          s0.brk.toNat + 8192 ≤ 2^48 ∧ 8192 ≤ s0.physMemAvail ∧
          (Q ⊢ ((s0.brk ↦ₛ List.replicate 8192 0#8) ∗ memMapped s0.brk 8192) ∗
            ((ctx + 920#64) ↦₆₄ s0.brk))) ∨
         (sf.readReg64 .x0 = s0.brk ∧ sf.brk = s0.brk ∧
          sf.physMemAvail = s0.physMemAvail ∧ sf.mem.perm = s0.mem.perm ∧
          (Q ⊢ (ctx + 920#64) ↦₆₄ s0.brk))))
      (fun sf => ⌜sf.mem.perm = s0.mem.perm ∧ sf.physMemAvail = s0.physMemAvail ∧
        physPlusRw sf = physPlusRw s0 ∧ sf.physMemAvail < 8192⌝) := by
  have hreq := raw_meta_brk_initial_request_saved s0 ctx prior hpc hrun hctx hpage halign hcl
  refine SepWP.seq (SepWP.mono hreq (fun _ _ _ _ hp => hp)) ?_
  intro sm Q hpcm hrunm
    ⟨⟨_, hx8, hx0, hx22, hx1, hx24, hbrk, hsp, hperm, hphys, hpotential, hproc, hclM, hx20, hcsReq⟩, hQ⟩
  apply SepWP.weaken_pre hQ
  rw [← emp_sepConj ((ctx + 920#64) ↦₆₄ s0.brk)]
  have hnewNat : (s0.brk + 8192#64).toNat = s0.brk.toNat + 8192 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hlen : (s0.brk + 8192#64).toNat - sm.brk.toNat = 8192 := by rw [hbrk, hnewNat]; omega
  have hcall := raw_meta_brk_initial_svc_saved sm (s0.brk + 8192#64) hpcm hrunm hx8 hx0
    (by intro he; rw [he] at hnewNat; simp at hnewNat)
    (by rw [hproc.2.2.2.1, hnewNat]; omega)
    (by rw [hbrk, hnewNat]; omega)
    (by rwa [hbrk])
    (by rw [hnewNat]; obtain ⟨k, hk⟩ := halign; exact ⟨k + 2, by omega⟩)
  have hcall' := SepWP.mono hcall (fun _ _ _ _ hp => hp) (oom' := fun sf =>
    ⌜sf.mem.perm = s0.mem.perm ∧ sf.physMemAvail = s0.physMemAvail ∧
      physPlusRw sf = physPlusRw s0 ∧ sf.physMemAvail < 8192⌝) (by
        intro sf R _ ho
        rw [satisfies_pure_sepConj] at ho ⊢
        rcases ho with ⟨⟨hm, hp, he, hs⟩, hR⟩
        exact ⟨⟨by rw [hm, hperm], hp.trans hphys, he.trans hpotential,
          by rw [hp]; simpa only [hlen] using hs⟩, hR⟩)
  refine heapVecU8_seq_frame hcall' ?_
  intro sf T hpcf hrunf ⟨hspf, hprocF, hregs, hpotentialF, hup, hcsSvc, hout⟩
  apply SepWP.done hpcf hrunf
  have hu : HeapRwUpgrade s0.mem sf.mem [] := by simpa only [HeapRwUpgrade, hperm] using hup
  have hproc0 : MallocngProcPreserved s0 sf := by
    rcases hproc with ⟨hf, ht, hp, hb, ho, hs, ha⟩
    simpa only [MallocngProcPreserved, hf, ht, hp, hb, ho, hs, ha] using hprocF
  have hctxF := (hregs .x1 (by decide)).trans hx1
  have hpageF := (hregs .x24 (by decide)).trans hx24
  have hnewF := (hregs .x22 (by decide)).trans hx22
  refine ⟨hspf.trans hsp, hproc0, hctxF, hpageF, hnewF,
    hpotentialF.trans hpotential, hu, ?_, (hregs .x20 (by decide)).trans hx20, raw_meta_cs25_trans hcsReq hcsSvc, ?_⟩
  · rcases hout with ⟨_, _, _, hm, _, _, _⟩ | ⟨_, _, _, hm, _⟩
    · rw [hm]
      exact hclM.of_keepsFrozen (Memory.keepsFrozen_mapZero _ _ _)
    · rwa [hm]
  · rcases hout with ⟨hx, hb, hp, hm, hfitF, hbudgetF, hT⟩ | ⟨hx, hb, hp, hm, hT⟩
    · left
      refine ⟨hx, hb, by simpa only [hphys, hlen] using hp, ?_,
        by simpa only [hnewNat] using hfitF,
        by simpa only [hphys, hlen] using hbudgetF, ?_⟩
      · rw [hm]
        funext a
        rw [Memory.perm_mapZero, Memory.perm_mapZero, hlen, hbrk, hperm]
      · rw [hlen, hbrk] at hT
        simpa only [emp_sepConj] using
          (sepConj_mono_left (Q := ((ctx + 920#64) ↦₆₄ s0.brk)) hT)
    · right
      exact ⟨by rwa [hbrk] at hx, hb.trans hbrk, hp.trans hphys, by rw [hm, hperm],
        by simpa only [emp_sepConj] using sepConj_mono_left hT⟩


end CaseStudies.AlloyRlp.Proofs.Raw
