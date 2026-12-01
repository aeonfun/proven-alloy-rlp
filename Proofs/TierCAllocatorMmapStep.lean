module

public import CaseStudies.AlloyRlp.Proofs.HeapExecution
public import VerifiedLibraries.Mallocng.Proofs.SyscallWrappersProof

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

/-- Actual anonymous RW mmap, including sanitization and the physical guard,
exposes physical conservation to the successful continuation. -/
theorem tierC_step_svc_mmap_anon_rw_physical {prog : Program} {target_pc : BitVec 64}
    {s : State} {P : SepProp} {post : State → SepProp → Prop} {oom : State → SepProp}
    {pc : BitVec 64} {len : Nat}
    (hpc : s.pc = pc) (hrun : s.status = .Running)
    (hfetch : prog.fetch pc = some (.system false 0#16))
    (hx8 : s.readReg64 .x8 = 222#64)
    (hprot : s.readReg64 .x2 = 3#64)
    (hflags : s.readReg64 .x3 = 0x22#64 ∨ s.readReg64 .x3 = 0x20022#64)
    (hoff : s.readReg64 .x5 = 0#64)
    (hlen_eq : pageAlignUp (s.readReg64 .x1).toNat = len) (hlen0 : 0 < len)
    (hok : ∀ (mb : BitVec 64) (m' : Memory),
      MMAP_MIN_ADDR ≤ mb.toNat → mb ≠ 0#64 → 4096 ∣ mb.toNat → mb.toNat + len ≤ 2 ^ 48 →
      len ≤ s.physMemAvail → m' = s.mem.mapZero mb len →
      physPlusRw ((((s.setPhysMemAvail (s.physMemAvail - len)).nextOracle.writeReg64 .x0 mb).setPC
          (pc + 4#64)).setMem m') = physPlusRw s →
      SepWP prog target_pc
        ((((s.setPhysMemAvail (s.physMemAvail - len)).nextOracle.writeReg64 .x0 mb).setPC
          (pc + 4#64)).setMem m')
        ((mb ↦ₛ List.replicate len 0#8) ∗ memMapped mb len ∗ P) post oom)
    (hoom : (sanitizeMmapAddr s.mem (s.oracle.mmap s.oracleIdx) len = none ∨
        s.physMemAvail < len) →
      ∀ R, (s.mem ⊨ P ∗ R) → (s.mem ⊨ oom (s.setStatus .OutOfMemory) ∗ R) := by
      intro _ _ hm; (try simp only [wp_unfold, Spec.allowOom] at hm ⊢)
      first | exact satisfies_true_sepConj hm | exact satisfies_true_sepConj_frame hm)
    (hProgSvc : prog.svc = Syscall.standard := by rfl) :
    SepWP prog target_pc s P post oom := by
  let _ := hx8
  refine SepWP.of_reaches_pc fun R hm => ?_
  apply reaches_pc_step hrun (hpc.symm ▸ hfetch)
  have hsvc : prog.evalInst (.system false 0#16) s = execMmap s := by
    rw [Program.evalInst_svc0, hProgSvc, evalSvc_standard]
    exact execSyscall_mmap s hx8
  rw [hsvc]
  have hphysical : physPlusRw (execMmap s) = physPlusRw s := by
    have heq := execSyscall_mmap s hx8
    rw [← heq]
    change physPlusRw (Syscall.standard s) = physPlusRw s
    rw [← evalSvc_standard]
    exact heap_physPlusRw_standardSvc s ⟨Or.inr (Or.inr (Or.inr (Or.inl hx8))),
      fun he => False.elim ((by decide : SYS_MMAP ≠ SYS_MPROTECT) (hx8.symm.trans he))⟩
  have hlen_ne : s.readReg64 .x1 ≠ 0#64 := by
    intro hz
    rw [hz] at hlen_eq
    simp only [BitVec.toNat_ofNat] at hlen_eq
    have : len = 0 := by simpa [pageAlignUp, PAGE_SIZE] using hlen_eq.symm
    omega
  cases hsan : sanitizeMmapAddr s.mem (s.oracle.mmap s.oracleIdx)
      (pageAlignUp (s.readReg64 .x1).toNat) with
  | some mb =>
    by_cases hphys : pageAlignUp (s.readReg64 .x1).toNat ≤ s.physMemAvail
    · have hmin := sanitizeMmapAddr_min hsan
      obtain ⟨hne, hal, hfit, hmap⟩ := sanitizeMmapAddr_spec hsan
      unfold USER_VA_LIMIT at hfit
      rw [execMmap_anon_sanitized_ok s hprot hflags hoff hlen_ne hsan hphys, hlen_eq]
      rw [hlen_eq] at hfit hmap hphys
      have hdvd : 4096 ∣ mb.toNat := by
        unfold PAGE_SIZE at hal; exact Nat.dvd_of_mod_eq_zero hal
      have hm'' : s.mem.mapZero mb len ⊨
          ((mb ↦ₛ List.replicate len 0#8) ∗ memMapped mb len ∗ P) ∗ R := by
        simpa only [sepConj_assoc] using Satisfies.mapZero_bytes_mapped hm hmap (by omega)
      have hst :
          ((((s.setMem (s.mem.mapZero mb len)).setPhysMemAvail (s.physMemAvail - len)).nextOracle
            ).writeReg64 .x0 mb).advancePC =
          ((((s.setPhysMemAvail (s.physMemAvail - len)).nextOracle.writeReg64 .x0 mb).setPC
            (pc + 4#64)).setMem (s.mem.mapZero mb len)) := by
        cases s; simp [State.setMem, State.setPhysMemAvail, State.nextOracle, State.writeReg64,
          State.advancePC, State.setPC] at hpc ⊢
        exact hpc
      rw [hst]
      rw [execMmap_anon_sanitized_ok s hprot hflags hoff hlen_ne hsan (by simpa only [hlen_eq] using hphys),
        hlen_eq, hst] at hphysical
      exact SepWP.to_reaches_pc (hok mb _ hmin hne hdvd hfit hphys rfl hphysical) hm''
    · rw [execMmap_anon_sanitized_oom s hprot hflags hoff hlen_ne hsan hphys]
      rw [hlen_eq] at hphys
      exact reaches_pc_oom rfl
        (by simpa [State.setStatus] using hoom (Or.inr (Nat.lt_of_not_le hphys)) R hm)
  | none =>
    rw [execMmap_anon_oom s hprot hflags hoff hlen_ne hsan]
    rw [hlen_eq] at hsan
    exact reaches_pc_oom rfl (by simpa [State.setStatus] using hoom (Or.inl hsan) R hm)


private theorem tierC_mmap_phys_nextOracle_comm (s : State) (n : Nat) (v pc : BitVec 64)
    (m : Memory) :
    (((s.setPhysMemAvail n).nextOracle.writeReg64 .x0 v).setPC pc).setMem m =
      (((s.nextOracle.writeReg64 .x0 v).setPC pc).setMem m).setPhysMemAvail n := by
  cases s; rfl

/-- Raw-length form used by the actual stock mmap wrapper. The conservation
fact includes exactly the page-rounded charge on the actual successful path. -/
theorem tierC_step_svc_mmap_rw_physical {prog : Program} {target_pc : BitVec 64}
    {s : State} {P : SepProp} {post : State → SepProp → Prop} {oom : State → SepProp}
    {pc : BitVec 64} {rawLen : Nat}
    (hpc : s.pc = pc) (hrun : s.status = .Running)
    (hfetch : prog.fetch pc = some (.system false 0#16))
    (hx8 : s.readReg64 .x8 = 222#64) (hprot : s.readReg64 .x2 = 3#64)
    (hflags : s.readReg64 .x3 = 0x22#64) (hoff : s.readReg64 .x5 = 0#64)
    (hlen : (s.readReg64 .x1).toNat = rawLen) (hpos : 0 < rawLen)
    (hok : ∀ (mb : BitVec 64),
      mb ≠ 0#64 → 4096 ∣ mb.toNat → mb.toNat + pageAlignUp rawLen ≤ 2 ^ 48 →
      physPlusRw
        ((((s.nextOracle.writeReg64 .x0 mb).setPC (pc + 4#64)).setMem
          (s.mem.mapZero mb (pageAlignUp rawLen))).setPhysMemAvail
          (s.physMemAvail - pageAlignUp rawLen)) = physPlusRw s →
      SepWP prog target_pc
        ((((s.nextOracle.writeReg64 .x0 mb).setPC (pc + 4#64)).setMem
          (s.mem.mapZero mb (pageAlignUp rawLen))).setPhysMemAvail
          (s.physMemAvail - pageAlignUp rawLen))
        ((mb ↦ₛ List.replicate (pageAlignUp rawLen) 0#8) ∗
          memMapped mb (pageAlignUp rawLen) ∗ P) post oom)
    (hoom : (MallocngSanitizedSvc Syscall.standard → MallocngNoGapOrPhys s (pageAlignUp rawLen)) →
      ∀ R, (s.mem ⊨ P ∗ R) → (s.mem ⊨ oom (s.setStatus .OutOfMemory) ∗ R))
    (hProgSvc : prog.svc = Syscall.standard := by rfl) :
    SepWP prog target_pc s P post oom := by
  have hlen_ne : s.readReg64 .x1 ≠ 0#64 := fun hz => by rw [hz, BitVec.toNat_ofNat] at hlen; omega
  refine tierC_step_svc_mmap_anon_rw_physical hpc hrun hfetch hx8 hprot (Or.inl hflags) hoff
    (by rw [hlen]) (pageAlignUp_pos_of_ne_zero (by omega))
    (fun mb m' _ hne hdvd hfit _ hm' hphysical => ?_) (fun hcase => hoom fun hSan => ?_)
    hProgSvc
  · subst hm'
    rw [tierC_mmap_phys_nextOracle_comm] at hphysical ⊢
    exact hok mb hne hdvd hfit hphysical
  · rcases hcase with hsan | hphys
    · have hsan' : sanitizeMmapAddr s.mem (s.oracle.mmap s.oracleIdx)
          (pageAlignUp (s.readReg64 .x1).toNat) = none := by rw [hlen]; exact hsan
      have h := hSan s hrun hx8 (Or.inr hprot) hflags hoff hlen_ne (by
        rw [(mallocngSvcValid_standard s).2.2.1 hx8, execMmap_anon_oom s hprot (Or.inl hflags) hoff hlen_ne hsan']; rfl)
      rwa [hlen] at h
    · exact Or.inr hphys


/-- Actual anonymous PROT_NONE reserve, with exact physical conservation
on successful sanitized mapping and the genuine terminal no-gap outcome. -/
theorem tierC_step_svc_mmap_reserve_fresh_physical {prog : Program} {target_pc : BitVec 64}
    {s : State} {P : SepProp} {post : State → SepProp → Prop} {oom : State → SepProp}
    {pc : BitVec 64} {len : Nat}
    (hpc : s.pc = pc) (hrun : s.status = .Running)
    (hfetch : prog.fetch pc = some (.system false 0#16))
    (hx8 : s.readReg64 .x8 = 222#64)
    (hprot : s.readReg64 .x2 = 0#64)
    (hflags : s.readReg64 .x3 = 0x22#64 ∨ s.readReg64 .x3 = 0x20022#64)
    (hoff : s.readReg64 .x5 = 0#64)
    (hlen_eq : pageAlignUp (s.readReg64 .x1).toNat = len) (hlen0 : 0 < len)
    (hok : ∀ (mb : BitVec 64) (m' : Memory),
      MMAP_MIN_ADDR ≤ mb.toNat → mb ≠ 0#64 → 4096 ∣ mb.toNat → mb.toNat + len ≤ 2 ^ 48 →
      s.mem.canMap mb len = true →
      m' = (s.mem.mapZero mb len).setPermNonFrozen mb len Perm.protNone →
      physPlusRw (((s.nextOracle.writeReg64 .x0 mb).setPC (pc + 4#64)).setMem m') = physPlusRw s →
      SepWP prog target_pc
        (((s.nextOracle.writeReg64 .x0 mb).setPC (pc + 4#64)).setMem m')
        ((mb ↦ₙ List.replicate len 0#8) ∗ memMapped mb len ∗ P) post oom)
    (hoom : sanitizeMmapAddr s.mem (s.oracle.mmap s.oracleIdx) len = none →
      ∀ R, (s.mem ⊨ P ∗ R) → (s.mem ⊨ oom (s.setStatus .OutOfMemory) ∗ R) := by
      intro _ _ hm; (try simp only [wp_unfold, Spec.allowOom] at hm ⊢)
      first | exact satisfies_true_sepConj hm | exact satisfies_true_sepConj_frame hm)
    (hProgSvc : prog.svc = Syscall.standard := by rfl) :
    SepWP prog target_pc s P post oom := by
  let _ := hx8
  refine SepWP.of_reaches_pc fun R hm => ?_
  apply reaches_pc_step hrun (hpc.symm ▸ hfetch)
  have hsvc : prog.evalInst (.system false 0#16) s = execMmap s := by
    rw [Program.evalInst_svc0, hProgSvc, evalSvc_standard]
    exact execSyscall_mmap s hx8
  rw [hsvc]
  have hphysical : physPlusRw (execMmap s) = physPlusRw s := by
    rw [← execSyscall_mmap s hx8]
    change physPlusRw (Syscall.standard s) = physPlusRw s
    rw [← evalSvc_standard]
    exact heap_physPlusRw_standardSvc s ⟨Or.inr (Or.inr (Or.inr (Or.inl hx8))),
      fun he => False.elim ((by decide : SYS_MMAP ≠ SYS_MPROTECT) (hx8.symm.trans he))⟩
  have hlen_ne : s.readReg64 .x1 ≠ 0#64 := by
    intro hz
    rw [hz] at hlen_eq
    simp only [BitVec.toNat_ofNat] at hlen_eq
    have : len = 0 := by simpa [pageAlignUp, PAGE_SIZE] using hlen_eq.symm
    omega
  cases hsan : sanitizeMmapAddr s.mem (s.oracle.mmap s.oracleIdx)
      (pageAlignUp (s.readReg64 .x1).toNat) with
  | some mb =>
    have hmin := sanitizeMmapAddr_min hsan
    obtain ⟨hne, hal, hfit, hmap⟩ := sanitizeMmapAddr_spec hsan
    unfold USER_VA_LIMIT at hfit
    rw [execMmap_anon_protNone_sanitized_ok s hprot hflags hoff hlen_ne hsan, hlen_eq]
    rw [hlen_eq] at hfit hmap
    have hdvd : 4096 ∣ mb.toNat := by
      unfold PAGE_SIZE at hal; exact Nat.dvd_of_mod_eq_zero hal
    have hm' := Satisfies.mapZeroProtNone_mapped hm hmap (by omega)
    have hm'' : ((s.mem.mapZero mb len).setPermNonFrozen mb len Perm.protNone) ⊨
        ((mb ↦ₙ List.replicate len 0#8) ∗ memMapped mb len ∗ P) ∗ R := by
      simpa only [sepConj_assoc] using hm'
    have hst :
        (((s.setMem ((s.mem.mapZero mb len).setPermNonFrozen mb len Perm.protNone)).nextOracle
          ).writeReg64 .x0 mb).advancePC =
        (((s.nextOracle.writeReg64 .x0 mb).setPC (pc + 4#64)).setMem
          ((s.mem.mapZero mb len).setPermNonFrozen mb len Perm.protNone)) := by
      cases s; simp [State.setMem, State.nextOracle, State.writeReg64, State.advancePC,
        State.setPC] at hpc ⊢
      exact hpc
    rw [hst]
    rw [execMmap_anon_protNone_sanitized_ok s hprot hflags hoff hlen_ne hsan,
      hlen_eq, hst] at hphysical
    exact SepWP.to_reaches_pc (hok mb _ hmin hne hdvd hfit hmap rfl hphysical) hm''
  | none =>
    rw [execMmap_anon_protNone_oom s hprot hflags hoff hlen_ne hsan]
    rw [hlen_eq] at hsan
    exact reaches_pc_oom rfl (by simpa [State.setStatus] using hoom hsan R hm)


theorem tierC_step_svc_mmap_reserve_physical {prog : Program} {target_pc : BitVec 64}
    {s : State} {P : SepProp} {post : State → SepProp → Prop} {oom : State → SepProp}
    {pc : BitVec 64} {len : Nat}
    (hpc : s.pc = pc) (hrun : s.status = .Running)
    (hfetch : prog.fetch pc = some (.system false 0#16))
    (hx8 : s.readReg64 .x8 = 222#64)
    (hprot : s.readReg64 .x2 = 0#64)
    (hflags : s.readReg64 .x3 = 0x22#64 ∨ s.readReg64 .x3 = 0x20022#64)
    (hoff : s.readReg64 .x5 = 0#64)
    (hlen_eq : pageAlignUp (s.readReg64 .x1).toNat = len) (hlen0 : 0 < len)
    (hok : ∀ (mb : BitVec 64) (m' : Memory),
      MMAP_MIN_ADDR ≤ mb.toNat → mb ≠ 0#64 → 4096 ∣ mb.toNat → mb.toNat + len ≤ 2 ^ 48 →
      m' = (s.mem.mapZero mb len).setPermNonFrozen mb len Perm.protNone →
      physPlusRw (((s.nextOracle.writeReg64 .x0 mb).setPC (pc + 4#64)).setMem m') = physPlusRw s →
      SepWP prog target_pc
        (((s.nextOracle.writeReg64 .x0 mb).setPC (pc + 4#64)).setMem m')
        ((mb ↦ₙ List.replicate len 0#8) ∗ memMapped mb len ∗ P) post oom)
    (hoom : sanitizeMmapAddr s.mem (s.oracle.mmap s.oracleIdx) len = none →
      ∀ R, (s.mem ⊨ P ∗ R) → (s.mem ⊨ oom (s.setStatus .OutOfMemory) ∗ R) := by
      intro _ _ hm; (try simp only [wp_unfold, Spec.allowOom] at hm ⊢)
      first | exact satisfies_true_sepConj hm | exact satisfies_true_sepConj_frame hm)
    (hProgSvc : prog.svc = Syscall.standard := by rfl) :
    SepWP prog target_pc s P post oom := by
  exact tierC_step_svc_mmap_reserve_fresh_physical hpc hrun hfetch hx8 hprot hflags hoff
    hlen_eq hlen0 (fun mb m' hmin hne hal hfit _ hm hc => hok mb m' hmin hne hal hfit hm hc)
    hoom hProgSvc


/-- Actual MAP_FIXED decommit, with the exact writable-byte refund and
physical conservation. No physical reserve is needed for decommit. -/
theorem tierC_step_svc_mmap_decommit_physical {prog : Program} {target_pc : BitVec 64}
    {s : State} {P : SepProp} {post : State → SepProp → Prop} {oom : State → SepProp}
    {pc addr : BitVec 64} {len : Nat}
    (hpc : s.pc = pc) (hrun : s.status = .Running)
    (hfetch : prog.fetch pc = some (.system false 0#16))
    (hx8 : s.readReg64 .x8 = 222#64) (haddr : s.readReg64 .x0 = addr)
    (hprot : s.readReg64 .x2 = 0#64) (hflags : s.readReg64 .x3 = 0x32#64)
    (hoff : s.readReg64 .x5 = 0#64) (hlen_eq : (s.readReg64 .x1).toNat = len)
    (hlen0 : 0 < len) (hlen4096 : 4096 ∣ len)
    (hal : 4096 ∣ addr.toNat) (hmin : Arm64.MMAP_MIN_ADDR ≤ addr.toNat)
    (hfit : addr.toNat + len ≤ 2 ^ 48)
    (hok : ∀ m' : Memory,
      m' = ((s.mem.unmapNonFrozen addr len).mapZero addr len).setPermNonFrozen addr len
        Perm.protNone →
      physPlusRw ((((s.setPhysMemAvail (s.physMemAvail + len)).writeReg64 .x0 addr).setPC
          (pc + 4#64)).setMem m') = physPlusRw s →
      SepWP prog target_pc
        ((((s.setPhysMemAvail (s.physMemAvail + len)).writeReg64 .x0 addr).setPC
          (pc + 4#64)).setMem m')
        ((addr ↦ₙ List.replicate len 0#8) ∗ P) post oom)
    (hProgSvc : prog.svc = Syscall.standard := by rfl) :
    SepWP prog target_pc s (memRegion addr len ∗ P) post oom := by
  have hsvc : prog.evalInst (.system false 0#16) s = execMmap s := by
    rw [Program.evalInst_svc0, hProgSvc, evalSvc_standard]
    exact execSyscall_mmap s hx8
  have hphysical : physPlusRw (execMmap s) = physPlusRw s := by
    rw [← execSyscall_mmap s hx8]
    change physPlusRw (Syscall.standard s) = physPlusRw s
    rw [← evalSvc_standard]
    exact heap_physPlusRw_standardSvc s ⟨Or.inr (Or.inr (Or.inr (Or.inl hx8))),
      fun he => False.elim ((by decide : SYS_MMAP ≠ SYS_MPROTECT) (hx8.symm.trans he))⟩
  subst hlen_eq haddr
  refine SepWP.of_reaches_pc fun R hm => ?_
  apply reaches_pc_step hrun (hpc.symm ▸ hfetch)
  rw [hsvc]
  have hlen_ne : s.readReg64 .x1 ≠ 0#64 := by
    intro h; rw [h] at hlen0; contradiction
  have halign : pageAlignUp (s.readReg64 .x1).toNat = (s.readReg64 .x1).toNat :=
    pageAlignUp_of_dvd hlen4096
  have hm' : s.mem ⊨ memRegion (s.readReg64 .x0) (s.readReg64 .x1).toNat ∗ (P ∗ R) := by
    rw [← sepConj_assoc]; exact hm
  have hrw : s.mem.RW (s.readReg64 .x0) (s.readReg64 .x1).toNat :=
    (IsBlock.memRegion _ _).rw hm'
  have hfrz := hrw.allPerm_not_frozen (by omega)
  have hcnt := Satisfies.countRw_eq_of_memRegion hm'
  rw [execMmap_fixed_protNone_ok s hprot hflags hoff hlen_ne
    (by unfold PAGE_SIZE; exact Nat.mod_eq_zero_of_dvd hal)
    hmin (by rw [halign]; exact hfit) (by rw [halign]; exact hfrz), halign, hcnt]
  have hlen64 : (s.readReg64 .x1).toNat ≤ 2 ^ 64 := Nat.le_of_lt (s.readReg64 .x1).isLt
  have hst :
      (((s.setMem (((s.mem.unmapNonFrozen (s.readReg64 .x0) (s.readReg64 .x1).toNat).mapZero
          (s.readReg64 .x0) (s.readReg64 .x1).toNat).setPermNonFrozen (s.readReg64 .x0)
          (s.readReg64 .x1).toNat Perm.protNone)).setPhysMemAvail
          (s.physMemAvail + (s.readReg64 .x1).toNat)).writeReg64 .x0 (s.readReg64 .x0)).advancePC =
      ((((s.setPhysMemAvail (s.physMemAvail + (s.readReg64 .x1).toNat)).writeReg64
          .x0 (s.readReg64 .x0)).setPC (pc + 4#64)).setMem
        (((s.mem.unmapNonFrozen (s.readReg64 .x0) (s.readReg64 .x1).toNat).mapZero
          (s.readReg64 .x0) (s.readReg64 .x1).toNat).setPermNonFrozen (s.readReg64 .x0)
          (s.readReg64 .x1).toNat Perm.protNone)) := by
    cases s; simp [State.setMem, State.setPhysMemAvail, State.writeReg64, State.advancePC,
      State.setPC] at hpc ⊢
    exact hpc
  rw [hst]
  have hm_final := Satisfies.mmapFixedProtNone_owned hm' hlen64
  rw [execMmap_fixed_protNone_ok s hprot hflags hoff hlen_ne
    (by unfold PAGE_SIZE; exact Nat.mod_eq_zero_of_dvd hal)
    hmin (by rw [halign]; exact hfit) (by rw [halign]; exact hfrz), halign, hcnt, hst] at hphysical
  exact SepWP.to_reaches_pc (hok _ rfl hphysical) (by simpa only [sepConj_assoc, State.setMem] using hm_final)

private theorem tierC_mmap_phys_comm (s : State) (n : Nat) (v pc : BitVec 64) (m : Memory) :
    (((s.setPhysMemAvail n).writeReg64 .x0 v).setPC pc).setMem m =
      (((s.writeReg64 .x0 v).setPC pc).setMem m).setPhysMemAvail n := by
  cases s; rfl

/-- Initialized-byte form consumed by the extracted decommit wrapper. -/
theorem tierC_step_svc_mmap_fixed_protNone_physical {prog : Program} {target_pc : BitVec 64}
    {s : State} {P : SepProp} {post : State → SepProp → Prop} {oom : State → SepProp}
    {pc addr : BitVec 64} {bs : List (BitVec 8)} {len : Nat}
    (hpc : s.pc = pc) (hrun : s.status = .Running)
    (hfetch : prog.fetch pc = some (.system false 0#16))
    (hx8 : s.readReg64 .x8 = 222#64) (haddr : s.readReg64 .x0 = addr)
    (hlen : (s.readReg64 .x1).toNat = len) (hprot : s.readReg64 .x2 = 0#64)
    (hflags : s.readReg64 .x3 = 0x32#64) (hoff : s.readReg64 .x5 = 0#64)
    (hbs : bs.length = len) (hpos : 0 < len) (hl_al : 4096 ∣ len)
    (hmin : 65536 ≤ addr.toNat) (ha_al : 4096 ∣ addr.toNat) (hfit : addr.toNat + len ≤ 2 ^ 48)
    (hok : s.mem.allPerm (·.mapped) addr len = true →
      physPlusRw
        ((((s.writeReg64 .x0 addr).setPC (pc + 4#64)).setMem
          (((s.mem.unmapNonFrozen addr len).mapZero addr len).setPermNonFrozen
            addr len Perm.protNone)).setPhysMemAvail
          (s.physMemAvail + s.mem.countRw addr len)) = physPlusRw s →
      SepWP prog target_pc
        ((((s.writeReg64 .x0 addr).setPC (pc + 4#64)).setMem
          (((s.mem.unmapNonFrozen addr len).mapZero addr len).setPermNonFrozen
            addr len Perm.protNone)).setPhysMemAvail
          (s.physMemAvail + s.mem.countRw addr len))
        ((addr ↦ₙ List.replicate len 0#8) ∗ P) post oom)
    (hProgSvc : prog.svc = Syscall.standard := by rfl) :
    SepWP prog target_pc s ((addr ↦ₛ bs) ∗ P) post oom := by
  apply SepWP.of_reaches_pc; intro R hm
  have hm_assoc : s.mem ⊨ (addr ↦ₛ bs) ∗ (P ∗ R) := by simpa [sepConj_assoc] using hm
  have hmap : s.mem.allPerm (·.mapped) addr len = true := by
    rw [← hbs]; exact Satisfies.allPerm_mapped_of_pointsToBytes hm_assoc
  have hreg : s.mem ⊨ memRegion addr len ∗ (P ∗ R) := by
    have h1 := Satisfies.mono (sepConj_mono_left
      ((IsBlock.pointsToBytes addr bs).entails (IsBlock.memRegion addr _) fun _ _ => trivial)) hm_assoc
    rwa [hbs] at h1
  have hcnt : s.mem.countRw addr len = len := Satisfies.countRw_eq_of_memRegion hreg
  refine SepWP.to_reaches_pc ?_ (by rw [← sepConj_assoc] at hreg; exact hreg)
  refine tierC_step_svc_mmap_decommit_physical hpc hrun hfetch hx8 haddr hprot hflags hoff hlen hpos
    hl_al ha_al hmin hfit (fun m' hm' hphysical => ?_) hProgSvc
  subst hm'
  rw [tierC_mmap_phys_comm] at hphysical ⊢
  have h := hok hmap
  rw [hcnt] at h
  exact h hphysical


end CaseStudies.AlloyRlp.Proofs
