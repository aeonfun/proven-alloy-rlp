module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawMprotectPhysical
import all ProofLib.SepLogic.WP.SyscallsMmap
import all VerifiedLibraries.Mallocng.Proofs.SyscallWrappersProof

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

/-- The real anonymous-mmap rule, retaining the sanitizer's proved fresh-range
fact and the physical budget at the call. No success or freshness assumption
is required: failure still executes the actual terminal OOM branch. -/
theorem raw_step_svc_mmap_anon_rw {prog : Program} {target_pc : BitVec 64}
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
      len ≤ s.physMemAvail → s.mem.canMap mb len = true → m' = s.mem.mapZero mb len →
      SepWP prog target_pc
        ((((s.setPhysMemAvail (s.physMemAvail - len)).nextOracle.writeReg64 .x0 mb).setPC
          (pc + 4#64)).setMem m')
        ((mb ↦ₛ List.replicate len 0#8) ∗ memMapped mb len ∗ P) post oom)
    (hoom : (sanitizeMmapAddr s.mem (s.oracle.mmap s.oracleIdx) len = none ∨
        s.physMemAvail < len) →
      ∀ R, (s.mem ⊨ P ∗ R) → (s.mem ⊨ oom (s.setStatus .OutOfMemory) ∗ R) := by
      intro _ _ hm; (try simp only [wp_unfold, Spec.allowOom] at hm ⊢)
      first | exact satisfies_true_sepConj hm | exact satisfies_true_sepConj_frame hm)
    (hsvc : prog.evalInst (.system false 0#16) s = execMmap s := by
      simp [wp_norm, arm64_norm, Reg.x8, *]) :
    SepWP prog target_pc s P post oom := by
  let _ := hx8
  refine SepWP.of_reaches_pc fun R hm => ?_
  apply reaches_pc_step hrun (hpc.symm ▸ hfetch)
  rw [hsvc]
  have hlen_ne := readReg64_x1_ne_zero_of_pageAlignUp hlen_eq hlen0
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
      exact SepWP.to_reaches_pc (hok mb _ hmin hne hdvd hfit hphys hmap rfl) hm''
    · rw [execMmap_anon_sanitized_oom s hprot hflags hoff hlen_ne hsan hphys]
      rw [hlen_eq] at hphys
      exact reaches_pc_oom rfl
        (by simpa [State.setStatus] using hoom (Or.inr (Nat.lt_of_not_le hphys)) R hm)
  | none =>
    rw [execMmap_anon_oom s hprot hflags hoff hlen_ne hsan]
    rw [hlen_eq] at hsan
    exact reaches_pc_oom rfl (by simpa [State.setStatus] using hoom (Or.inl hsan) R hm)

theorem raw_step_svc_mmap_rw_rawLen {prog : Program} {svc : State → State}
    (hSvc : MallocngSvcValid svc) {target_pc : BitVec 64}
    {s : State} {P : SepProp} {post : State → SepProp → Prop} {oom : State → SepProp}
    {pc : BitVec 64} {rawLen : Nat}
    (hpc : s.pc = pc) (hrun : s.status = .Running)
    (hfetch : prog.fetch pc = some (.system false 0#16))
    (hx8 : s.readReg64 .x8 = 222#64) (hprot : s.readReg64 .x2 = 3#64)
    (hflags : s.readReg64 .x3 = 0x22#64) (hoff : s.readReg64 .x5 = 0#64)
    (hlen : (s.readReg64 .x1).toNat = rawLen) (hpos : 0 < rawLen)
    (hok : ∀ (mb : BitVec 64),
      mb ≠ 0#64 → 4096 ∣ mb.toNat → mb.toNat + pageAlignUp rawLen ≤ 2 ^ 48 →
      pageAlignUp rawLen ≤ s.physMemAvail → s.mem.canMap mb (pageAlignUp rawLen) = true →
      SepWP prog target_pc
        ((((s.nextOracle.writeReg64 .x0 mb).setPC (pc + 4#64)).setMem
          (s.mem.mapZero mb (pageAlignUp rawLen))).setPhysMemAvail
          (s.physMemAvail - pageAlignUp rawLen))
        ((mb ↦ₛ List.replicate (pageAlignUp rawLen) 0#8) ∗
          memMapped mb (pageAlignUp rawLen) ∗ P) post oom)
    (hoom : (MallocngSanitizedSvc svc → MallocngNoGapOrPhys s (pageAlignUp rawLen)) →
      ∀ R, (s.mem ⊨ P ∗ R) → (s.mem ⊨ oom (s.setStatus .OutOfMemory) ∗ R))
    (hProgSvc : prog.svc = svc := by rfl) :
    SepWP prog target_pc s P post oom := by
  have hlen_ne : s.readReg64 .x1 ≠ 0#64 := fun hz => by rw [hz, BitVec.toNat_ofNat] at hlen; omega
  refine raw_step_svc_mmap_anon_rw hpc hrun hfetch hx8 hprot (Or.inl hflags) hoff
    (by rw [hlen]) (pageAlignUp_pos_of_ne_zero (by omega))
    (fun mb m' _ hne hdvd hfit hphys hmap hm' => ?_) (fun hcase => hoom fun hSan => ?_)
    (evalInst_svc0_execMmap hSvc hx8 hProgSvc)
  · subst hm'
    rw [state_setPhysMemAvail_nextOracle_comm]
    exact hok mb hne hdvd hfit hphys hmap
  · rcases hcase with hsan | hphys
    · have hsan' : sanitizeMmapAddr s.mem (s.oracle.mmap s.oracleIdx)
          (pageAlignUp (s.readReg64 .x1).toNat) = none := by rw [hlen]; exact hsan
      have h := hSan s hrun hx8 (Or.inr hprot) hflags hoff hlen_ne (by
        rw [(hSvc s).2.2.1 hx8, execMmap_anon_oom s hprot (Or.inl hflags) hoff hlen_ne hsan']; rfl)
      rwa [hlen] at h
    · exact Or.inr hphys


theorem raw_step_svc_mmap_anon_reserve {prog : Program} {target_pc : BitVec 64}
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
      s.mem.canMap mb len = true → m' = (s.mem.mapZero mb len).setPermNonFrozen mb len Perm.protNone →
      SepWP prog target_pc
        (((s.nextOracle.writeReg64 .x0 mb).setPC (pc + 4#64)).setMem m')
        ((mb ↦ₙ List.replicate len 0#8) ∗ memMapped mb len ∗ P) post oom)
    (hoom : sanitizeMmapAddr s.mem (s.oracle.mmap s.oracleIdx) len = none →
      ∀ R, (s.mem ⊨ P ∗ R) → (s.mem ⊨ oom (s.setStatus .OutOfMemory) ∗ R) := by
      intro _ _ hm; (try simp only [wp_unfold, Spec.allowOom] at hm ⊢)
      first | exact satisfies_true_sepConj hm | exact satisfies_true_sepConj_frame hm)
    (hsvc : prog.evalInst (.system false 0#16) s = execMmap s := by
      simp [wp_norm, arm64_norm, Reg.x8, *]) :
    SepWP prog target_pc s P post oom := by
  let _ := hx8
  refine SepWP.of_reaches_pc fun R hm => ?_
  apply reaches_pc_step hrun (hpc.symm ▸ hfetch)
  rw [hsvc]
  have hlen_ne := readReg64_x1_ne_zero_of_pageAlignUp hlen_eq hlen0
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
    exact SepWP.to_reaches_pc (hok mb _ hmin hne hdvd hfit hmap rfl) hm''
  | none =>
    rw [execMmap_anon_protNone_oom s hprot hflags hoff hlen_ne hsan]
    rw [hlen_eq] at hsan
    exact reaches_pc_oom rfl (by simpa [State.setStatus] using hoom hsan R hm)


end CaseStudies.AlloyRlp.Proofs.Raw
