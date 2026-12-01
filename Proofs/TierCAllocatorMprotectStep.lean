module

public import CaseStudies.AlloyRlp.Proofs.HeapExecution
public import VerifiedLibraries.Mallocng.Proofs.SyscallWrappersProof

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

/-- The actual RW-mprotect step exposes exact physical conservation to its
success continuation. The fact is derived from the real standard handler,
including its physical guard; it is never an allocation-success premise. -/
theorem tierC_step_svc_mprotect_rw_physical {prog : Program} {target_pc : BitVec 64}
    {s : State} {P : SepProp} {post : State → SepProp → Prop} {oom : State → SepProp}
    {pc addr : BitVec 64} {bs : List (BitVec 8)} {len : Nat}
    (hpc : s.pc = pc) (hrun : s.status = .Running)
    (hfetch : prog.fetch pc = some (.system false 0#16))
    (hx8 : s.readReg64 .x8 = 226#64) (haddr : s.readReg64 .x0 = addr)
    (hlen : (s.readReg64 .x1).toNat = len) (hprot : s.readReg64 .x2 = 3#64)
    (hbs : bs.length = len) (hpos : 0 < len) (hl_al : 4096 ∣ len) (ha_al : 4096 ∣ addr.toNat)
    (hfit : addr.toNat + len ≤ 2 ^ 48)
    (hok : physPlusRw
      ((((s.writeReg64 .x0 0#64).setPC (pc + 4#64)).setMem
        (s.mem.setPermNonFrozen addr len Perm.rw)).setPhysMemAvail
        (s.physMemAvail - (len - s.mem.countRw addr len))) = physPlusRw s →
      SepWP prog target_pc
      ((((s.writeReg64 .x0 0#64).setPC (pc + 4#64)).setMem
        (s.mem.setPermNonFrozen addr len Perm.rw)).setPhysMemAvail
        (s.physMemAvail - (len - s.mem.countRw addr len)))
      ((addr ↦ₛ bs) ∗ P) post oom)
    (hoom : s.physMemAvail < len →
      ∀ R, (s.mem ⊨ ((addr ↦ₙ bs) ∗ P) ∗ R) → (s.mem ⊨ oom (s.setStatus .OutOfMemory) ∗ R))
    (hProgSvc : prog.svc = Syscall.standard := by rfl) :
    SepWP prog target_pc s ((addr ↦ₙ bs) ∗ P) post oom := by
  apply SepWP.of_reaches_pc; intro R hm
  apply reaches_pc_step hrun (hpc.symm ▸ hfetch)
  have hsvc_eq : Syscall.standard s = execMprotect s := (mallocngSvcValid_standard s).2.2.2.1 hx8 hprot
  have hal_mod : (s.readReg64 .x0).toNat % PAGE_SIZE = 0 := by
    rw [haddr]; unfold PAGE_SIZE; exact Nat.mod_eq_zero_of_dvd ha_al
  have hlen_ne : s.readReg64 .x1 ≠ 0#64 := fun hz => by rw [hz, BitVec.toNat_ofNat] at hlen; omega
  have halign : pageAlignUp (s.readReg64 .x1).toNat = len := by
    rw [hlen]; exact pageAlignUp_of_dvd hl_al
  have hm_assoc : s.mem ⊨ (addr ↦ₙ bs) ∗ (P ∗ R) := by simpa [sepConj_assoc] using hm
  have hfrz : s.mem.allPerm (fun p => !p.frozen) (s.readReg64 .x0)
      (pageAlignUp (s.readReg64 .x1).toNat) = true := by
    rw [haddr, halign, ← hbs]; exact Satisfies.allPerm_not_frozen_of_pointsToBytesProtNone hm_assoc
  have hmap : s.mem.allPerm (·.mapped) (s.readReg64 .x0)
      (pageAlignUp (s.readReg64 .x1).toNat) = true := by
    rw [haddr, halign, ← hbs]; exact Satisfies.allPerm_mapped_of_pointsToBytesProtNone hm_assoc
  by_cases hphys : pageAlignUp (s.readReg64 .x1).toNat -
      s.mem.countRw (s.readReg64 .x0) (pageAlignUp (s.readReg64 .x1).toNat) ≤ s.physMemAvail
  · have hexec : execMprotect s =
        (((s.setMem (s.mem.setPermNonFrozen addr len Perm.rw)).setPhysMemAvail
          (s.physMemAvail - (len - s.mem.countRw addr len))).writeReg64 .x0 0#64).advancePC := by
      simpa [haddr, halign, hprot] using
        execMprotect_ok s (Or.inr hprot) hal_mod hlen_ne (by rwa [haddr, halign]) hfrz hmap
          (fun _ => hphys)
    have heval : prog.evalInst (.system false 0#16) s = execMprotect s := by
      rw [evalInst_svc0_prog hProgSvc]
      · exact hsvc_eq
      · rw [hsvc_eq, hexec]; simp only [arm64_norm]
        exact fun a ha => Memory.keepsFrozen_setPermNonFrozen _ _ _ _ a ha
      · rw [hsvc_eq, hexec]; simp [arm64_norm]
      · rw [hsvc_eq, hexec]; simp [arm64_norm]
    have hconserve : physPlusRw (execMprotect s) = physPlusRw s := by
      rw [← hsvc_eq, ← evalSvc_standard]
      exact heap_physPlusRw_standardSvc s ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hx8)))), fun _ => hprot⟩
    rw [heval, hexec]
    have hm' : s.mem.setPermNonFrozen addr len Perm.rw ⊨ ((addr ↦ₛ bs) ∗ P) ∗ R := by
      have hm1 := Satisfies.setPermRw_of_pointsToBytesProtNone hm_assoc
      rw [hbs] at hm1; simpa [sepConj_assoc] using hm1
    have hst : (((s.setMem (s.mem.setPermNonFrozen addr len Perm.rw)).setPhysMemAvail
          (s.physMemAvail - (len - s.mem.countRw addr len))).writeReg64 .x0 0#64).advancePC =
        ((((s.writeReg64 .x0 0#64).setPC (pc + 4#64)).setMem
          (s.mem.setPermNonFrozen addr len Perm.rw)).setPhysMemAvail
          (s.physMemAvail - (len - s.mem.countRw addr len))) := by
      cases s; simp [State.setMem, State.setPhysMemAvail, State.writeReg64, State.advancePC, State.setPC] at hpc ⊢
      exact hpc
    rw [hexec, hst] at hconserve
    rw [hst]; exact SepWP.to_reaches_pc (hok hconserve) hm'
  · have hexec : execMprotect s = s.setStatus .OutOfMemory :=
      execMprotect_rw_oom s hprot hal_mod hlen_ne (by rwa [haddr, halign]) hfrz hmap hphys
    have heval : prog.evalInst (.system false 0#16) s = execMprotect s := by
      rw [evalInst_svc0_prog hProgSvc]
      · exact hsvc_eq
      · rw [hsvc_eq, hexec]; exact Memory.KeepsFrozen.refl _
      · rw [hsvc_eq, hexec]; rfl
      · rw [hsvc_eq, hexec]; rfl
    rw [heval, hexec]
    rw [haddr, halign] at hphys
    exact reaches_pc_oom rfl (by simpa [State.setStatus] using hoom (by omega) R hm)


end CaseStudies.AlloyRlp.Proofs
