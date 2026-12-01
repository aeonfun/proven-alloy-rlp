module

public import CaseStudies.AlloyRlp.Proofs.HeapExecution
public import VerifiedLibraries.Mallocng.Proofs.SyscallWrappersProof

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

/-- The actual standard munmap step exposes exact physical conservation,
including the actual RW-byte refund and all frozen-byte behavior. -/
theorem tierC_step_svc_munmap_physical {prog : Program} {target_pc : BitVec 64}
    {s : State} {P : SepProp} {post : State → SepProp → Prop} {oom : State → SepProp}
    {pc addr : BitVec 64} {rawLen : Nat}
    (hpc : s.pc = pc) (hrun : s.status = .Running)
    (hfetch : prog.fetch pc = some (.system false 0#16))
    (hx8 : s.readReg64 .x8 = 215#64) (haddr : s.readReg64 .x0 = addr)
    (hlen : (s.readReg64 .x1).toNat = rawLen) (hpos : 0 < rawLen)
    (hal : 4096 ∣ addr.toNat) (hfit : addr.toNat + pageAlignUp rawLen ≤ 2 ^ 48)
    (hok : physPlusRw
      ((((s.writeReg64 .x0 0#64).setPC (pc + 4#64)).setMem
        (s.mem.unmapNonFrozen addr (pageAlignUp rawLen))).setPhysMemAvail
        (s.physMemAvail + s.mem.countRw addr (pageAlignUp rawLen))) = physPlusRw s →
      SepWP prog target_pc
      ((((s.writeReg64 .x0 0#64).setPC (pc + 4#64)).setMem
        (s.mem.unmapNonFrozen addr (pageAlignUp rawLen))).setPhysMemAvail
        (s.physMemAvail + s.mem.countRw addr (pageAlignUp rawLen)))
      P post oom)
    (hProgSvc : prog.svc = Syscall.standard := by rfl) :
    SepWP prog target_pc s
      (memRegion addr (pageAlignUp rawLen) ∗ memMapped addr (pageAlignUp rawLen) ∗ P) post oom := by
  apply SepWP.of_reaches_pc; intro R hm
  apply reaches_pc_step hrun (hpc.symm ▸ hfetch)
  have hsvc_eq : Syscall.standard s = execMunmap s := (mallocngSvcValid_standard s).2.1 hx8
  have hal_mod : (s.readReg64 .x0).toNat % PAGE_SIZE = 0 := by
    rw [haddr]; unfold PAGE_SIZE; exact Nat.mod_eq_zero_of_dvd hal
  have hlen_ne : s.readReg64 .x1 ≠ 0#64 := fun hz => by rw [hz, BitVec.toNat_ofNat] at hlen; omega
  have hm_assoc : s.mem ⊨ memRegion addr (pageAlignUp rawLen) ∗
      (memMapped addr (pageAlignUp rawLen) ∗ (P ∗ R)) := by simpa [sepConj_assoc] using hm
  have hfrz : s.mem.allPerm (fun p => !p.frozen) (s.readReg64 .x0)
      (pageAlignUp (s.readReg64 .x1).toNat) = true := by
    rw [haddr, hlen]; exact Satisfies.allPerm_not_frozen_of_memRegion hm_assoc
  have hexec : execMunmap s =
      (((s.setMem (s.mem.unmapNonFrozen addr (pageAlignUp rawLen))).setPhysMemAvail
        (s.physMemAvail + s.mem.countRw addr (pageAlignUp rawLen))).writeReg64 .x0 0#64).advancePC := by
    simpa [haddr, hlen] using execMunmap_ok s hal_mod hlen_ne (by rwa [haddr, hlen]) hfrz
  have heval : prog.evalInst (.system false 0#16) s = execMunmap s := by
    rw [evalInst_svc0_prog hProgSvc]
    · exact hsvc_eq
    · rw [hsvc_eq, hexec]; simp only [arm64_norm]; exact fun a ha => Memory.keepsFrozen_unmapNonFrozen _ _ _ a ha
    · rw [hsvc_eq, hexec]; simp [arm64_norm]
    · rw [hsvc_eq, hexec]; simp [arm64_norm]
  have hconserve : physPlusRw (execMunmap s) = physPlusRw s := by
    rw [← hsvc_eq, ← evalSvc_standard]
    exact heap_physPlusRw_standardSvc s
      ⟨Or.inr (Or.inl hx8), fun he => by
        have : SYS_MUNMAP ≠ SYS_MPROTECT := by decide
        exact False.elim (this (hx8.symm.trans he))⟩
  rw [heval, hexec]
  have hst : (((s.setMem (s.mem.unmapNonFrozen addr (pageAlignUp rawLen))).setPhysMemAvail
        (s.physMemAvail + s.mem.countRw addr (pageAlignUp rawLen))).writeReg64 .x0 0#64).advancePC =
      ((((s.writeReg64 .x0 0#64).setPC (pc + 4#64)).setMem
        (s.mem.unmapNonFrozen addr (pageAlignUp rawLen))).setPhysMemAvail
        (s.physMemAvail + s.mem.countRw addr (pageAlignUp rawLen))) := by
    cases s; simp [State.setMem, State.setPhysMemAvail, State.writeReg64, State.advancePC, State.setPC] at hpc ⊢
    exact hpc
  rw [hexec, hst] at hconserve
  rw [hst]; exact SepWP.to_reaches_pc (hok hconserve) (Satisfies.unmapNonFrozen hm_assoc)


end CaseStudies.AlloyRlp.Proofs
