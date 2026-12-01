module

public import CaseStudies.AlloyRlp.Proofs.HeapExecution
public import VerifiedLibraries.Mallocng.Proofs.SyscallWrappersProof

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

/-- Actual MAYMOVE remap with recoverable failure, genuine physical OOM and
initialized-prefix preservation. Successful movement exposes exact physical
conservation, derived from the real standard handler and its physical guard. -/
theorem tierC_step_svc_mremap_physical {prog : Program} {target_pc : BitVec 64}
    {s : State} {P : SepProp} {post : State → SepProp → Prop} {oom : State → SepProp}
    {pc oldAddr : BitVec 64} {oldBs : List (BitVec 8)} {oldLen newRawLen : Nat}
    (hpc : s.pc = pc) (hrun : s.status = .Running)
    (hfetch : prog.fetch pc = some (.system false 0#16))
    (hx8 : s.readReg64 .x8 = 216#64) (holdAddr : s.readReg64 .x0 = oldAddr)
    (holdLen : (s.readReg64 .x1).toNat = oldLen) (hnewRaw : (s.readReg64 .x2).toNat = newRawLen)
    (hflags : s.readReg64 .x3 = 1#64) (hbs : oldBs.length = oldLen)
    (hposOld : 0 < oldLen) (hdvdOld : 4096 ∣ oldLen) (hdvdAddr : 4096 ∣ oldAddr.toNat)
    (holdFit : oldAddr.toNat + oldLen ≤ 2 ^ 48)
    (hposNew : 0 < newRawLen) (hmaxNew : newRawLen ≤ 2 ^ 64 - 4096)
    (hfail : SepWP prog target_pc
      ((s.nextOracle.writeReg64 .x0 (-12#64)).setPC (pc + 4#64))
      ((oldAddr ↦ₛ oldBs) ∗ memMapped oldAddr oldLen ∗ P) post oom)
    (hok : ∀ (newBase : BitVec 64),
      newBase ≠ 0#64 → 4096 ∣ newBase.toNat → newBase.toNat + pageAlignUp newRawLen ≤ 2 ^ 48 →
      (s.mem.unmapNonFrozen oldAddr oldLen).canMap newBase (pageAlignUp newRawLen) = true →
      physPlusRw
        ((((s.nextOracle.writeReg64 .x0 newBase).setPC (pc + 4#64)).setMem
          (s.mem.remapRw oldAddr oldLen newBase (pageAlignUp newRawLen))).setPhysMemAvail
          (s.physMemAvail + oldLen - pageAlignUp newRawLen)) = physPlusRw s →
      SepWP prog target_pc
        ((((s.nextOracle.writeReg64 .x0 newBase).setPC (pc + 4#64)).setMem
          (s.mem.remapRw oldAddr oldLen newBase (pageAlignUp newRawLen))).setPhysMemAvail
          (s.physMemAvail + oldLen - pageAlignUp newRawLen))
        ((newBase ↦ₛ (oldBs.take (pageAlignUp newRawLen) ++
            List.replicate (pageAlignUp newRawLen - oldLen) 0#8)) ∗
          memMapped newBase (pageAlignUp newRawLen) ∗ P) post oom)
    (hoom : s.physMemAvail + oldLen < pageAlignUp newRawLen →
      ∀ R, (s.mem ⊨ ((oldAddr ↦ₛ oldBs) ∗ memMapped oldAddr oldLen ∗ P) ∗ R) →
        (s.mem ⊨ oom (s.setStatus .OutOfMemory) ∗ R))
    (hProgSvc : prog.svc = Syscall.standard := by rfl) :
    SepWP prog target_pc s
      ((oldAddr ↦ₛ oldBs) ∗ memMapped oldAddr oldLen ∗ P) post oom := by
  apply SepWP.of_reaches_pc; intro R hm
  apply reaches_pc_step hrun (hpc.symm ▸ hfetch)
  have halOld : pageAlignUp (s.readReg64 .x1).toNat = oldLen := by
    rw [holdLen]; exact pageAlignUp_of_dvd hdvdOld
  have halMod : (s.readReg64 .x0).toNat % PAGE_SIZE = 0 := by
    rw [holdAddr]; unfold PAGE_SIZE; exact Nat.mod_eq_zero_of_dvd hdvdAddr
  have hm_assoc : s.mem ⊨ (oldAddr ↦ₛ oldBs) ∗ (memMapped oldAddr oldLen ∗ (P ∗ R)) := by
    simpa [sepConj_assoc] using hm
  have hrw : s.mem.allPerm (· == some Perm.rw) (s.readReg64 .x0)
      (pageAlignUp (s.readReg64 .x1).toNat) = true := by
    rw [holdAddr, halOld, Memory.allPerm_iff]; intro i hi
    have hin : InRegion oldAddr oldBs.length (oldAddr + BitVec.ofNat 64 i) := by
      simpa [InRegion, hbs] using IsBlock.inRegion_sub_range (a := oldAddr) (b := oldAddr)
        (k := oldLen) (n := oldLen) (by simp) (by omega) hi
    rw [(IsBlock.pointsToBytes oldAddr oldBs).perm_rw hm_assoc hin]; rfl
  have hanon : s.mem.allAnon (s.readReg64 .x0) (pageAlignUp (s.readReg64 .x1).toNat) = true := by
    rw [holdAddr, halOld]
    have hm_map : s.mem ⊨ memMapped oldAddr oldLen ∗ ((oldAddr ↦ₛ oldBs) ∗ (P ∗ R)) := by
      rw [← sepConj_assoc, sepConj_comm (memMapped oldAddr oldLen), sepConj_assoc]
      exact hm_assoc
    exact Satisfies.allAnon_of_memMapped hm_map
  have hphysical : physPlusRw (Syscall.standard s) = physPlusRw s := by
    rw [← evalSvc_standard]
    exact heap_physPlusRw_standardSvc s ⟨Or.inr (Or.inr (Or.inl hx8)),
      fun he => False.elim ((by decide : SYS_MREMAP ≠ SYS_MPROTECT) (hx8.symm.trans he))⟩
  have hstep := (mallocngSvcValid_standard s).2.2.2.2 hx8 hflags halMod (by omega) (by omega)
    (by unfold PAGE_SIZE; omega) (by rwa [holdAddr, halOld]) hrw hanon
  rcases hstep with hsvc_fail | ⟨hphysLt, hsvc_oom⟩ | ⟨newBase, hne, hnbMod, hnbFit, hnbMap, hsvc_ok⟩
  · have heval : prog.evalInst (.system false 0#16) s = Syscall.standard s := by
      rw [evalInst_svc0_prog hProgSvc]
      · rw [hsvc_fail]; exact Memory.KeepsFrozen.refl _
      · rw [hsvc_fail]; simp [arm64_norm]
      · rw [hsvc_fail]; simp [arm64_norm]
    rw [heval, hsvc_fail]
    have hst : ((s.nextOracle).writeReg64 Reg.x0 (-ENOMEM)).advancePC =
        (s.nextOracle.writeReg64 .x0 (-12#64)).setPC (pc + 4#64) := by
      cases s; simp [ENOMEM, State.nextOracle, State.writeReg64, State.advancePC, State.setPC] at hpc ⊢
      exact hpc
    rw [hst]; exact SepWP.to_reaches_pc hfail hm
  · have heval : prog.evalInst (.system false 0#16) s = Syscall.standard s := by
      rw [evalInst_svc0_prog hProgSvc]
      · rw [hsvc_oom]; exact Memory.KeepsFrozen.refl _
      · rw [hsvc_oom]; rfl
      · rw [hsvc_oom]; rfl
    rw [heval, hsvc_oom]
    rw [halOld, hnewRaw] at hphysLt
    exact reaches_pc_oom rfl (by simpa [State.setStatus] using hoom (by omega) R hm)
  · rw [hnewRaw] at hnbFit
    rw [holdAddr, halOld, hnewRaw] at hnbMap
    rw [holdAddr, halOld, hnewRaw, mallocngRemapRw_eq_remapRw] at hsvc_ok
    have heval : prog.evalInst (.system false 0#16) s = Syscall.standard s := by
      rw [evalInst_svc0_prog hProgSvc]
      · rw [hsvc_ok]; simp only [arm64_norm]; exact Memory.keepsFrozen_remapRw _ _ _ _ _
      · rw [hsvc_ok]; simp [arm64_norm]
      · rw [hsvc_ok]; simp [arm64_norm]
    rw [heval, hsvc_ok]
    have hdvdNew : 4096 ∣ newBase.toNat := by unfold PAGE_SIZE at hnbMod; exact Nat.dvd_of_mod_eq_zero hnbMod
    have hm' : s.mem.remapRw oldAddr oldLen newBase (pageAlignUp newRawLen) ⊨
        ((newBase ↦ₛ (oldBs.take (pageAlignUp newRawLen) ++
            List.replicate (pageAlignUp newRawLen - oldLen) 0#8)) ∗
          memMapped newBase (pageAlignUp newRawLen) ∗ P) ∗ R := by
      simpa [sepConj_assoc] using satisfies_remapRw_bytes_mapped hm_assoc hbs hnbFit hnbMap
    have hst : ((((s.setMem (s.mem.remapRw oldAddr oldLen newBase
            (pageAlignUp newRawLen))).setPhysMemAvail
            (s.physMemAvail + oldLen - pageAlignUp newRawLen)).nextOracle).writeReg64
            Reg.x0 newBase).advancePC =
        ((((s.nextOracle.writeReg64 .x0 newBase).setPC (pc + 4#64)).setMem
          (s.mem.remapRw oldAddr oldLen newBase (pageAlignUp newRawLen))).setPhysMemAvail
          (s.physMemAvail + oldLen - pageAlignUp newRawLen)) := by
      cases s; simp [State.setMem, State.setPhysMemAvail, State.nextOracle, State.writeReg64,
        State.advancePC, State.setPC] at hpc ⊢
      exact hpc
    rw [hsvc_ok, hst] at hphysical
    rw [hst]; exact SepWP.to_reaches_pc (hok newBase hne hdvdNew hnbFit hnbMap hphysical) hm'


end CaseStudies.AlloyRlp.Proofs
