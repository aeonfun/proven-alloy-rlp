module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorFreeRelease
public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorFreeModel4

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.TierCFree
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 2000000
set_option Elab.async false

/-- Recover the concrete live slot and all runtime/model resources from the
actual heap authority and caller token. The model, counts, byte length and
pointer validity are consequences of ownership, rather than call premises. -/
theorem free_unpack (γ : GhostName) (A : VerifiedLibraries.Mallocng.MallocngAddrs)
    (tp brkStart : BitVec 64) (bgt : MallocngBudget) (ivs : List (BitVec 64 × Nat))
    (s : State) (p : BitVec 64) (bs : List (BitVec 8)) :
    MallocngEnv mallocngIface γ A tp brkStart bgt ivs s ∗
      MallocngBlockToken γ p bs.length ∗ (p ↦ₛ bs) ⊢
    ⌜s.tpidrEl0 = tp ∧ s.brkStart = brkStart⌝ ∗
      ∃∗ st : MallocngSt, ∃∗ g : GroupDesc, ∃∗ idx : Nat, ∃∗ eff : Nat,
        ⌜g ∈ st.groups ∧
          (∃ hIdx : idx < g.slots.length, g.slots[idx]'hIdx = .liveUser p bs.length eff) ∧
          LiveUserBlockFacts st g idx p bs.length eff⌝ ∗
        libcFreeReadPre A st (MallocngReadRest γ A tp brkStart s.brk bgt ivs st ∗
          MallocngBlockToken γ p bs.length ∗ (p ↦ₛ bs)) := by
  unfold MallocngEnv
  refine Entails.trans (Q := ⌜s.tpidrEl0 = tp ∧ s.brkStart = brkStart⌝ ∗
    (mallocngIface.MallocngHeap γ A tp brkStart s.brk bgt ivs ∗ MallocngBlockToken γ p bs.length) ∗
    (p ↦ₛ bs)) (by sep_entail) ?_
  apply sepConj_mono_right
  apply Entails.trans (sepConj_mono_left
    (mallocngHeap_read_liveUser_unpack γ A tp brkStart s.brk bgt ivs p bs.length))
  simp only [sepExists_sepConj_left]
  apply Entails.sepExists_elim; intro st
  apply Entails.sepExists_elim; intro g
  apply Entails.sepExists_elim; intro idx
  apply Entails.sepExists_elim; intro eff
  simp only [sepConj_assoc]
  apply Entails.pure_left; intro h
  apply Entails.sepExists_right st
  apply Entails.sepExists_right g
  apply Entails.sepExists_right idx
  apply Entails.sepExists_right eff
  apply Entails.pure_right h
  unfold libcFreeReadPre
  sep_entail

/-- Actual stock free from its entry through every metadata/nominal-size/
canary check and both in-band release stores. The live token is consumed by
the real ghost transition to a claimed slot. Every physical byte, permission,
process field, current root and caller stack cell is retained at the original
fast/slow dispatch. No allocator or independent model premise is used. -/
theorem free_owned_release [RlpTierCHeapPlaced]
    (γ : GhostName) (tp brkStart : BitVec 64) (bgt : MallocngBudget)
    (ivs : List (BitVec 64 × Nat)) (s0 : State) (p : BitVec 64) (bs : List (BitVec 8))
    (hpc : s0.pc = tierCFreePl24.base) (hrun : s0.status = .Running)
    (hal : s0.spAligned = true) (h0 : s0.readReg64 .x0 = p)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem) :
    SepWP (tierCFreePC24.rebase tierCFreePl24.base (fun _ => none))
      (tierCFreePl24.base + 0x228#64) s0
      (MallocngEnv mallocngIface γ tierCEnframeStoreAddrs tp brkStart bgt ivs s0 ∗
        MallocngBlockToken γ p bs.length ∗ (p ↦ₛ bs) ∗ stackFrame s0 272)
      (fun sf Q => sf.physMemAvail = s0.physMemAvail ∧ sf.mem.perm = s0.mem.perm ∧
        sf.brk = s0.brk ∧ MallocngProcPreserved s0 sf ∧
        sf.sp = s0.sp - 48#64 ∧ sf.spAligned = true ∧ CalleeSaved22_28 s0 sf ∧
        s0.tpidrEl0 = tp ∧ s0.brkStart = brkStart ∧
        ∃ st : MallocngSt, ∃ g : GroupDesc, ∃ idx : Nat, ∃ w5 : BitVec 64,
          g ∈ st.groups ∧ (∃ hIdx : idx < g.slots.length, g.slots[idx]'hIdx = .claimed) ∧
          idx ≤ 31 ∧ (g.sc < 48 ∨ g.sc = 63) ∧ (g.sc = 63 → g.lastIdx = 0) ∧
          MallocngCountIvsWF (mallocngFreeBudget false bs.length bgt) ivs st ∧
          sf.readReg32 .x5 = 1#32 <<< idx ∧
          sf.readReg32 .x6 = (2#32 <<< g.lastIdx) - 1#32 ∧
          sf.readReg64 .x7 = tierCEnframeStoreAddrs.libc ∧ sf.readReg64 .x19 = g.metaPtr ∧
          sf.readReg64 .x20 = (BitVec.ofNat 32 idx).zeroExtend 64 ∧
          (Q ⊢ MallocngRoTablesA tierCEnframeStoreAddrs ∗
            MallocngCoreStInflightA 1 γ tierCEnframeStoreAddrs brkStart sf.brk
              (mallocngFreeBudget false bs.length bgt).liveCost
              (mallocngFreeBudget false bs.length bgt).peakCost st ∗
            MallocngRuntime tierCEnframeStoreAddrs tp ∗ stackFrameAt (s0.sp - 48#64) 224 ∗
            LibcFreeSpillSlots s0.sp s0 w5)) := by
  apply SepWP.weaken_pre (Entails.trans (Q :=
    (MallocngEnv mallocngIface γ tierCEnframeStoreAddrs tp brkStart bgt ivs s0 ∗
      MallocngBlockToken γ p bs.length ∗ (p ↦ₛ bs)) ∗ stackFrame s0 272)
    (by sep_entail) (sepConj_mono_left
      (free_unpack γ tierCEnframeStoreAddrs tp brkStart bgt ivs s0 p bs)))
  simp only [sepConj_assoc]
  apply SepWP.pure_elim; rintro ⟨htp, hbrks⟩
  simp only [sepExists_sepConj_left]
  apply SepWP.exists_elim; intro st
  apply SepWP.exists_elim; intro g
  apply SepWP.exists_elim; intro idx
  apply SepWP.exists_elim; intro eff
  simp only [sepConj_assoc]
  apply SepWP.pure_elim; rintro ⟨hg, ⟨hIdx, hSlot⟩, hF⟩
  have hRead := libcFree_stage1_ok rfl hF
    (MallocngReadRest γ tierCEnframeStoreAddrs tp brkStart s0.brk bgt ivs st ∗
      MallocngBlockToken γ p bs.length ∗ (p ↦ₛ bs))
    hcl hpc hrun h0 rfl hal
  refine SepWP.weaken_pre ?_ (SepWP.seq hRead ?_)
  · rw [stackFrameAt_eq_memRegion s0.sp 272]
    exact Entails.refl _
  rintro sr Qr hpcr hrunr ⟨w5, hQr, hclr, hphysr, hpermr, hbrkr, hprocr,
    hspr, halr, hcsr, h0r, h9r, h19r, h20r⟩
  apply SepWP.weaken_pre hQr
  unfold MallocngReadRest
  wp_focus_pure; rintro ⟨hCnt, hwf⟩
  let Rest := MallocngRuntime tierCEnframeStoreAddrs tp ∗
    stackFrameAt (s0.sp - 48#64) 224 ∗ LibcFreeSpillSlots s0.sp s0 w5
  have hRel := libcFree_release_ib_ok rfl γ brkStart p bs.length eff idx bgt ivs
    (hbrkr ▸ hwf) hCnt hg hIdx hSlot rfl hF.last_le_31 hF.idx_le_last Rest
    hclr hpcr hrunr h0r h9r h19r h20r
  refine SepWP.mono (SepWP.weaken_pre ?_ hRel) ?_
  · rw [hbrkr]
    unfold MallocngCoreStA MallocngCoreStInflightA MallocngRoTablesA
    rw [pure_sepConj_of_true hwf]
    dsimp only [mallocngIface, Rest]
    sep_entail
  · rintro sf Q _ _ ⟨hIdx1, hg1, hSlot1, hCnt1, hQ, hclf, hphysf, hpermf,
      hbrkf, hprocf, hspf, half, hcsf, h5f, h6f, h7f, h19f, h20f⟩
    refine ⟨hphysf.trans hphysr, hpermf.trans hpermr, hbrkf.trans hbrkr,
      procPreserved_trans' hprocr hprocf, hspf.trans hspr, half.trans halr,
      calleeSaved22_28_trans hcsr hcsf, htp, hbrks,
      mkReleasedSt st g idx p bs, mkReleasedGroup g idx, idx, w5, hg1,
      ⟨hIdx1, hSlot1⟩, Nat.le_trans hF.idx_le_last hF.last_le_31,
      hF.sc_cases, (fun h => (hF.sc_63_props h).1), hCnt1,
      h5f, h6f, h7f, h19f, h20f, hQ⟩

end CaseStudies.AlloyRlp.Proofs.TierCFree
