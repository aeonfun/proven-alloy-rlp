module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorGroupCountDispatch
public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorMetaResult

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib
open VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
set_option Elab.async false

/-- Full concrete successor and caller ownership after actual post-metadata
count selection. This is internal proof vocabulary; no reviewed Spec change. -/
def tierCAllocatorGroupCountPost [RlpTierCHeapPlaced]
    (entry s : State) (inflight : Nat) (γ : GhostName) (brkStart : BitVec 64)
    (b : MallocngBudget) (ivsf : List (BitVec 64 × Nat)) (st : MallocngSt)
    (errno : BitVec 32) (Frame : SepProp) (sc : Nat) (useOld : BitVec 64)
    (sf : State) (Q : SepProp) : Prop :=
  ∃ after : MallocngSt, ∃ cnt : Nat,
        TierCAllocatorMetaCallerPreserved st after ∧ ivsf = dynamicRootRegions after ∧
        after.metaAreas.length ≤ 1 + (88 + 8 * b.peakCount) / 101 ∧
        after.groups = st.groups ∧ after.liveMap = st.liveMap ∧
        after.reservedMetas = s.readReg64 .x0 :: st.reservedMetas ∧
        MallocngWFInflight (inflight + 1) tierCEnframeStoreAddrs.base brkStart sf.brk b.liveCost b.peakCost after ∧
        1 ≤ cnt ∧ cnt ≤ 32 ∧ cnt * slotStride sc ≤ 1048575 ∧
        (sc ≤ 25 → cnt * slotStride sc + 20 ≤ 65536) ∧
        (sc ≤ 8 → ∃ j, j < 3 ∧ cnt = (smallCntTabBytes.getD (3 * sc + j) 0#8).toNat) ∧
        (cnt = 1 → 9 ≤ sc) ∧ cnt = Cost.cntRaw sc useOld.toNat ∧
        sf.sp = s.sp ∧ sf.spAligned = s.spAligned ∧ PureStatePres s sf ∧
        sf.mem = s.mem ∧ sf.physMemAvail = s.physMemAvail ∧
        sf.readReg64 .x19 = s.readReg64 .x0 ∧ sf.readReg64 .x2 = useOld ∧ sf.readReg64 .x4 = 4096#64 ∧
        sf.readReg64 .x20 = BitVec.ofNat 64 cnt ∧
        sf.readReg64 .x21 = BitVec.ofNat 64 sc ∧ sf.readReg64 .x23 = BitVec.ofNat 64 sc ∧
        sf.readReg64 .x22 = Obj.pageOf tierCEnframeStoreAddrs.ctx ∧
        sf.readReg64 .x24 = BitVec.ofNat 64 (slotStride sc) ∧ sf.readReg64 .x27 = BitVec.ofNat 64 (slotStride sc) ∧
        (∀ r, r ≠ .x0 → r ≠ .x1 → r ≠ .x2 → r ≠ .x3 → r ≠ .x4 → r ≠ .x19 → r ≠ .x20 →
          sf.readReg64 r = s.readReg64 r) ∧
        Q = (MallocngCoreStInflightA (inflight + 1) γ tierCEnframeStoreAddrs brkStart sf.brk b.liveCost b.peakCost after ∗
          MallocngRoTablesA tierCEnframeStoreAddrs ∗ ((tierCEnframeStoreAddrs.libc + 48#64) ↦₆₄ 4096#64) ∗
          stackFrame entry 144 ∗ ((s.readReg64 .x0) ↦ₛ List.replicate 40 0#8) ∗
          ((entry.tpidrEl0 - 0xa4#64) ↦₃₂ errno) ∗ Frame)

/-- Actual count selection after a complete concrete metadata return. The
returned owned reserved slot proves non-nullness; the real current successor
provides usage, WF and all caller ownership. No independent metadata-success
or pointer-validity assumption is introduced. -/
theorem tierCAllocatorVm_group_count_after_meta [RlpTierCHeapPlaced]
    (entry s : State) (inflight : Nat) (γ : GhostName) (brkStart : BitVec 64)
    (b : MallocngBudget) (ivs ivsf : List (BitVec 64 × Nat)) (st : MallocngSt)
    (errno : BitVec 32) (Qmeta Frame : SepProp) (sc : Nat) (useOld : BitVec 64)
    (hp : tierCAllocatorMetaInitializedPost entry inflight γ brkStart b ivs st errno ivsf s Qmeta)
    (hUse : ∀ hU : sc < st.ctx.usageByClass.length, st.ctx.usageByClass[sc]'hU = useOld)
    (hsc : sc < 48)
    (hpc : s.pc = tierCGroupSelectPl26.base + 664#64) (hrun : s.status = .Running)
    (h22 : s.readReg64 .x22 = Obj.pageOf tierCEnframeStoreAddrs.ctx)
    (h21 : s.readReg64 .x21 = BitVec.ofNat 64 sc)
    (h23 : s.readReg64 .x23 = BitVec.ofNat 64 sc)
    (h24 : s.readReg64 .x24 = BitVec.ofNat 64 (slotStride sc))
    (h27 : s.readReg64 .x27 = BitVec.ofNat 64 (slotStride sc)) :
    SepWP (tierCGroupSelectPC26.rebase tierCGroupSelectPl26.base (fun _ => none))
      (tierCGroupSelectPl26.base + 820#64) s
      (Qmeta ∗ MallocngRoTablesA tierCEnframeStoreAddrs ∗ Frame)
      (tierCAllocatorGroupCountPost entry s inflight γ brkStart b ivsf st errno Frame sc useOld) := by
  rcases hp with ⟨after, hstable, hivs, hmeta, hgroups, hlive, hreserved,
    _hsp, _hcs, _hproc, _hcons, _hup, _hno, he⟩
  let extra := stackFrame entry 144 ∗ ((s.readReg64 .x0) ↦ₛ List.replicate 40 0#8) ∗
    ((entry.tpidrEl0 - 0xa4#64) ↦₃₂ errno) ∗ Frame
  have heAll : (Qmeta ∗ MallocngRoTablesA tierCEnframeStoreAddrs ∗ Frame) ⊢
      MallocngCoreStInflightA (inflight + 1) γ tierCEnframeStoreAddrs brkStart s.brk b.liveCost b.peakCost after ∗
      MallocngRoTablesA tierCEnframeStoreAddrs ∗ ((tierCEnframeStoreAddrs.libc + 48#64) ↦₆₄ 4096#64) ∗ extra := by
    apply Entails.trans (sepConj_mono_left he)
    dsimp only [extra, tierCEnframeStoreAddrs]
    sep_entail
  apply SepWP.of_reaches_pc
  intro R hm
  have hmCore : s.mem ⊨
      MallocngCoreStInflightA (inflight + 1) γ tierCEnframeStoreAddrs brkStart s.brk b.liveCost b.peakCost after ∗
      (MallocngRoTablesA tierCEnframeStoreAddrs ∗ ((tierCEnframeStoreAddrs.libc + 48#64) ↦₆₄ 4096#64) ∗ extra ∗ R) :=
    Satisfies.of_entails hm (Entails.trans (sepConj_mono_left heAll) (by sep_entail))
  have hc := Satisfies.of_sep_left hmCore
  simp only [MallocngCoreStInflightA, satisfies_pure_sepConj] at hc
  have hw := hc.1
  have hmRes : s.readReg64 .x0 ∈ after.reservedMetas := by rw [hreserved]; exact List.mem_cons_self
  have hmAll : s.readReg64 .x0 ∈ allMetaSlots after :=
    (hw.free_bump_metas_wf.2.2.2.2.2 _).mp (List.mem_append_right _ hmRes)
  have hNe : s.readReg64 .x0 ≠ 0#64 := ((mem_allMetaSlots_props hw).1 _ hmAll).1
  have hUseAfter : ∀ hU : sc < after.ctx.usageByClass.length, after.ctx.usageByClass[sc]'hU = useOld := by
    intro hu
    simpa only [hstable.usageByClass] using hUse (by simpa only [hstable.usageByClass] using hu)
  have hcount := tierCAllocatorVm_group_count_core s (s.readReg64 .x0) useOld sc extra
    (inflight + 1) γ brkStart b.liveCost b.peakCost after hw hUseAfter
    hsc hNe hpc hrun rfl h22 h21 h23 h24 h27
  apply SepWP.to_reaches_pc (SepWP.weaken_pre heAll (SepWP.mono hcount ?_)) hm
  rintro sf Qf _ _ ⟨cnt, hlo, hhi, hprod, h25, hsm, hc1, hraw,
    _hrunf, hspf, half, hpspf, hmemf, hphysf, h19f, h2f, h4f, h20f, h21f, h23f, h22f, h24f, h27f, hr, hQf⟩
  exact ⟨after, cnt, hstable, hivs, hmeta, hgroups, hlive, hreserved,
    hpspf.2.1.symm ▸ hw, hlo, hhi, hprod, h25, hsm, hc1, hraw,
    hspf, half, hpspf, hmemf, hphysf, h19f, h2f, h4f, h20f, h21f, h23f, h22f, h24f, h27f, hr, hQf⟩

theorem tierCAllocatorGroupCountPost_state [RlpTierCHeapPlaced]
    {entry s sf : State} {inflight : Nat} {γ : GhostName} {brkStart : BitVec 64}
    {b : MallocngBudget} {ivsf : List (BitVec 64 × Nat)} {st : MallocngSt}
    {errno : BitVec 32} {Frame Q : SepProp} {sc : Nat} {useOld : BitVec 64}
    (hp : tierCAllocatorGroupCountPost entry s inflight γ brkStart b ivsf st errno Frame sc useOld sf Q) :
    sf.mem = s.mem ∧ sf.physMemAvail = s.physMemAvail := by
  rcases hp with ⟨_, _, _hstable, _hivs, _hmeta, _hgroups, _hlive, _hreserved, _hwf,
    _hlo, _hhi, _hprod, _h25, _hsm, _hc1, _hraw, _hsp, _hal, _hpsp, hmem, hphys, _⟩
  exact ⟨hmem, hphys⟩

end CaseStudies.AlloyRlp.Proofs
