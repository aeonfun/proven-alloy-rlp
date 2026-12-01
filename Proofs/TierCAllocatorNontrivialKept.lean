module
public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorNontrivialPrefix

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.TierCFree
open Arm64 Arm64.Obj ProofLib
open VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs
arm64_proof_prelude
set_option maxHeartbeats 2000000
set_option Elab.async false

/-- Original already-queued, non-all-free path executes the real atomic
freed-mask commit and full RET, preserving the exact owned environment roots. -/
theorem nontrivial_kept_finish [RlpTierCHeapPlaced]
    (γ : GhostName) (tp brkStart : BitVec 64) (bf : MallocngBudget)
    (ivs : List (BitVec 64 × Nat)) (st : MallocngSt) (g : GroupDesc) (idx : Nat)
    (s0 s : State)
    (hg : g ∈ st.groups) (hi : idx < g.slots.length) (hs : g.slots[idx]'hi = .claimed)
    (hCnt : MallocngCountIvsWF bf ivs st)
    (hMask : g.freedMask ||| g.availMask ≠ 0#32)
    (hNotAll : (g.availMask ||| g.freedMask) + (1#32 <<< idx) ≠ (2#32 <<< g.lastIdx) - 1#32)
    (hpc : s.pc = tierCNfPl23.base + 0x50#64) (hrun : s.status = .Running)
    (hsp : s.sp = s0.sp - 32#64) (hal0 : s0.spAligned = true)
    (hproc : MallocngProcPreserved s0 s) (hbrk : s.brk = s0.brk)
    (hperm : s.mem.perm = s0.mem.perm) (hcs : Cs21Preserved s0 s)
    (htp : s0.tpidrEl0 = tp) (hbrks : s0.brkStart = brkStart)
    (h19 : s.readReg64 .x19 = g.metaPtr) (h1 : s.readReg32 .x1 = 1#32 <<< idx)
    (h3 : s.readReg32 .x3 = g.freedMask ||| g.availMask) :
    SepWP (tierCNfPC23.rebase tierCNfPl23.base (fun _ => none)) (s0.readReg64 .lr) s
      (MallocngRoTablesA tierCEnframeStoreAddrs ∗
        MallocngCoreStInflightA 1 γ tierCEnframeStoreAddrs brkStart s.brk bf.liveCost bf.peakCost st ∗
        MallocngRuntime tierCEnframeStoreAddrs tp ∗
        stackFrameAt (s0.sp - 32#64) 192 ∗ nfStackSaved s0.sp s0)
      (fun sf Q =>
        sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧
        sf.physMemAvail = s.physMemAvail ∧ sf.mem.perm = s0.mem.perm ∧
        sf.brk = s0.brk ∧ MallocngProcPreserved s0 sf ∧
        sf.readReg64 .x0 = 0#64 ∧ sf.readReg64 .x1 = 0#64 ∧
        (Q ⊢ stackFrameAt s0.sp 224 ∗
          MallocngEnv mallocngIface γ tierCEnframeStoreAddrs tp brkStart bf ivs sf)) := by
  unfold MallocngCoreStInflightA
  wp_focus_pure; intro hwf
  have hSc48 : g.sc < 48 := by
    rcases (hwf.groups_wf g hg).1 with h | h
    · exact h
    · have hLast0 := ((hwf.groups_wf g hg).2.2.2.1 h).1
      have hSW := (hwf.groups_wf g hg).slot_wf idx hi
      rw [hs] at hSW
      have hIdx0 : idx = 0 := by
        have := (hwf.groups_wf g hg).2.2.1
        unfold GroupDesc.cnt at this
        omega
      have hM := (hwf.groups_wf g hg).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      have hAv : g.availMask.getLsbD idx = false := Bool.eq_false_iff.mpr fun h => by
        have := hSW.2.1.mp h; cases this
      have hFr : g.freedMask.getLsbD idx = false := Bool.eq_false_iff.mpr fun h => by
        have := hSW.2.2.1.mp h; cases this
      have hP := freeSlot_mask_props (by omega : idx ≤ g.lastIdx) (hwf.groups_wf g hg).2.1
        (hwf.groups_wf g hg).2.2.2.2.2.2.2.2.2.2.2.2.2.1 hM hAv hFr
      exfalso
      apply hNotAll
      exact hP.2.2.2.2.2.2.mpr (by intro j hj hne; omega)
  have hInActive : ∀ hScLt : g.sc < st.activeLists.length, g.metaPtr ∈ st.activeLists[g.sc]'hScLt := by
    intro hScLt
    have hAct := hwf.active_wf g.sc (by rw [hwf.ctx_lens.1]; exact hSc48) hScLt
    exact Classical.byContradiction fun hn => by
      obtain ⟨hAv0, hFr0, _⟩ := (hAct.2.2.2.1 g hg rfl).2 hn
      exact hMask (by simp [hAv0, hFr0])
  obtain ⟨hProt, hMap, hByte, hDyn, hCount, hWf, _⟩ :=
    free_set_freedMask_keep hwf hg hi hs hSc48 hInActive (Or.inl hNotAll)
  let g' := mkFreedKeepGroup g idx
  let st' : MallocngSt := { st with
    groups := replaceGroupByMeta st.groups g.metaPtr g'
    byteVal := writeBytesToMap st.byteVal g.metaPtr g'.metaBytes }
  have hCnt' : MallocngCountIvsWF bf ivs st' :=
    ⟨hCnt.1, (by dsimp only [st', g']; rw [hCount]; exact hCnt.2.1),
      (by dsimp only [st', g']; rw [hDyn]; exact hCnt.2.2.1), hCnt.2.2.2.1,
      hCnt.2.2.2.2.1, groupsGrpBound_replaceGroupByMeta hCnt.2.2.2.2.2 hg _ rfl rfl⟩
  obtain ⟨_, hmAl, hmFit, hReadG, hOwnG⟩ := meta_ownedRw_of_mem_groups hwf hg
  have hAl : MemWidth.isAligned .W32 (g.metaPtr + 28#64) = true := by
    apply isAligned_w32_of_mod4
    rw [BitVec.toNat_add_of_lt (by change g.metaPtr.toNat + 28 < 2^64; omega)]
    change (g.metaPtr.toNat + 28) % 4 = 0
    omega
  have h3' : (s.readReg64 (.gpr 3#5)).truncate 32 = g.freedMask ||| g.availMask := h3
  wp_step
  wp_if hz
  · have hBm := focus_meta_of_mem_groups hwf hg
    rw [← metaBytes_eq_cells g] at hBm
    rw [hBm]
    let Rest := MallocngRoTablesA tierCEnframeStoreAddrs ∗
      MallocngLiveAuth γ st.liveMap ∗ (tierCEnframeStoreAddrs.lock ↦₃₂ 0#32) ∗
      (tierCEnframeStoreAddrs.replaced ↦₃₂ 0#32) ∗ (tierCEnframeStoreAddrs.aaReplaced ↦₃₂ 0#32) ∗
      ((tierCEnframeStoreAddrs.libc + 8#64) ↦₆₄ st.auxvPtr) ∗ MallocngAuxvState γ st.auxvPtr st.auxvSnap ∗
      (tierCEnframeStoreAddrs.ctx ↦ₛ st.ctx.toBytes) ∗
      ByteMap st.masterDom (fun a => OwnedRwByte st a ∧ ¬ InRegion g.metaPtr 40 a) st.byteVal ∗
      ProtNoneByteMap st.masterDom (OwnedProtNoneByte st) st.byteVal ∗
      MappedSet st.masterDom (OwnedMappedByte st) ∗ MallocngRuntime tierCEnframeStoreAddrs tp
    refine SepWP.weaken_pre (P' := (g.metaPtr ↦ₛ g.metaBytes) ∗
      stackFrameAt (s0.sp - 32#64) (32 * 6) ∗ nfStackSaved s0.sp s0 ∗ Rest)
      (by dsimp only [Rest]; sep_entail) ?_
    refine SepWP.mono (nontrivial_commit 6 (by decide) g (1#32 <<< idx) s0 _ Rest
      (by simp [arm64_norm]) (by simp [arm64_norm, hrun])
      (by simpa [arm64_norm] using h19) (by simpa [arm64_norm] using h1) hAl
      (by simpa [arm64_norm] using hsp) hal0 hproc hbrk hperm hcs) ?_
    rintro sf Q _ _ ⟨hp, hQ⟩
    rcases hp with ⟨hspf, hcsf, hphysf, hpermf, hbrkf, hprocf, h0f, h1f⟩
    refine ⟨hspf, hcsf, hphysf, hpermf, hbrkf, hprocf, h0f, h1f, Entails.trans hQ ?_⟩
    apply sepConj_mono_right
    apply Entails.trans (Q := MallocngRoTablesA tierCEnframeStoreAddrs ∗
      MallocngCoreStA γ tierCEnframeStoreAddrs brkStart sf.brk bf.liveCost bf.peakCost st' ∗
      MallocngRuntime tierCEnframeStoreAddrs tp) ?_
      (pack_free_env γ tp brkStart bf ivs st' sf
        (hprocf.2.2.1.trans htp)
        (hprocf.2.2.2.1.trans hbrks) hCnt')
    dsimp only [Rest, MallocngCoreStA, MallocngCoreStInflightA]
    rw [hbrkf, ← hbrk, pure_sepConj_of_true hWf]
    rw [← hByte, hProt, hMap]
    dsimp only [st', g', mkFreedKeepGroup]
    sep_entail
  · exfalso
    apply hMask
    have hh := congrArg (BitVec.truncate 32) hz
    simpa only [arm64_norm] using hh

end CaseStudies.AlloyRlp.Proofs.TierCFree
