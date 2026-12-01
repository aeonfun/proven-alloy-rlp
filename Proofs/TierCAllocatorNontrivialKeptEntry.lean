module
public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorNontrivialKept

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.TierCFree
open Arm64 Arm64.Obj ProofLib
open VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs
arm64_proof_prelude
set_option maxHeartbeats 2000000
set_option Elab.async false

/-- Complete actual already-queued, non-all-free nontrivial_free execution,
from its original entry through full RET, at the same exact current roots.
The branch facts concern the concrete owned slot and are not allocator premises. -/
theorem nontrivial_kept [RlpTierCHeapPlaced]
    (γ : GhostName) (tp brkStart : BitVec 64) (bf : MallocngBudget)
    (ivs : List (BitVec 64 × Nat)) (st : MallocngSt) (g : GroupDesc) (idx : Nat)
    (s0 : State)
    (hg : g ∈ st.groups) (hi : idx < g.slots.length) (hs : g.slots[idx]'hi = .claimed)
    (hCnt : MallocngCountIvsWF bf ivs st)
    (hMask : g.freedMask ||| g.availMask ≠ 0#32)
    (hNotAll : (g.availMask ||| g.freedMask) + (1#32 <<< idx) ≠ (2#32 <<< g.lastIdx) - 1#32)
    (hpc : s0.pc = tierCNfPl23.base) (hrun : s0.status = .Running)
    (hal : s0.spAligned = true)
    (htp : s0.tpidrEl0 = tp) (hbrks : s0.brkStart = brkStart)
    (h0 : s0.readReg64 .x0 = g.metaPtr) (h1 : s0.readReg64 .x1 = BitVec.ofNat 64 idx) :
    SepWP (tierCNfPC23.rebase tierCNfPl23.base (fun _ => none)) (s0.readReg64 .lr) s0
      (MallocngRoTablesA tierCEnframeStoreAddrs ∗
        MallocngCoreStInflightA 1 γ tierCEnframeStoreAddrs brkStart s0.brk bf.liveCost bf.peakCost st ∗
        MallocngRuntime tierCEnframeStoreAddrs tp ∗ stackFrame s0 224)
      (fun sf Q => sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧
        sf.physMemAvail = s0.physMemAvail ∧ sf.mem.perm = s0.mem.perm ∧
        sf.brk = s0.brk ∧ MallocngProcPreserved s0 sf ∧
        sf.readReg64 .x0 = 0#64 ∧ sf.readReg64 .x1 = 0#64 ∧
        (Q ⊢ stackFrame s0 224 ∗
          MallocngEnv mallocngIface γ tierCEnframeStoreAddrs tp brkStart bf ivs sf)) := by
  unfold MallocngCoreStInflightA
  wp_focus_pure; intro hwf
  have hGW := hwf.groups_wf g hg
  have hsc64 : g.sc < 64 := by rcases hGW.1 with h | h <;> omega
  have hidx31 : idx ≤ 31 := by
    have hLen := hGW.2.2.1
    have hLast := hGW.2.1
    unfold GroupDesc.cnt at hLen
    omega
  have hBm := focus_meta_of_mem_groups hwf hg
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
  refine SepWP.bind_sepPost (nontrivial_prefix 6 (by decide) s0 g idx hGW.2.1 hsc64 hidx31
    hNotAll hpc hrun hal h0 h1) (F := Rest) ?_ ?_
  · rw [stackFrameAt_eq_memRegion s0.sp 224]
    dsimp only [Rest, stackFrame]
    sep_entail
  · rintro sm hpcm hrunm ⟨hspm, halm, hphysm, hpermm, hbrkm, hprocm, hcsm,
      h19m, h1m, h3m, h0m⟩
    have hFinish := nontrivial_kept_finish γ tp brkStart bf ivs st g idx s0 sm hg hi hs hCnt
      hMask hNotAll hpcm hrunm hspm hal hprocm hbrkm hpermm hcsm htp hbrks h19m h1m h3m
    refine SepWP.weaken_pre ?_ (SepWP.mono hFinish ?_)
    · dsimp only [Rest, MallocngCoreStInflightA]
      rw [hbrkm, pure_sepConj_of_true hwf, hBm]
      sep_entail
    · rintro sf Q _ _ ⟨hspf, hcsf, hphysf, hpermf, hbrkf, hprocf, h0f, h1f, hQ⟩
      refine ⟨hspf, hcsf, hphysf.trans hphysm, hpermf, hbrkf, hprocf, h0f, h1f, ?_⟩
      rw [stackFrameAt_eq_memRegion s0.sp 224] at hQ
      exact hQ

end CaseStudies.AlloyRlp.Proofs.TierCFree
