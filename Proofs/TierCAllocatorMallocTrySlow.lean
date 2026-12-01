module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorMallocSmallFast
import VerifiedLibraries.Mallocng.Proofs.PlacedMallocImplStage2

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
set_option Elab.async false

/-- The exact state preservation of the real malloc fallback test. -/
def TierCAllocatorMallocTryPres (s sf : State) : Prop :=
  sf.sp = s.sp ∧ sf.brk = s.brk ∧ sf.mem = s.mem ∧ sf.physMemAvail = s.physMemAvail ∧
  MallocngProcPreserved s sf ∧ CalleeSavedPreserved s sf

/-- Actual null-head test branches to alloc_slot preparation without reading
metadata or changing memory, process or ABI state. -/
theorem tierCAllocatorVm_malloc_try_empty [RlpTierCHeapPlaced]
    (s : State) (hpc : s.pc = tierCFastPl27.base + 336#64) (hrun : s.status = .Running)
    (h22 : s.readReg64 .x22 = 0#64) :
    SepWP (tierCFastPC27.rebase tierCFastPl27.base (fun _ => none))
      (tierCFastPl27.base + 756#64) s emp
      (sepPost (TierCAllocatorMallocTryPres s) emp) := by
  wp_step
  apply SepWP.done
  · rfl
  · exact hrun
  · exact ⟨⟨rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
      by simp only [CalleeSavedPreserved, calleeSavedVRegs, arm64_norm]⟩, Entails.refl _⟩

/-- Actual nonnull-head metadata load and available-bit test on the drained
branch, through the real jump to alloc_slot preparation. -/
theorem tierCAllocatorVm_malloc_try_drained [RlpTierCHeapPlaced]
    (s : State) (m : BitVec 64) (bs : List (BitVec 8))
    (hLen : bs.length = 40) (hNe : m ≠ 0#64)
    (hAvail : pack32 (bs.getD 24 0#8) (bs.getD 25 0#8) (bs.getD 26 0#8) (bs.getD 27 0#8) = 0#32)
    (hpc : s.pc = tierCFastPl27.base + 336#64) (hrun : s.status = .Running)
    (h22 : s.readReg64 .x22 = m) :
    SepWP (tierCFastPC27.rebase tierCFastPl27.base (fun _ => none))
      (tierCFastPl27.base + 756#64) s (m ↦ₛ bs)
      (sepPost (TierCAllocatorMallocTryPres s) (m ↦ₛ bs)) := by
  wp_step
  wp_if hHead
  · simp [hNe] at hHead
  · wp_step
    try rw [hAvail]
    wp_steps 3
    apply SepWP.done
    · rfl
    · exact hrun
    · exact ⟨⟨rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
        by simp only [CalleeSavedPreserved, calleeSavedVRegs, arm64_norm]⟩, Entails.refl _⟩

/-- Recover concrete metadata ownership from quiescent core, execute either
real fallback branch, and restore the complete original core. The head and
its metadata are derived from WF rather than assumed independently. -/
theorem tierCAllocatorVm_malloc_try_slow [RlpTierCHeapPlaced]
    (s : State) (sc : Nat) (γ : GhostName) (brkStart : BitVec 64)
    (b : MallocngBudget) (st : MallocngSt)
    (hw : MallocngWF tierCEnframeStoreAddrs.base brkStart s.brk b.liveCost b.peakCost st)
    (hsc : sc < 48) (ha : sc < st.ctx.active.length)
    (hEmpty : st.ctx.active[sc]'ha = 0#64 ∨ ∃ g ∈ st.groups,
      g.metaPtr = st.ctx.active[sc]'ha ∧ g.availMask = 0#32)
    (hpc : s.pc = tierCFastPl27.base + 336#64) (hrun : s.status = .Running)
    (h22 : s.readReg64 .x22 = st.ctx.active[sc]'ha) :
    SepWP (tierCFastPC27.rebase tierCFastPl27.base (fun _ => none))
      (tierCFastPl27.base + 756#64) s
      (MallocngCoreStA γ tierCEnframeStoreAddrs brkStart s.brk b.liveCost b.peakCost st)
      (sepPost (TierCAllocatorMallocTryPres s)
        (MallocngCoreStA γ tierCEnframeStoreAddrs brkStart s.brk b.liveCost b.peakCost st)) := by
  by_cases hz : st.ctx.active[sc]'ha = 0#64
  · have hRun := tierCAllocatorVm_malloc_try_empty s hpc hrun (h22.trans hz)
    refine SepWP.bind_sepPost hRun (by simp only [emp_sepConj]; exact Entails.refl _) ?_
    intro sf hpcf hrunf hp
    apply SepWP.done hpcf hrunf
    exact ⟨hp, by simp only [emp_sepConj]; exact Entails.refl _⟩
  · obtain ⟨g, hg, hMeta, hAv⟩ := hEmpty.resolve_left hz
    have hNoRes : st.reservedMetas = [] := by
      have hInf := hw.inflight_wf
      cases he : st.reservedMetas with
      | nil => rfl
      | cons _ _ => rw [he] at hInf; simp at hInf
    have hExt := meta_extract hw hNoRes hg
    let Rest := MallocngLiveAuth γ st.liveMap ∗ (tierCEnframeStoreAddrs.ctx ↦ₛ st.ctx.toBytes) ∗
      (tierCEnframeStoreAddrs.lock ↦₃₂ 0#32) ∗ (tierCEnframeStoreAddrs.replaced ↦₃₂ 0#32) ∗
      (tierCEnframeStoreAddrs.aaReplaced ↦₃₂ 0#32) ∗ ((tierCEnframeStoreAddrs.libc + 8#64) ↦₆₄ st.auxvPtr) ∗
      MallocngAuxvState γ st.auxvPtr st.auxvSnap ∗
      ByteMap st.masterDom (fun a => OwnedRwByte st a ∧ ¬ InRegion g.metaPtr 40 a) st.byteVal ∗
      ProtNoneByteMap st.masterDom (OwnedProtNoneByte st) st.byteVal ∗ MappedSet st.masterDom (OwnedMappedByte st)
    have hSplit : MallocngCoreStA γ tierCEnframeStoreAddrs brkStart s.brk b.liveCost b.peakCost st =
        (g.metaPtr ↦ₛ g.metaBytes) ∗ Rest := by
      change MallocngCoreStInflightA 0 γ tierCEnframeStoreAddrs brkStart s.brk b.liveCost b.peakCost st = _
      have hw' : MallocngWFInflight 0 tierCEnframeStoreAddrs.base brkStart s.brk b.liveCost b.peakCost st := hw
      unfold MallocngCoreStInflightA
      rw [propext ⟨fun _ => trivial, fun _ => hw'⟩, pure_true, emp_sepConj, hExt]
      dsimp only [Rest]
      ac_rfl
    have hAvail := (metaBytes_ops g 0 0#32 .claimed).2.1
    rw [hAv] at hAvail
    have hRun := tierCAllocatorVm_malloc_try_drained s g.metaPtr g.metaBytes
      (by simp [GroupDesc.metaBytes]) (fun hm => hz (hMeta.symm.trans hm)) hAvail hpc hrun (h22.trans hMeta.symm)
    rw [hSplit]
    refine SepWP.bind_sepPost hRun (F := Rest) (Entails.refl _) ?_
    intro sf hpcf hrunf hp
    apply SepWP.done hpcf hrunf
    exact ⟨hp, Entails.refl _⟩

end CaseStudies.AlloyRlp.Proofs
