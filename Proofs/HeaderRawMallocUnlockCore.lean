module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawMallocUnlock

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

set_option maxHeartbeats 8000000
set_option Elab.async false

theorem raw_malloc_lock_addr [RlpRawPlaced] :
    rawPl27.ρ "__malloc_lock" = (rawAllocatorAddrs rawMpl).lock := by
  rw [raw_allocator_addrs]
  have hl : lookupBlockSym "__malloc_lock" alloyRlpTierCHeapMultiLib.blocks = none := by decide
  simp [rawPl27, MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, hl,
    heapMallocngAddrs, mallocngAddrsOfPlacement]

/-- Invoke the actual unlock using the zero lock word owned by the full
original core. All core resources are recovered exactly through the RET. -/
theorem raw_malloc_unlock_core [RlpRawPlaced] (s0 : State) (st : MallocngSt)
    (inflight liveCost peakCost : Nat) (γ : GhostName)
    (hpc : s0.pc = rawPl27.base + 416#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx0 : s0.readReg64 .x0 = rawPl27.ρ "__malloc_lock")
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl s0.mem) :
    SepWP (rawPC27.rebase rawPl27.base (fun _ => none)) (rawPl27.base + 420#64) s0
      (MallocngCoreStInflightA inflight γ (rawAllocatorAddrs rawMpl)
        s0.brkStart s0.brk liveCost peakCost st)
      (sepPost (fun sf => sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧
        MallocngProcPreserved s0 sf ∧ sf.brk = s0.brk ∧ sf.mem = s0.mem ∧
        sf.physMemAvail = s0.physMemAvail ∧ physPlusRw sf = physPlusRw s0 ∧
        alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl sf.mem)
        (MallocngCoreStInflightA inflight γ (rawAllocatorAddrs rawMpl)
          s0.brkStart s0.brk liveCost peakCost st)) := by
  let A := rawAllocatorAddrs rawMpl
  let F := ⌜MallocngWFInflight inflight A.base s0.brkStart s0.brk liveCost peakCost st⌝ ∗
    MallocngLiveAuth γ st.liveMap ∗ (A.ctx ↦ₛ st.ctx.toBytes) ∗
    (A.replaced ↦₃₂ 0#32) ∗ (A.aaReplaced ↦₃₂ 0#32) ∗
    ((A.libc + 8#64) ↦₆₄ st.auxvPtr) ∗ MallocngAuxvState γ st.auxvPtr st.auxvSnap ∗
    ByteMap st.masterDom (OwnedRwByte st) st.byteVal ∗
    ProtNoneByteMap st.masterDom (OwnedProtNoneByte st) st.byteVal ∗
    MappedSet st.masterDom (OwnedMappedByte st)
  refine SepWP.done_sepPost (raw_malloc_unlock_zero s0 A.lock hpc hrun hsp
    (by simpa only [A, raw_malloc_lock_addr] using hx0) hcl)
    (F := F) ?_ (fun _ _ _ h => h) ?_
  · unfold MallocngCoreStInflightA F A
    sep_entail
  · unfold MallocngCoreStInflightA F A
    sep_entail

/-- Extend the exact retained prefix history across the real unlock's
memory/physical/brk/callee-register preservation. -/
theorem raw_malloc_large_history_after_unlock [RlpRawPlaced]
    {entry sm sc sa s0 sf : State} {st st' : MallocngSt} {m mb req : BitVec 64} {peakCount : Nat}
    (h : RawMallocLargeGroupHistory entry sm sc sa s0 st st' m mb req peakCount)
    (hcs : CalleeSavedPreserved s0 sf) (hmem : sf.mem = s0.mem)
    (hphys : sf.physMemAvail = s0.physMemAvail) (hbrk : sf.brk = s0.brk) :
    RawMallocLargeGroupHistory entry sm sc sa sf st st' m mb req peakCount := by
  exact ⟨h.mmapStable, h.mapping, h.sequenceState, h.metaReturn, h.metaRw, h.metaPhysical,
    h.metaX0, h.caller, h.metaNoOrphan, h.metaDelta, h.metaUpgrade,
    hcs.2.2.2.1.trans h.groupMeta, hcs.1.trans h.groupCounter,
    by simpa only [hmem] using h.groupNoOrphan,
    by simpa only [hmem] using h.groupPerm, hphys.trans h.groupPhysical,
    hbrk.trans h.groupBrk, by simpa only [hphys] using h.physical⟩

/-- All anchored storage remains owned after unlock; only its pure
history/current-brk indexing changes, by proved actual preservation. -/
theorem raw_malloc_large_storage_after_unlock [RlpRawPlaced]
    (entry s0 sf : State) (st : MallocngSt) (liveCost peakCost peakCount : Nat)
    (γ : GhostName) (tp req : BitVec 64)
    (hcs : CalleeSavedPreserved s0 sf) (hmem : sf.mem = s0.mem)
    (hphys : sf.physMemAvail = s0.physMemAvail) (hbrk : sf.brk = s0.brk) :
    rawMallocLargeGroupStorage entry s0 st liveCost peakCost peakCount γ tp req ⊢
      rawMallocLargeGroupStorage entry sf st liveCost peakCost peakCount γ tp req := by
  unfold rawMallocLargeGroupStorage
  apply Entails.sepExists_elim; intro sm
  apply Entails.sepExists_elim; intro sc
  apply Entails.sepExists_elim; intro sa
  apply Entails.sepExists_elim; intro st'
  apply Entails.sepExists_elim; intro m
  apply Entails.sepExists_elim; intro mb
  apply Entails.pure_left; intro h
  apply Entails.sepExists_right sm
  apply Entails.sepExists_right sc
  apply Entails.sepExists_right sa
  apply Entails.sepExists_right st'
  apply Entails.sepExists_right m
  apply Entails.sepExists_right mb
  apply Entails.pure_right (raw_malloc_large_history_after_unlock h hcs hmem hphys hbrk)
  rw [hbrk]
  exact Entails.refl _

end CaseStudies.AlloyRlp.Proofs.Raw
