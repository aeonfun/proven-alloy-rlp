module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorSlotDispatchCore
import VerifiedLibraries.Mallocng.Proofs.PlacedAllocSlotStage2
import VerifiedLibraries.Mallocng.Proofs.PlacedMallocImplHelpers3

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib
open VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
set_option Elab.async false

/-- Original slot entry with the concrete context load derived from the full
heap invariant and active-head relation. Arbitrary W32 class high bits remain
allowed; the original saved-register words are returned as actual ownership. -/
theorem tierCAllocatorVm_slot_entry_core [RlpTierCHeapPlaced]
    (inflight sc req : Nat) (γ : GhostName) (brkStart : BitVec 64) (liveCost peakCost : Nat)
    (st : MallocngSt) (g : GroupDesc) (s0 : State) (F : SepProp)
    (u29 u30 u21 u22 u23 u24 u25 u26 : BitVec 64)
    (hwf : MallocngWFInflight inflight tierCEnframeStoreAddrs.base brkStart s0.brk liveCost peakCost st)
    (hsc : sc < 48)
    (hHead : ∀ h1 : sc < st.ctx.active.length, st.ctx.active[sc]'h1 = g.metaPtr)
    (h0 : (s0.readReg32 .x0).toNat = sc) (h1 : (s0.readReg64 .x1).toNat = req)
    (hpc : s0.pc = tierCSlotEntryPl26.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) :
    SepWP (tierCSlotEntryPC26.rebase tierCSlotEntryPl26.base (fun _ => none))
      (tierCSlotEntryPl26.base + 48#64) s0
      (tierCSlotSaved8 s0.sp u29 u30 u21 u22 u23 u24 u25 u26 ∗
       MallocngCoreStInflightA inflight γ tierCEnframeStoreAddrs brkStart s0.brk liveCost peakCost st ∗ F)
      (fun sf Q => (sf.sp = s0.sp - 96#64 ∧ sf.brk = s0.brk ∧
        sf.mem.perm = s0.mem.perm ∧ sf.physMemAvail = s0.physMemAvail ∧
        MallocngProcPreserved s0 sf ∧
        sf.readReg64 .x0 = s0.readReg64 .x0 ∧ sf.readReg64 .x1 = BitVec.ofNat 64 (sc + 10) ∧
        sf.readReg64 .x2 = g.metaPtr ∧ sf.readReg64 .x3 = tierCEnframeStoreAddrs.ctx ∧
        sf.readReg64 .x19 = s0.readReg64 .x19 ∧ sf.readReg64 .x20 = s0.readReg64 .x20 ∧
        sf.readReg64 .x21 = BitVec.ofNat 64 sc ∧ sf.readReg64 .x22 = pageOf tierCEnframeStoreAddrs.ctx ∧
        sf.readReg64 .x23 = BitVec.ofNat 64 sc ∧ sf.readReg64 .x24 = s0.readReg64 .x24 ∧
        sf.readReg64 .x25 = BitVec.ofNat 64 req ∧ sf.readReg64 .x26 = s0.readReg64 .x26 ∧
        sf.readReg64 .x27 = s0.readReg64 .x27 ∧ sf.readReg64 .x28 = s0.readReg64 .x28 ∧
        sf.readReg64 .lr = s0.readReg64 .lr ∧ calleeSavedVRegs sf = calleeSavedVRegs s0) ∧
        (Q ⊢ tierCSlotSaved8 s0.sp (s0.readReg64 .x29) (s0.readReg64 .lr)
          (s0.readReg64 .x21) (s0.readReg64 .x22) (s0.readReg64 .x23) (s0.readReg64 .x24)
          (s0.readReg64 .x25) (s0.readReg64 .x26) ∗
          MallocngCoreStInflightA inflight γ tierCEnframeStoreAddrs brkStart sf.brk liveCost peakCost st ∗ F)) := by
  obtain ⟨hAct, hUse, hUnm, hBnc, hPad, _⟩ := hwf.ctx_lens
  have hPad7 : st.ctx.seqPad.length = 7 := by rw [hPad]; rfl
  have hPack := (ctxBytes_ops st.ctx hAct hUse hUnm hBnc hPad7).2.2.1 sc hsc
  have hRead : ByteSlice.readLE st.ctx.toBytes (80 + 8 * sc) 8 = g.metaPtr := by
    rw [← ByteSlice.pack64_eq_readLE_8]
    exact hPack.trans (hHead (by omega))
  have hCtxLen : st.ctx.toBytes.length = 928 := by
    have hFL : ∀ xs : List (BitVec 64), (xs.flatMap unpack64).length = 8 * xs.length := fun xs => by
      induction xs with | nil => rfl | cons _ _ ih => simp [ih]; omega
    simp [CtxFields.toBytes, hFL, hAct, hUse, hUnm, hBnc, hPad7]
  let tail := ByteMap st.masterDom (OwnedRwByte st) st.byteVal ∗
    ProtNoneByteMap st.masterDom (OwnedProtNoneByte st) st.byteVal ∗
    MappedSet st.masterDom (OwnedMappedByte st) ∗ MallocngCoreFixedA γ tierCEnframeStoreAddrs st ∗ F
  have hp : (tierCSlotSaved8 s0.sp u29 u30 u21 u22 u23 u24 u25 u26 ∗
      MallocngCoreStInflightA inflight γ tierCEnframeStoreAddrs brkStart s0.brk liveCost peakCost st ∗ F) =
      ((tierCSlotSaved8 s0.sp u29 u30 u21 u22 u23 u24 u25 u26 ∗
        (tierCEnframeStoreAddrs.ctx ↦ₛ st.ctx.toBytes)) ∗ tail) := by
    rw [coreSt_eq_parts hwf]; dsimp only [tail]; ac_rfl
  rw [hp]
  refine heapVecU8_seq_frame (tierCAllocatorVm_slot_entry s0 sc req st.ctx.toBytes g.metaPtr
    u29 u30 u21 u22 u23 u24 u25 u26 hsc hCtxLen hRead h0 h1 hpc hrun hsp) ?_
  intro sf Q hpcf hrunf ⟨hsf, he⟩
  apply SepWP.done hpcf hrunf
  refine ⟨hsf, Entails.trans (sepConj_mono_left he) (Entails.of_eq ?_)⟩
  rw [hsf.2.1, coreSt_eq_parts hwf]; dsimp only [tail]; ac_rfl

end CaseStudies.AlloyRlp.Proofs
