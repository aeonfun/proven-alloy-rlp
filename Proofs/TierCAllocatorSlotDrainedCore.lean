module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorSlotReuseReturn

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib
open VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
set_option Elab.async false

/-- Real null/available dispatch followed by both additional saved-register
stores on the drained path. Metadata validity comes from the concrete owned
heap; every permission and physical byte is retained. -/
theorem tierCAllocatorVm_slot_drained_core [RlpTierCHeapPlaced]
    (inflight : Nat) (γ : GhostName) (brkStart : BitVec 64) (liveCost peakCost : Nat)
    (st : MallocngSt) (g : GroupDesc) (s : State) (F : SepProp)
    (u19 u20 u27 u28 : BitVec 64)
    (hwf : MallocngWFInflight inflight tierCEnframeStoreAddrs.base brkStart s.brk liveCost peakCost st)
    (hg : g ∈ st.groups) (hAv0 : g.availMask = 0#32)
    (hpc : s.pc = tierCSlotDispatchPl26.base + 48#64) (hrun : s.status = .Running)
    (hal : s.spAligned = true) (h2 : s.readReg64 .x2 = g.metaPtr) :
    SepWP (tierCSlotDispatchPC26.rebase tierCSlotDispatchPl26.base (fun _ => none))
      (tierCSlotDispatchPl26.base + 68#64) s
      (tierCSlotExtraSaved s.sp u19 u20 u27 u28 ∗
       MallocngCoreStInflightA inflight γ tierCEnframeStoreAddrs brkStart s.brk liveCost peakCost st ∗ F)
      (sepPost (fun sf => sf.sp = s.sp ∧ sf.mem.perm = s.mem.perm ∧ sf.brk = s.brk ∧
        sf.physMemAvail = s.physMemAvail ∧ MallocngProcPreserved s sf ∧ calleeSavedVRegs sf = calleeSavedVRegs s ∧
        sf.readReg32 .x0 = 0#32 ∧
        ∀ r, r ≠ .x0 → sf.readReg64 r = s.readReg64 r)
        (tierCSlotExtraSaved s.sp (s.readReg64 .x19) (s.readReg64 .x20)
          (s.readReg64 .x27) (s.readReg64 .x28) ∗
         MallocngCoreStInflightA inflight γ tierCEnframeStoreAddrs brkStart s.brk liveCost peakCost st ∗ F)) := by
  have hNe : g.metaPtr ≠ 0#64 := by
    intro hz
    have hb := (meta_ownedRw_of_mem_groups hwf hg).1
    rw [hz] at hb
    simp at hb
  obtain ⟨rest, hBm⟩ := byteMap_focus_meta hwf hg
  obtain ⟨_, hAv, _, _, _, _, _⟩ := metaBytes_ops g 0 0#32 .claimed
  rw [hAv0] at hAv
  let tail := (tierCEnframeStoreAddrs.ctx ↦ₛ st.ctx.toBytes) ∗ rest ∗
    ProtNoneByteMap st.masterDom (OwnedProtNoneByte st) st.byteVal ∗
    MappedSet st.masterDom (OwnedMappedByte st) ∗ MallocngCoreFixedA γ tierCEnframeStoreAddrs st ∗ F
  have hp : (tierCSlotExtraSaved s.sp u19 u20 u27 u28 ∗
      MallocngCoreStInflightA inflight γ tierCEnframeStoreAddrs brkStart s.brk liveCost peakCost st ∗ F) =
      ((tierCSlotExtraSaved s.sp u19 u20 u27 u28 ∗ (g.metaPtr ↦ₛ g.metaBytes)) ∗ tail) := by
    rw [coreSt_eq_parts hwf, hBm]; dsimp only [tail]; ac_rfl
  rw [hp]
  refine heapVecU8_seq_frame (tierCAllocatorVm_slot_drained s g.metaPtr g.metaBytes
    u19 u20 u27 u28 (by simp [GroupDesc.metaBytes]) hAv hNe hpc hrun hal h2) ?_
  intro sf Q hpcf hrunf ⟨hsf, he⟩
  apply SepWP.done hpcf hrunf
  refine ⟨hsf, Entails.trans (sepConj_mono_left he) (Entails.of_eq ?_)⟩
  rw [coreSt_eq_parts hwf, hBm]; dsimp only [tail]; ac_rfl

@[simp] theorem tierCSlotExtraSaved_sub96 (sp0 r19 r20 r27 r28 : BitVec 64) :
    tierCSlotExtraSaved (sp0 - 96#64) r19 r20 r27 r28 = tierCSlotSaved4 sp0 r19 r20 r27 r28 := by
  have h16 : sp0 - 96#64 + 16#64 = sp0 - 80#64 := by bv_omega
  have h24 : sp0 - 96#64 + 24#64 = sp0 - 72#64 := by bv_omega
  have h80 : sp0 - 96#64 + 80#64 = sp0 - 16#64 := by bv_omega
  have h88 : sp0 - 96#64 + 88#64 = sp0 - 8#64 := by bv_omega
  simp only [tierCSlotExtraSaved, tierCSlotSaved4, h16, h24, h80, h88]

end CaseStudies.AlloyRlp.Proofs
