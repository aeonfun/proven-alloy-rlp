module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorSlotPopCore
import VerifiedLibraries.Mallocng.Proofs.PlacedAllocSlotStage2

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib
open VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
set_option Elab.async false

/-- Available-slot dispatch with the entire concrete heap retained. The nonzero
metadata address is derived from its actual owned metadata slot. -/
theorem tierCAllocatorVm_slot_available_core [RlpTierCHeapPlaced]
    (inflight : Nat) (γ : GhostName) (brkStart : BitVec 64) (liveCost peakCost : Nat)
    (st : MallocngSt) (g : GroupDesc) (s : State) (F : SepProp)
    (hwf : MallocngWFInflight inflight tierCEnframeStoreAddrs.base brkStart s.brk liveCost peakCost st)
    (hg : g ∈ st.groups) (hAvNe : g.availMask ≠ 0#32)
    (hpc : s.pc = tierCSlotDispatchPl26.base + 48#64) (hrun : s.status = .Running)
    (h2 : s.readReg64 .x2 = g.metaPtr) :
    SepWP (tierCSlotDispatchPC26.rebase tierCSlotDispatchPl26.base (fun _ => none))
      (tierCSlotDispatchPl26.base + 520#64) s
      (MallocngCoreStInflightA inflight γ tierCEnframeStoreAddrs brkStart s.brk liveCost peakCost st ∗ F)
      (sepPost (fun sf => sf.sp = s.sp ∧ sf.mem = s.mem ∧ sf.brk = s.brk ∧
        sf.physMemAvail = s.physMemAvail ∧ MallocngProcPreserved s sf ∧ calleeSavedVRegs sf = calleeSavedVRegs s ∧
        sf.readReg32 .x0 = g.availMask ∧
        ∀ r, r ≠ .x0 → sf.readReg64 r = s.readReg64 r)
        (MallocngCoreStInflightA inflight γ tierCEnframeStoreAddrs brkStart s.brk liveCost peakCost st ∗ F)) := by
  have hNe : g.metaPtr ≠ 0#64 := by
    intro hz
    have hb := (meta_ownedRw_of_mem_groups hwf hg).1
    rw [hz] at hb
    simp at hb
  obtain ⟨rest, hBm⟩ := byteMap_focus_meta hwf hg
  obtain ⟨_, hAv, _, _, _, _, _⟩ := metaBytes_ops g 0 0#32 .claimed
  let tail := (tierCEnframeStoreAddrs.ctx ↦ₛ st.ctx.toBytes) ∗ rest ∗
    ProtNoneByteMap st.masterDom (OwnedProtNoneByte st) st.byteVal ∗
    MappedSet st.masterDom (OwnedMappedByte st) ∗ MallocngCoreFixedA γ tierCEnframeStoreAddrs st ∗ F
  have hp : (MallocngCoreStInflightA inflight γ tierCEnframeStoreAddrs brkStart s.brk liveCost peakCost st ∗ F) =
      ((g.metaPtr ↦ₛ g.metaBytes) ∗ tail) := by
    rw [coreSt_eq_parts hwf, hBm]; dsimp only [tail]; ac_rfl
  rw [hp]
  refine heapVecU8_seq_frame (tierCAllocatorVm_slot_available s g.metaPtr g.metaBytes g.availMask
    (by simp [GroupDesc.metaBytes]) hAv hNe hAvNe hpc hrun h2) ?_
  intro sf Q hpcf hrunf ⟨hsf, he⟩
  apply SepWP.done hpcf hrunf
  exact ⟨hsf, sepConj_mono_left he⟩

end CaseStudies.AlloyRlp.Proofs
