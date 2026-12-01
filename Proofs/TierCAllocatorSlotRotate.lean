module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorSlotSingleton
import VerifiedLibraries.Mallocng.Proofs.PlacedAllocSlotStage2

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib ProofLib.ProgramReflection ProofLib.GenPlacedFetches
open VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
set_option Elab.async false

abbrev tierCSlotRotateMpl [RlpTierCHeapPlaced] := nestedMpl

gen_block_fetches tierCSlotRotate 26 alloyRlpTierCHeapMultiLib RlpTierCHeapPlaced 590 rebase rho sub
  [68 → 76, 160 → 164]

/-- The actual freed-slot rotation loads the next metadata pointer and updates
the class active head. The full successor invariant identifies the new head,
including the singleton self-rotation case, with exact physical conservation. -/
theorem tierCAllocatorVm_slot_rotate [RlpTierCHeapPlaced]
    (inflight sc : Nat) (γ : GhostName) (brkStart : BitVec 64) (liveCost peakCost : Nat)
    (st : MallocngSt) (g : GroupDesc) (s : State) (F : SepProp)
    (hwf : MallocngWFInflight inflight tierCEnframeStoreAddrs.base brkStart s.brk liveCost peakCost st)
    (hg : g ∈ st.groups) (hsc : sc < 48) (hGsc : g.sc = sc)
    (hAv0 : g.availMask = 0#32) (hFrNe : g.freedMask ≠ 0#32)
    (hHead : ∀ h1 : sc < st.ctx.active.length, st.ctx.active[sc]'h1 = g.metaPtr)
    (hpc : s.pc = tierCSlotRotatePl26.base + 68#64) (hrun : s.status = .Running)
    (h1 : s.readReg64 .x1 = BitVec.ofNat 64 sc + 10#64)
    (h2 : s.readReg64 .x2 = g.metaPtr) (h3 : s.readReg64 .x3 = tierCEnframeStoreAddrs.ctx) :
    SepWP (tierCSlotRotatePC26.rebase tierCSlotRotatePl26.base (fun _ => none))
      (tierCSlotRotatePl26.base + 168#64) s
      (MallocngCoreStInflightA inflight γ tierCEnframeStoreAddrs brkStart s.brk liveCost peakCost st ∗ F)
      (fun sf Q => ∃ st1 : MallocngSt, ∃ g1 ∈ st1.groups,
        sf.sp = s.sp ∧ sf.brk = s.brk ∧ sf.mem.perm = s.mem.perm ∧
        sf.physMemAvail = s.physMemAvail ∧ MallocngProcPreserved s sf ∧
        calleeSavedVRegs sf = calleeSavedVRegs s ∧ AllocSlotStPres sc st st1 ∧
        st1.groups = st.groups ∧ st1.byteVal = st.byteVal ∧
        g1.metaPtr = g.next ∧ g1.sc = sc ∧ g1.availMask = 0#32 ∧ g1.freedMask ≠ 0#32 ∧
        (∀ hAct : sc < st1.ctx.active.length, st1.ctx.active[sc]'hAct = g1.metaPtr) ∧
        (g.activeIdx < g.lastIdx → g.next ≠ g.metaPtr → g1.activeIdx = g1.lastIdx) ∧
        sf.readReg64 .x2 = g1.metaPtr ∧ sf.readReg32 .x4 = g.freedMask ∧
        (∀ r, r ≠ .x0 → r ≠ .x2 → r ≠ .x4 → sf.readReg64 r = s.readReg64 r) ∧
        (Q ⊢ MallocngCoreStInflightA inflight γ tierCEnframeStoreAddrs brkStart sf.brk liveCost peakCost st1 ∗ F)) := by
  obtain ⟨hwfRot, g1, hg1, hM1, hSc1, hAv1, hFr1, hAct1⟩ :=
    tryAvail_rotate_wf hwf hsc hg hGsc (hHead (by rw [hwf.ctx_lens.1]; exact hsc)) hAv0 hFrNe
  obtain ⟨restMeta, hBm⟩ := byteMap_focus_meta hwf hg
  obtain ⟨restAct, hCtxFoc, hCtxAbs⟩ := ctx_focus_active tierCEnframeStoreAddrs.ctx st.ctx hwf.ctx_lens.1 hsc g.next
  have hActAddr := active_slot_addr_eq tierCEnframeStoreAddrs.ctx hsc
  let hL : sc < st.activeLists.length := by rw [hwf.ctx_lens.2.2.2.2.2]; exact hsc
  let st1 : MallocngSt :=
    { st with ctx := { st.ctx with active := st.ctx.active.set sc g.next }
              activeLists := st.activeLists.set sc ((st.activeLists[sc]'hL).tail ++ [g.metaPtr]) }
  have hwf1 : MallocngWFInflight inflight tierCEnframeStoreAddrs.base brkStart s.brk liveCost peakCost st1 := hwfRot
  rw [coreSt_eq_parts hwf, hCtxFoc, hBm, GroupDesc.metaBytes_pointsTo]
  simp only [sepConj_assoc]
  wp_steps 4
  wp_str64_perm m1 hm1
  apply SepWP.done
  · rfl
  · exact hrun
  · refine ⟨st1, g1, hg1, rfl, rfl, hm1, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl,
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, by simp [st1],
        fun k hk hk1 hne => List.getElem_set_ne (by omega : sc ≠ k) hk1, Cost.GroupsGrpMono.refl _⟩,
      rfl, rfl, hM1, hSc1, hAv1, hFr1, (fun _ => by simp [st1, hM1]), hAct1,
      by simpa only [arm64_norm] using hM1.symm, by simp only [arm64_norm], ?_, ?_⟩
    · intro r r0 r2 r4
      simp only [arm64_norm, State.readReg64_writeReg64_ne, ne_eq, r0, r2, r4, not_false_eq_true]
    · change _ ⊢ MallocngCoreStInflightA inflight γ tierCEnframeStoreAddrs brkStart s.brk liveCost peakCost st1 ∗ F
      rw [coreSt_eq_parts hwf1]
      change _ ⊢ (((tierCEnframeStoreAddrs.ctx ↦ₛ ({ st.ctx with active := st.ctx.active.set sc g.next }).toBytes) ∗
        ByteMap st.masterDom (OwnedRwByte st) st.byteVal ∗
        ProtNoneByteMap st.masterDom (OwnedProtNoneByte st) st.byteVal ∗
        MappedSet st.masterDom (OwnedMappedByte st) ∗ MallocngCoreFixedA γ tierCEnframeStoreAddrs st) ∗ F)
      rw [← hCtxAbs, hBm, GroupDesc.metaBytes_pointsTo]
      simp only [sepConj_assoc]
      exact Entails.refl _

end CaseStudies.AlloyRlp.Proofs
