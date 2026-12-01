module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorSlotFastComplete
import VerifiedLibraries.Mallocng.Proofs.PlacedAllocSlotStage2

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib ProofLib.ProgramReflection ProofLib.GenPlacedFetches
open VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
set_option Elab.async false

abbrev tierCSlotSingletonMpl [RlpTierCHeapPlaced] := nestedMpl

gen_block_fetches tierCSlotSingleton 26 alloyRlpTierCHeapMultiLib RlpTierCHeapPlaced 590 rebase rho sub [68 → 164]

@[simp, arm64_norm, wp_norm] theorem tierCSlotSingleton_context [RlpTierCHeapPlaced] :
    tierCSlotSingletonPl26.ρ "__malloc_context" = tierCEnframeStoreAddrs.ctx := by
  have hl : lookupBlockSym "__malloc_context" alloyRlpTierCHeapMultiLib.blocks = none := by decide
  simp only [tierCSlotSingletonPl26, MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, hl]
  rfl

@[simp, arm64_norm] theorem tierCSlotSingletonPC26_rebase_fetch_0x74 [RlpTierCHeapPlaced]
    (b : BitVec 64) (X : String → Option (State → State)) :
    (tierCSlotSingletonPC26.rebase b X).fetch (b + 116#64) =
      some (.addSubImm .W64 .ADD .x0 .x22
        ((lo12Of tierCEnframeStoreAddrs.ctx).truncate 12) false) := by
  exact fetch_rebase_addLo12_of_placeable (w := 0x910002c0#32) (r :=
    { off := 116, kind := .addLo12, sym := "__malloc_context" }) tierCSlotSingletonPlaceable26
    (by rfl_kernel) rfl (Or.inr (by rfl_kernel))
    (hookAtOff?_rebase_of_placeable (b := b) (X := X)
      tierCSlotSingleton26_code_eq tierCSlotSingleton26_tree_size tierCSlotSingletonPlaceable26 (by decide))
    (by rfl_kernel) rfl
    (by simpa only [tierCSlotSingleton_context] using
      (blk_target_ext_zero (lib := tierCSlotSingletonLib26) (pl := tierCSlotSingletonPl26)
        (r := { off := 116, kind := .addLo12, sym := "__malloc_context" })
        (sym := "__malloc_context") rfl (by rfl_kernel) rfl)) rfl rfl

def tierCSlotDequeuedSingleton (st : MallocngSt) (g : GroupDesc) (sc : Nat) : MallocngSt :=
  let g' : GroupDesc := { g with prev := 0#64, next := 0#64 }
  { st with ctx := { st.ctx with active := st.ctx.active.set sc 0#64 }
            groups := st.groups.map (fun u => if u.metaPtr == g.metaPtr then g' else u)
            activeLists := st.activeLists.set sc []
            byteVal := writeBytesToMap st.byteVal g.metaPtr g'.metaBytes }

/-- Real fully-drained singleton dequeue, both link stores, active-head clear
and null dispatch to alloc_group. The entire concrete successor and exact
permissions/physical reserve are reconstructed from the actual writes. -/
theorem tierCAllocatorVm_slot_singleton [RlpTierCHeapPlaced]
    (inflight sc : Nat) (γ : GhostName) (brkStart : BitVec 64) (liveCost peakCost : Nat)
    (st : MallocngSt) (g : GroupDesc) (s : State) (F : SepProp)
    (hwf : MallocngWFInflight inflight tierCEnframeStoreAddrs.base brkStart s.brk liveCost peakCost st)
    (hg : g ∈ st.groups) (hsc : sc < 48) (hGsc : g.sc = sc)
    (hAv0 : g.availMask = 0#32) (hFr0 : g.freedMask = 0#32) (hNext : g.next = g.metaPtr)
    (hHead : ∀ h1 : sc < st.ctx.active.length, st.ctx.active[sc]'h1 = g.metaPtr)
    (hpc : s.pc = tierCSlotSingletonPl26.base + 68#64) (hrun : s.status = .Running)
    (h1 : s.readReg64 .x1 = BitVec.ofNat 64 sc + 10#64)
    (h2 : s.readReg64 .x2 = g.metaPtr) (h3 : s.readReg64 .x3 = tierCEnframeStoreAddrs.ctx)
    (h22 : s.readReg64 .x22 = pageOf tierCEnframeStoreAddrs.ctx)
    (h23 : s.readReg64 .x23 = BitVec.ofNat 64 sc) :
    let st1 := tierCSlotDequeuedSingleton st g sc
    SepWP (tierCSlotSingletonPC26.rebase tierCSlotSingletonPl26.base (fun _ => none))
      (tierCSlotSingletonPl26.base + 640#64) s
      (MallocngCoreStInflightA inflight γ tierCEnframeStoreAddrs brkStart s.brk liveCost peakCost st ∗ F)
      (fun sf Q => sf.sp = s.sp ∧ sf.brk = s.brk ∧ sf.mem.perm = s.mem.perm ∧
        sf.physMemAvail = s.physMemAvail ∧ MallocngProcPreserved s sf ∧
        calleeSavedVRegs sf = calleeSavedVRegs s ∧ AllocSlotStPres sc st st1 ∧
        totalClaimedSlots st1 = totalClaimedSlots st ∧
        (∀ hAct : sc < st1.ctx.active.length, st1.ctx.active[sc]'hAct = 0#64) ∧
        (∀ r, r ≠ .x0 → r ≠ .x1 → r ≠ .x2 → r ≠ .x4 → sf.readReg64 r = s.readReg64 r) ∧
        (Q ⊢ MallocngCoreStInflightA inflight γ tierCEnframeStoreAddrs brkStart sf.brk liveCost peakCost st1 ∗ F)) := by
  dsimp only
  obtain ⟨hwf1, hCnt, hEff, hDyn, hProt, hMap, hBmFoc, hBmAbs⟩ :=
    tryAvail_dequeue_singleton_absorb hwf hsc hg hGsc (hHead (by rw [hwf.ctx_lens.1]; exact hsc)) hAv0 hFr0 hNext
  obtain ⟨restAct, hCtxFoc, hCtxAbs⟩ := ctx_focus_active tierCEnframeStoreAddrs.ctx st.ctx hwf.ctx_lens.1 hsc 0#64
  have hActAddr := active_slot_addr_eq tierCEnframeStoreAddrs.ctx hsc
  let g1 : GroupDesc := { g with prev := 0#64, next := 0#64 }
  let st1 := tierCSlotDequeuedSingleton st g sc
  have hwf1' : MallocngWFInflight inflight tierCEnframeStoreAddrs.base brkStart s.brk liveCost peakCost st1 := hwf1
  rw [coreSt_eq_parts hwf, hCtxFoc, hBmFoc, GroupDesc.metaBytes_pointsTo, hFr0, hNext]
  simp only [sepConj_assoc]
  wp_steps 5
  wp_str64_perm m1 hm1
  wp_steps 3
  wp_stp64_perm m2 hm2
  wp_steps
  apply SepWP.done
  · rfl
  · exact hrun
  · refine ⟨rfl, rfl, hm2.trans hm1, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl,
      ⟨rfl, rfl, hEff, hCnt, rfl, hDyn, by simp [st1, tierCSlotDequeuedSingleton],
        fun k hk hk1 hne => List.getElem_set_ne (by omega : sc ≠ k) hk1,
        groupsGrpMono_map_ite hg g.metaPtr rfl (Nat.le_refl _)⟩,
      ?_, (fun _ => by simp [st1, tierCSlotDequeuedSingleton]), ?_, ?_⟩
    · show (List.map _ (List.map _ st.groups)).sum = (List.map _ st.groups).sum
      rw [List.map_map]; congr 1
      apply List.map_congr_left
      intro u hu
      dsimp only [Function.comp]
      split
      · rename_i hm
        rw [mem_groups_eq_of_metaPtr hwf.groups_nodup.1 hu hg (beq_iff_eq.mp hm)]
      · rfl
    · intro r r0 r1 r2 r4
      simp only [arm64_norm, State.readReg64_writeReg64_ne, ne_eq, r0, r1, r2, r4, not_false_eq_true]
    · change (((tierCEnframeStoreAddrs.ctx + 80#64 + BitVec.ofNat 64 (8 * sc)) ↦₆₄ 0#64) ∗ restAct) =
        (tierCEnframeStoreAddrs.ctx ↦ₛ st1.ctx.toBytes) at hCtxAbs
      change ((g.metaPtr ↦ₛ g1.metaBytes) ∗
        ByteMap st.masterDom (fun a => OwnedRwByte st a ∧ ¬ InRegion g.metaPtr 40 a) st.byteVal) =
        ByteMap st1.masterDom (OwnedRwByte st1) st1.byteVal at hBmAbs
      change ProtNoneByteMap st.masterDom (OwnedProtNoneByte st) st.byteVal =
        ProtNoneByteMap st1.masterDom (OwnedProtNoneByte st1) st1.byteVal at hProt
      change MappedSet st.masterDom (OwnedMappedByte st) = MappedSet st1.masterDom (OwnedMappedByte st1) at hMap
      change _ ⊢ MallocngCoreStInflightA inflight γ tierCEnframeStoreAddrs brkStart s.brk liveCost peakCost st1 ∗ F
      rw [coreSt_eq_parts hwf1', ← hCtxAbs]
      rw [← hBmAbs, ← hProt, ← hMap]
      have hFixed : MallocngCoreFixedA γ tierCEnframeStoreAddrs st1 = MallocngCoreFixedA γ tierCEnframeStoreAddrs st := rfl
      rw [hFixed, GroupDesc.metaBytes_pointsTo]
      dsimp only [g1]
      rw [hFr0]
      simp only [sepConj_assoc]
      exact Entails.refl _

end CaseStudies.AlloyRlp.Proofs
