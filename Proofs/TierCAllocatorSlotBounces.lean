/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorSlotActivate
import VerifiedLibraries.Mallocng.Proofs.PlacedAllocSlotStage2

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib ProofLib.ProgramReflection ProofLib.GenPlacedFetches
open VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
set_option Elab.async false

abbrev tierCSlotBouncesMpl [RlpTierCHeapPlaced] := nestedMpl

gen_block_fetches tierCSlotBounces 26 alloyRlpTierCHeapMultiLib RlpTierCHeapPlaced 590 rebase rho sub
  [492 → 516, 596 → 628]

abbrev tierCSlotSaved4 (sp0 r19 r20 r27 r28 : BitVec 64) : SepProp :=
  ((sp0 - 80#64) ↦₆₄ r19) ∗ ((sp0 - 72#64) ↦₆₄ r20) ∗
  ((sp0 - 16#64) ↦₆₄ r27) ∗ ((sp0 - 8#64) ↦₆₄ r28)

@[simp, arm64_norm, wp_norm] theorem tierCSlotBounces_context [RlpTierCHeapPlaced] :
    tierCSlotBouncesPl26.ρ "__malloc_context" = tierCEnframeStoreAddrs.ctx := by
  have hl : lookupBlockSym "__malloc_context" alloyRlpTierCHeapMultiLib.blocks = none := by decide
  simp only [tierCSlotBouncesPl26, MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, hl]
  rfl

@[simp, arm64_norm] theorem tierCSlotBouncesPC26_rebase_fetch_0x254 [RlpTierCHeapPlaced]
    (b : BitVec 64) (X : String → Option (State → State)) :
    (tierCSlotBouncesPC26.rebase b X).fetch (b + 596#64) =
      some (.addSubImm .W64 .ADD .x3 .x22
        ((lo12Of tierCEnframeStoreAddrs.ctx).truncate 12) false) := by
  exact fetch_rebase_addLo12_of_placeable (w := 0x910002c3#32) (r :=
    { off := 596, kind := .addLo12, sym := "__malloc_context" }) tierCSlotBouncesPlaceable26
    (by rfl_kernel) rfl (Or.inr (by rfl_kernel))
    (hookAtOff?_rebase_of_placeable (b := b) (X := X)
      tierCSlotBounces26_code_eq tierCSlotBounces26_tree_size tierCSlotBouncesPlaceable26 (by decide))
    (by rfl_kernel) rfl
    (by simpa only [tierCSlotBounces_context] using
      (blk_target_ext_zero (lib := tierCSlotBouncesLib26) (pl := tierCSlotBouncesPl26)
        (r := { off := 596, kind := .addLo12, sym := "__malloc_context" })
        (sym := "__malloc_context") rfl (by rfl_kernel) rfl)) rfl rfl


/-- Actual bounces range/zero/decrement cases and four saved-register restores,
with complete concrete heap and exact physical/permission preservation. -/
theorem tierCAllocatorVm_slot_bounces [RlpTierCHeapPlaced]
    {inflight sc : Nat} (hsc : sc < 48) {γ : GhostName}
    {sp0 r19 r20 r27 r28 brkStart : BitVec 64}
    {liveCost peakCost : Nat} {st : MallocngSt} {g : GroupDesc}
    (hg : g ∈ st.groups) (hScEq : g.sc = sc)
    (s : State) (Frame : SepProp)
    (hpc : s.pc = tierCSlotBouncesPl26.base + 492#64) (hrun : s.status = .Running)
    (hsp : s.sp = sp0 - 96#64) (hsAl : s.spAligned = true)
    (hx2 : s.readReg64 .x2 = g.metaPtr)
    (hx22 : s.readReg64 .x22 = Obj.pageOf tierCEnframeStoreAddrs.ctx) :
    SepWP (tierCSlotBouncesPC26.rebase tierCSlotBouncesPl26.base (fun _ => none))
      (tierCSlotBouncesPl26.base + 520#64) s
      (tierCSlotSaved4 sp0 r19 r20 r27 r28 ∗
       MallocngCoreStInflightA inflight γ tierCEnframeStoreAddrs brkStart s.brk liveCost peakCost st ∗ Frame)
      (fun sf P_f =>
        ∃ st1 : MallocngSt,
          sf.status = .Running ∧ sf.sp = sp0 - 96#64 ∧ sf.spAligned = true ∧
          PureStatePres s sf ∧ sf.mem.perm = s.mem.perm ∧ sf.physMemAvail = s.physMemAvail ∧
          AllocSlotStPres sc st st1 ∧
          st1.groups = st.groups ∧ st1.ctx.active = st.ctx.active ∧
          sf.readReg64 .x0 = s.readReg64 .x0 ∧ sf.readReg64 .x2 = g.metaPtr ∧
          sf.readReg64 .x19 = r19 ∧ sf.readReg64 .x20 = r20 ∧
          sf.readReg64 .x27 = r27 ∧ sf.readReg64 .x28 = r28 ∧
          (∀ r, r ≠ .x1 → r ≠ .x3 → r ≠ .x19 → r ≠ .x20 → r ≠ .x27 → r ≠ .x28 →
            sf.readReg64 r = s.readReg64 r) ∧
          P_f = (tierCSlotSaved4 sp0 r19 r20 r27 r28 ∗
            MallocngCoreStInflightA inflight γ tierCEnframeStoreAddrs brkStart sf.brk liveCost peakCost st1 ∗ Frame))
      (fun _ => ⌜False⌝) := by
  conv => arg 4; rw [← sepConj_assoc, sepConj_comm (tierCSlotSaved4 _ _ _ _ _), sepConj_assoc]
  apply sepWP_coreSt_wf; intro hwf
  obtain ⟨hLast, hMapLt⟩ := group_lastIdx_maplen_bounds hwf hg
  obtain ⟨RestMeta, hBmMeta⟩ := byteMap_focus_meta hwf hg
  have hPkdSc := (GroupDesc.packedWord_fields g hLast (by omega) hMapLt).2.2.2
  refine SepWP.seq (mid := tierCSlotBouncesPl26.base + 500#64)
    (Mid := fun s1 P1 =>
      s1.sp = sp0 - 96#64 ∧ s1.spAligned = true ∧ PureStatePres s s1 ∧ s1.mem = s.mem ∧ s1.physMemAvail = s.physMemAvail ∧
      s1.readReg64 .x0 = s.readReg64 .x0 ∧
      s1.readReg64 .x1 = BitVec.ofNat 64 sc ∧
      s1.readReg64 .x2 = g.metaPtr ∧
      s1.readReg64 .x22 = Obj.pageOf tierCEnframeStoreAddrs.ctx ∧
      (∀ r, r ≠ .x1 → s1.readReg64 r = s.readReg64 r) ∧
      P1 = (MallocngCoreStInflightA inflight γ tierCEnframeStoreAddrs brkStart s.brk liveCost peakCost st ∗
        tierCSlotSaved4 sp0 r19 r20 r27 r28 ∗ Frame)) ?_ ?_
  · conv => arg 4; rw [coreSt_eq_parts hwf, hBmMeta, GroupDesc.metaBytes_pointsTo]; simp only [sepConj_assoc]; rw [split_m32 g.metaPtr g.packedWord]; simp only [sepConj_assoc]
    wp_steps 2
    refine SepWP.done rfl (by simp [hrun])
      ⟨by simpa using hsp, by simpa [State.spAligned] using hsAl, psp_rfl, rfl, rfl,
       by simp, by simp [← hScEq], by simpa using hx2, by simpa using hx22,
       fun r hr1 => by simp only [State.readReg64_setPC, State.readReg64_writeReg64_ne _ _ _ _ hr1], ?_⟩
    conv => rhs; rw [coreSt_eq_parts hwf, hBmMeta, GroupDesc.metaBytes_pointsTo]; simp only [sepConj_assoc]; rw [split_m32 g.metaPtr g.packedWord]; simp only [sepConj_assoc]
  · rintro s1 P1 hpc1 hrun1 ⟨hsp1, hal1, hpsp1, hmem1, hphys1, hs1_0, hs1_1, hs1_2, hs1_22, hr1, rfl⟩
    have hTruncSc : BitVec.setWidth 32 (BitVec.ofNat 64 sc) = BitVec.ofNat 32 sc := by bv_omega
    wp_steps 3
    wp_if hLs
    · obtain ⟨hBncIff, hBncProps⟩ := bounces_bv_props tierCEnframeStoreAddrs.ctx hsc
      obtain ⟨hScLo, hScHi⟩ := hBncIff.mp hLs
      obtain ⟨hk32, hBncAddr⟩ := hBncProps hScLo hScHi
      have hkB : sc - 7 < st.ctx.bounces.length := hwf.ctx_lens.2.2.2.1 ▸ hk32
      obtain ⟨RestBnc, hCtxFoc, hCtxAbs⟩ :=
        ctx_focus_bounces tierCEnframeStoreAddrs.ctx st.ctx hwf.ctx_lens.1 hwf.ctx_lens.2.1
          hwf.ctx_lens.2.2.1 hwf.ctx_lens.2.2.2.1 hk32 ((st.ctx.bounces[sc - 7]'hkB) - 1#8)
      by_cases hBz : st.ctx.bounces[sc - 7]'hkB = 0#8
      · have hCtxFoc0 : (tierCEnframeStoreAddrs.ctx ↦ₛ st.ctx.toBytes) =
            (((tierCEnframeStoreAddrs.ctx + 880#64 + BitVec.ofNat 64 (sc - 7)) ↦₈ 0#8) ∗ RestBnc) := by
          simpa [hBz] using hCtxFoc
        conv => arg 4; rw [coreSt_eq_parts hwf, hCtxFoc0]; simp only [tierCSlotSaved4, sepConj_assoc]
        wp_steps
        have hBrkEq : s1.brk = s.brk := hpsp1.2.1
        have hwf' : MallocngWFInflight inflight tierCEnframeStoreAddrs.base brkStart s1.brk liveCost peakCost st :=
          hBrkEq.symm ▸ hwf
        refine SepWP.done rfl (by simp [hrun1])
          ⟨st, by simp [hrun1], by simpa using hsp1, by simpa [State.spAligned] using hal1,
           hpsp1.trans psp_rfl, congrArg Memory.perm hmem1, hphys1, AllocSlotStPres.rfl, rfl, rfl,
           by simpa using hs1_0, by simpa using hs1_2,
           by simp, by simp, by simp, by simp,
           fun r r1 r3 r19 r20 r27 r28 => by
             simp only [State.readReg64_setPC, State.readReg64_setMem, State.readReg64_setPState,
               State.readReg64_writeReg64_ne, ne_eq, r1, r3, r19, r20, r27, r28, not_false_eq_true]
             exact hr1 r r1, ?_⟩
        simp only [State.setPC, State.setPState, State.writeReg64] at hwf' ⊢
        conv => rhs; rw [← sepConj_assoc, sepConj_comm (tierCSlotSaved4 _ _ _ _ _), sepConj_assoc, coreSt_eq_parts hwf', hCtxFoc0]; simp only [tierCSlotSaved4, sepConj_assoc]
      · have hwf1 := tryAvail_dec_bounces_wf hwf hg hk32 hBz
        conv => arg 4; rw [coreSt_eq_parts hwf, hCtxFoc]; simp only [tierCSlotSaved4, sepConj_assoc]
        wp_steps 5
        wp_str8_perm mm1 hmm1
        wp_steps
        let st1 : MallocngSt :=
          { st with ctx := { st.ctx with bounces := st.ctx.bounces.set (sc - 7) ((st.ctx.bounces[sc - 7]'hkB) - 1#8) } }
        have hBrkEq : s1.brk = s.brk := hpsp1.2.1
        have hwf1' : MallocngWFInflight inflight tierCEnframeStoreAddrs.base brkStart s1.brk liveCost peakCost st1 :=
          hBrkEq.symm ▸ hwf1
        refine SepWP.done rfl (by simp [hrun1])
          ⟨st1, by simp [hrun1], by simpa using hsp1, by simpa [State.spAligned] using hal1,
           hpsp1.trans psp_rfl, hmm1.trans (congrArg Memory.perm hmem1), hphys1,
           ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ _ _ _ => rfl, Cost.GroupsGrpMono.refl _⟩,
           rfl, rfl,
           by simpa using hs1_0, by simpa using hs1_2,
           by simp, by simp, by simp, by simp,
           fun r r1 r3 r19 r20 r27 r28 => by
             simp only [State.readReg64_setPC, State.readReg64_setMem, State.readReg64_setPState,
               State.readReg64_writeReg64_ne, ne_eq, r1, r3, r19, r20, r27, r28, not_false_eq_true]
             exact hr1 r r1, ?_⟩
        simp only [State.setPC, State.setMem, State.setPState, State.writeReg64] at hwf1' ⊢
        have hFix : MallocngCoreFixedA γ tierCEnframeStoreAddrs st = MallocngCoreFixedA γ tierCEnframeStoreAddrs st1 := rfl
        have hBmEq : ByteMap st.masterDom (OwnedRwByte st) st.byteVal =
            ByteMap st1.masterDom (OwnedRwByte st1) st1.byteVal := rfl
        have hProtEq : ProtNoneByteMap st.masterDom (OwnedProtNoneByte st) st.byteVal =
            ProtNoneByteMap st1.masterDom (OwnedProtNoneByte st1) st1.byteVal := rfl
        have hMapEq : MappedSet st.masterDom (OwnedMappedByte st) =
            MappedSet st1.masterDom (OwnedMappedByte st1) := rfl
        rw [sub1_w32_byte]
        conv => rhs; rw [← sepConj_assoc, sepConj_comm (tierCSlotSaved4 _ _ _ _ _), sepConj_assoc, coreSt_eq_parts hwf1', ← hCtxAbs, ← hBmEq, ← hProtEq, ← hMapEq, ← hFix]; dsimp only [st1]; simp only [tierCSlotSaved4, sepConj_assoc]
    · conv => arg 4; simp only [tierCSlotSaved4, sepConj_assoc]
      wp_steps
      have hBrkEq : s1.brk = s.brk := hpsp1.2.1
      refine SepWP.done rfl (by simp [hrun1])
        ⟨st, by simp [hrun1], by simpa using hsp1, by simpa [State.spAligned] using hal1,
         hpsp1.trans psp_rfl, congrArg Memory.perm hmem1, hphys1, AllocSlotStPres.rfl, rfl, rfl,
         by simpa using hs1_0, by simpa using hs1_2,
         by simp, by simp, by simp, by simp,
           fun r r1 r3 r19 r20 r27 r28 => by
             simp only [State.readReg64_setPC, State.readReg64_setMem, State.readReg64_setPState,
               State.readReg64_writeReg64_ne, ne_eq, r1, r3, r19, r20, r27, r28, not_false_eq_true]
             exact hr1 r r1, ?_⟩
      simp only [State.setPC, State.setPState, State.writeReg64, hBrkEq]
      simp only [tierCSlotSaved4, sepConj_assoc]
      generalize MallocngCoreStInflightA inflight γ tierCEnframeStoreAddrs brkStart s.brk liveCost peakCost st = CS
      ac_rfl


end CaseStudies.AlloyRlp.Proofs
