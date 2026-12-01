/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorSlotRotate
import VerifiedLibraries.Mallocng.Proofs.PlacedAllocSlotStage2

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorSlotClaims

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib
open VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
set_option Elab.async false

/-- Actual fully-drained dequeue with two or more groups: both neighbor alias
cases, every link/head store, and complete concrete successor reconstruction. -/
theorem tierCAllocatorVm_slot_dequeue_multi [RlpTierCHeapPlaced]
    (inflight sc : Nat) (γ : GhostName) (brkStart : BitVec 64) (liveCost peakCost : Nat)
    (st : MallocngSt) (g : GroupDesc) (s : State) (F : SepProp)
    (hwf : MallocngWFInflight inflight tierCEnframeStoreAddrs.base brkStart s.brk liveCost peakCost st)
    (hg : g ∈ st.groups) (hsc : sc < 48) (hScEq : g.sc = sc)
    (hAv0 : g.availMask = 0#32) (hFr0 : g.freedMask = 0#32) (hNxNe : g.next ≠ g.metaPtr)
    (hHead : ∀ h1 : sc < st.ctx.active.length, st.ctx.active[sc]'h1 = g.metaPtr)
    (hpc : s.pc = tierCSlotSingletonPl26.base + 68#64) (hrun : s.status = .Running)
    (hx1 : s.readReg64 .x1 = BitVec.ofNat 64 sc + 10#64)
    (hx2 : s.readReg64 .x2 = g.metaPtr) (hx3 : s.readReg64 .x3 = tierCEnframeStoreAddrs.ctx)
    (hx22 : s.readReg64 .x22 = pageOf tierCEnframeStoreAddrs.ctx)
    (hx23 : s.readReg64 .x23 = BitVec.ofNat 64 sc) :
    SepWP (tierCSlotSingletonPC26.rebase tierCSlotSingletonPl26.base (fun _ => none))
      (tierCSlotSingletonPl26.base + 168#64) s
      (MallocngCoreStInflightA inflight γ tierCEnframeStoreAddrs brkStart s.brk liveCost peakCost st ∗ F)
      (fun sf Q => ∃ st1 : MallocngSt, ∃ g1 ∈ st1.groups,
        sf.sp = s.sp ∧ sf.brk = s.brk ∧ sf.mem.perm = s.mem.perm ∧
        sf.physMemAvail = s.physMemAvail ∧ MallocngProcPreserved s sf ∧
        calleeSavedVRegs sf = calleeSavedVRegs s ∧ AllocSlotStPres sc st st1 ∧ TierCSlotClaimsPres st st1 ∧
        g1.sc = sc ∧ g1.availMask = 0#32 ∧ g1.freedMask ≠ 0#32 ∧
        (∀ hAct : sc < st1.ctx.active.length, st1.ctx.active[sc]'hAct = g1.metaPtr) ∧
        sf.readReg64 .x2 = g1.metaPtr ∧
        (∀ r, r ≠ .x0 → r ≠ .x1 → r ≠ .x2 → r ≠ .x4 → sf.readReg64 r = s.readReg64 r) ∧
        (Q ⊢ MallocngCoreStInflightA inflight γ tierCEnframeStoreAddrs brkStart sf.brk liveCost peakCost st1 ∗ F)) := by
  have hHead1 := hHead (by rw [hwf.ctx_lens.1]; exact hsc)
  obtain ⟨RestAct, hCtxFoc, hCtxAbs⟩ := ctx_focus_active tierCEnframeStoreAddrs.ctx st.ctx hwf.ctx_lens.1 hsc g.next
  have hActAddr := active_slot_addr_eq tierCEnframeStoreAddrs.ctx hsc
  obtain ⟨gNext, gPrev, msTl, _, hgNxM, hgNxNe, _, hgPvM, hgPvNe, hGNxNe0, _, _,
    hg1Mem, hg1Meta, hg1Sc, hg1Av0, hg1FrNe, hwf1, hCnt1, hEff1, hDyn1, hPn1, hMp1, hCaseEq, hCaseNe⟩ :=
    tryAvail_dequeue_multi_absorb hwf hsc hg hScEq hHead1 hAv0 hFr0 hNxNe
  let fG : GroupDesc → GroupDesc := fun u =>
    if u.metaPtr == g.metaPtr then { u with prev := 0#64, next := 0#64 }
    else { u with
      prev := if u.metaPtr == g.next then g.prev else u.prev
      next := if u.metaPtr == g.prev then g.next else u.next }
  let bv1 :=
    if g.prev = g.next then
      writeBytesToMap (writeBytesToMap st.byteVal gNext.metaPtr (fG gNext).metaBytes)
        g.metaPtr (fG g).metaBytes
    else
      writeBytesToMap
        (writeBytesToMap (writeBytesToMap st.byteVal gPrev.metaPtr (fG gPrev).metaBytes)
          gNext.metaPtr (fG gNext).metaBytes)
        g.metaPtr (fG g).metaBytes
  let st1 : MallocngSt :=
    { st with
      ctx := { st.ctx with active := st.ctx.active.set sc g.next }
      groups := st.groups.map fG
      activeLists := st.activeLists.set sc (g.next :: msTl)
      byteVal := bv1 }
  have hFlow : TierCSlotClaimsPres st st1 := by
    apply TierCSlotClaimsPres.map fG rfl
    intro u _
    dsimp only [fG]
    split <;> exact ⟨rfl, rfl⟩
  have hFgG : fG g = { g with prev := 0#64, next := 0#64 } := by dsimp only [fG]; simp
  have hNxNeM : (gNext.metaPtr == g.metaPtr) = false :=
    beq_false_of_ne (by rw [hgNxM]; exact hNxNe)
  have hEqNx : (gNext.metaPtr == g.next) = true := by simp [hgNxM]
  dsimp only [fG] at hFgG
  by_cases hPN : g.prev = g.next
  · obtain ⟨_, hBmFoc2, hBmAbs2⟩ := hCaseEq hPN
    have hEqPvNx : (gNext.metaPtr == g.prev) = true := by simp [hgNxM, hPN]
    have hFgNx : fG gNext = { gNext with prev := g.next, next := g.next } := by
      dsimp only [fG]; simp only [hNxNeM, Bool.false_eq_true, ↓reduceIte, hEqNx, hPN]
    dsimp only [fG] at hFgNx
    rw [coreSt_eq_parts hwf, hCtxFoc, hHead1, hBmFoc2, GroupDesc.metaBytes_pointsTo, GroupDesc.metaBytes_pointsTo, hgNxM, hFr0, hPN]; simp only [sepConj_assoc]
    wp_steps 6
    wp_str64_perm mm1 hmm1
    wp_step
    wp_str64_perm mm2 hmm2
    wp_steps 4
    wp_str64_perm mm3 hmm3
    wp_steps 3
    wp_stp64_perm mm4 hmm4
    wp_steps
    refine SepWP.done (by simp) hrun
      ⟨st1, fG gNext, hg1Mem, rfl, rfl,
       hmm4.trans (hmm3.trans (hmm2.trans hmm1)), rfl,
       ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl,
       ⟨rfl, rfl, hEff1, hCnt1, rfl, hDyn1, by simp [st1],
        fun k hk hk1 _ => List.getElem_set_ne (by omega : sc ≠ k) hk1,
        groupsGrpMono_map fG fun u _ => by dsimp only [fG]; split <;> exact ⟨rfl, Nat.le_refl _⟩⟩, hFlow,
       hg1Sc, hg1Av0, hg1FrNe,
       fun h1' => (by simp [st1] : (st1.ctx.active[sc]'h1') = g.next).trans hg1Meta.symm,
       (by simp : _ = g.next).trans hg1Meta.symm,
       fun r r0 r1 r2 r4 => by
          simp only [State.readReg64_setPC, State.readReg64_setMem, State.readReg64_setPState,
           State.readReg64_writeReg64_ne, ne_eq, r0, r1, r2, r4, not_false_eq_true], ?_⟩
    simp only [State.setPC, State.setMem, State.setPState, State.writeReg64] at hwf1 ⊢
    have hFix : MallocngCoreFixedA γ tierCEnframeStoreAddrs st = MallocngCoreFixedA γ tierCEnframeStoreAddrs st1 := rfl
    change _ ⊢ MallocngCoreStInflightA inflight γ tierCEnframeStoreAddrs brkStart s.brk liveCost peakCost st1 ∗ F
    (conv => rhs; rw [coreSt_eq_parts hwf1, ← hCtxAbs, ← hBmAbs2, ← hPn1, ← hMp1, ← hFix]; dsimp only; rw [hFgG, hFgNx]; simp only [GroupDesc.metaBytes_pointsTo, hgNxM, hFr0, sepConj_assoc]); exact Entails.refl _
  · obtain ⟨_, hBmFoc3, hBmAbs3⟩ := hCaseNe hPN
    have hPvNeG : g.prev ≠ g.metaPtr := fun hE => hgPvNe (mem_groups_eq_of_metaPtr hwf.groups_nodup.1 ‹gPrev ∈ st.groups› hg (hgPvM.trans hE))
    have hPvNeM : (gPrev.metaPtr == g.metaPtr) = false := beq_false_of_ne (hgPvM ▸ hPvNeG)
    have hNxNePv' : (gNext.metaPtr == g.prev) = false := beq_false_of_ne (by rw [hgNxM]; exact Ne.symm hPN)
    have hEqPv : (gPrev.metaPtr == g.prev) = true := by simp [hgPvM]
    have hPvNeNx' : (gPrev.metaPtr == g.next) = false := beq_false_of_ne (by rw [hgPvM]; exact hPN)
    have hFgNx : fG gNext = { gNext with prev := g.prev } := by
      dsimp only [fG]; simp only [hNxNeM, Bool.false_eq_true, ↓reduceIte, hEqNx, hNxNePv']
    have hFgPv : fG gPrev = { gPrev with next := g.next } := by
      dsimp only [fG]; simp only [hPvNeM, Bool.false_eq_true, ↓reduceIte, hPvNeNx', hEqPv]
    dsimp only [fG] at hFgNx hFgPv
    rw [coreSt_eq_parts hwf, hCtxFoc, hHead1, hBmFoc3, GroupDesc.metaBytes_pointsTo, GroupDesc.metaBytes_pointsTo, GroupDesc.metaBytes_pointsTo, hgNxM, hgPvM, hFr0]; simp only [sepConj_assoc]
    wp_steps 6
    wp_str64_perm mm1 hmm1
    wp_step
    wp_str64_perm mm2 hmm2
    wp_steps 4
    wp_str64_perm mm3 hmm3
    wp_steps 3
    wp_stp64_perm mm4 hmm4
    wp_steps
    refine SepWP.done (by simp) hrun
      ⟨st1, fG gNext, hg1Mem, rfl, rfl,
       hmm4.trans (hmm3.trans (hmm2.trans hmm1)), rfl,
       ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl,
       ⟨rfl, rfl, hEff1, hCnt1, rfl, hDyn1, by simp [st1],
        fun k hk hk1 _ => List.getElem_set_ne (by omega : sc ≠ k) hk1,
        groupsGrpMono_map fG fun u _ => by dsimp only [fG]; split <;> exact ⟨rfl, Nat.le_refl _⟩⟩, hFlow,
       hg1Sc, hg1Av0, hg1FrNe,
       fun h1' => (by simp [st1] : (st1.ctx.active[sc]'h1') = g.next).trans hg1Meta.symm,
       (by simp : _ = g.next).trans hg1Meta.symm,
       fun r r0 r1 r2 r4 => by
          simp only [State.readReg64_setPC, State.readReg64_setMem, State.readReg64_setPState,
           State.readReg64_writeReg64_ne, ne_eq, r0, r1, r2, r4, not_false_eq_true], ?_⟩
    simp only [State.setPC, State.setMem, State.setPState, State.writeReg64] at hwf1 ⊢
    have hFix : MallocngCoreFixedA γ tierCEnframeStoreAddrs st = MallocngCoreFixedA γ tierCEnframeStoreAddrs st1 := rfl
    change _ ⊢ MallocngCoreStInflightA inflight γ tierCEnframeStoreAddrs brkStart s.brk liveCost peakCost st1 ∗ F
    (conv => rhs; rw [coreSt_eq_parts hwf1, ← hCtxAbs, ← hBmAbs3, ← hPn1, ← hMp1, ← hFix]; dsimp only; rw [hFgG, hFgNx, hFgPv]; simp only [GroupDesc.metaBytes_pointsTo, hgNxM, hgPvM, hFr0, sepConj_assoc]); exact Entails.refl _

end CaseStudies.AlloyRlp.Proofs
