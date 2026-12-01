/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorMallocLargeSeq

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

set_option maxHeartbeats 2000000
set_option Elab.async false

def tierCAllocatorAfterSeq (st : MallocngSt) : MallocngSt :=
  if st.ctx.seq = 0xff#8 then
    { st with ctx := { st.ctx with unmapSeq := List.replicate 32 0#8, seq := 1#8 } }
  else
    { st with ctx := { st.ctx with seq := st.ctx.seq + 1#8 } }

theorem tierCAllocatorAfterSeq_wf {inflight : Nat} {base brkStart brk : BitVec 64}
    {liveCost peakCost : Nat} {st : MallocngSt}
    (h : MallocngWFInflight inflight base brkStart brk liveCost peakCost st) :
    MallocngWFInflight inflight base brkStart brk liveCost peakCost (tierCAllocatorAfterSeq st) := by
  unfold tierCAllocatorAfterSeq
  split
  · refine
      { base_wf := h.base_wf
        brk_bounds := h.brk_bounds
        ctx_lens := ⟨h.ctx_lens.1, h.ctx_lens.2.1, by simp, h.ctx_lens.2.2.2.1, h.ctx_lens.2.2.2.2⟩
        initDone_wf := h.initDone_wf
        initZero_wf := fun h0 => ?_
        bounces_wf := h.bounces_wf
        usage_wf := h.usage_wf
        brk_mode_wf := h.brk_mode_wf
        metaAreas_wf := h.metaAreas_wf
        guard_avail_wf := h.guard_avail_wf
        inflight_wf := h.inflight_wf
        free_bump_metas_wf := h.free_bump_metas_wf
        groups_nodup := h.groups_nodup
        groups_wf := h.groups_wf
        regions_disjoint := h.regions_disjoint
        active_wf := h.active_wf
        liveMap_wf := h.liveMap_wf
        live_le_peak := h.live_le_peak
        effCost_le_live := h.effCost_le_live
        meta_pages_bound := h.meta_pages_bound
        empty_groups_bound := h.empty_groups_bound
        masterDom_wf := h.masterDom_wf }
    obtain ⟨hzCtx, hzRest⟩ := h.initZero_wf h0
    rw [hzCtx]
    exact ⟨rfl, hzRest⟩
  · refine
      { base_wf := h.base_wf
        brk_bounds := h.brk_bounds
        ctx_lens := h.ctx_lens
        initDone_wf := h.initDone_wf
        initZero_wf := fun h0 => ?_
        bounces_wf := h.bounces_wf
        usage_wf := h.usage_wf
        brk_mode_wf := h.brk_mode_wf
        metaAreas_wf := h.metaAreas_wf
        guard_avail_wf := h.guard_avail_wf
        inflight_wf := h.inflight_wf
        free_bump_metas_wf := h.free_bump_metas_wf
        groups_nodup := h.groups_nodup
        groups_wf := h.groups_wf
        regions_disjoint := h.regions_disjoint
        active_wf := h.active_wf
        liveMap_wf := h.liveMap_wf
        live_le_peak := h.live_le_peak
        effCost_le_live := h.effCost_le_live
        meta_pages_bound := h.meta_pages_bound
        empty_groups_bound := h.empty_groups_bound
        masterDom_wf := h.masterDom_wf }
    obtain ⟨hzCtx, hzRest⟩ := h.initZero_wf h0
    rw [hzCtx]
    exact ⟨rfl, hzRest⟩

/-- Only the sequence bookkeeping changes; the exact current roots and all
count/byte ownership predicates remain identical. -/
theorem tierCAllocatorAfterSeq_count {b : MallocngBudget}
    {ivs : List (BitVec 64 × Nat)} {st : MallocngSt}
    (hi : MallocngCountIvsWF b ivs st) :
    MallocngCountIvsWF b ivs (tierCAllocatorAfterSeq st) := by
  unfold tierCAllocatorAfterSeq
  split <;> exact hi

/-- Frame the complete concrete heap through the real sequence update. The
full successor core is reconstructed using its actual WF and unchanged owned
bytes/ghosts, including the wraparound reset branch. -/
theorem tierCAllocatorVm_malloc_large_seq_core [RlpTierCHeapPlaced]
    (s0 : State) (inflight : Nat) (γ : GhostName) (brkStart : BitVec 64)
    (b : MallocngBudget) (st : MallocngSt) (mb : BitVec 64) (req : Nat)
    (hw : MallocngWFInflight inflight (nestedMpl.base 20) brkStart s0.brk b.liveCost b.peakCost st)
    (hmb : mb ≠ BitVec.allOnes 64)
    (hpc : s0.pc = tierCLargeSeqPl27.base + 512#64) (hrun : s0.status = .Running)
    (hx0 : s0.readReg64 .x0 = mb) (hx20 : s0.readReg64 .x20 = BitVec.ofNat 64 req) :
    let A := mallocngAddrsOfPlacement
      (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
    SepWP (tierCLargeSeqPC27.rebase tierCLargeSeqPl27.base (fun _ => none))
      (tierCLargeSeqPl27.base + 576#64) s0
      (MallocngCoreStInflightA inflight γ A brkStart s0.brk b.liveCost b.peakCost st ∗
        ((nestedMpl.ρ "__libc" + 3#64) ↦₈ 0#8))
      (fun sf Q => sf.sp = s0.sp ∧ sf.brk = s0.brk ∧ sf.mem.perm = s0.mem.perm ∧
        sf.physMemAvail = s0.physMemAvail ∧ MallocngProcPreserved s0 sf ∧
        MallocImplUntouchedCS s0 sf ∧ sf.readReg64 .x19 = mb ∧
        sf.readReg64 .x20 = BitVec.ofNat 64 req ∧
        sf.readReg64 .x24 = pageOf (nestedMpl.ρ "__malloc_lock") ∧
        sf.readReg64 .x25 = pageOf (nestedMpl.ρ "__malloc_context") ∧
        (Q ⊢ MallocngCoreStInflightA inflight γ A brkStart sf.brk b.liveCost b.peakCost
          (tierCAllocatorAfterSeq st) ∗ ((nestedMpl.ρ "__libc" + 3#64) ↦₈ 0#8))) := by
  dsimp only
  let A := mallocngAddrsOfPlacement
    (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
  let rest : SepProp := MallocngLiveAuth γ st.liveMap ∗
    (A.lock ↦₃₂ 0#32) ∗ (A.replaced ↦₃₂ 0#32) ∗ (A.aaReplaced ↦₃₂ 0#32) ∗
    ((A.libc + 8#64) ↦₆₄ st.auxvPtr) ∗ MallocngAuxvState γ st.auxvPtr st.auxvSnap ∗
    ByteMap st.masterDom (OwnedRwByte st) st.byteVal ∗
    ProtNoneByteMap st.masterDom (OwnedProtNoneByte st) st.byteVal ∗
    MappedSet st.masterDom (OwnedMappedByte st)
  have hwA : MallocngWFInflight inflight A.base brkStart s0.brk b.liveCost b.peakCost st := hw
  have hs : MallocngCoreStInflightA inflight γ A brkStart s0.brk b.liveCost b.peakCost st =
      (nestedMpl.ρ "__malloc_context" ↦ₛ st.ctx.toBytes) ∗ rest := by
    simp only [MallocngCoreStInflightA, pure_sepConj_of_true hwA]
    dsimp only [rest]
    simp only [A, tierCAllocator_addrs, heapMallocngAddrs, mallocngAddrsOfPlacement]
    ac_rfl
  rw [hs]
  have hcall := tierCAllocatorVm_malloc_large_seq (s0 := s0) (F := rest) (oom := fun _ => ⌜False⌝)
    hw.ctx_lens.1 hw.ctx_lens.2.1 hw.ctx_lens.2.2.1 hw.ctx_lens.2.2.2.1
    (by simp only [hw.ctx_lens.2.2.2.2.1, List.length_replicate]) hmb hpc hrun rfl (by exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)
    (by exact ⟨rfl, rfl, rfl, rfl⟩) hx0 hx20
  refine SepWP.weaken_pre (by sep_entail) (SepWP.mono hcall ?_ (by wp_close_oom_default))
  intro sf Q hpcf hrunf ⟨⟨hspf, hbrkf, hperm, hphys, hproc, hcs, h19, h20, h24, h25⟩, he⟩
  refine ⟨hspf, hbrkf, hperm, hphys, hproc, hcs, h19, h20, h24, h25, ?_⟩
  have hwf := tierCAllocatorAfterSeq_wf hwA
  rw [hbrkf]
  apply Entails.trans he
  have hs' : MallocngCoreStInflightA inflight γ A brkStart s0.brk b.liveCost b.peakCost
      (tierCAllocatorAfterSeq st) =
      (nestedMpl.ρ "__malloc_context" ↦ₛ (tierCAllocatorAfterSeq st).ctx.toBytes) ∗ rest := by
    simp only [MallocngCoreStInflightA, pure_sepConj_of_true hwf]
    dsimp only [rest, tierCAllocatorAfterSeq]
    simp only [A, tierCAllocator_addrs, heapMallocngAddrs, mallocngAddrsOfPlacement]
    split <;> ac_rfl
  rw [hs']
  unfold tierCAllocatorAfterSeq
  split <;> sep_entail

end CaseStudies.AlloyRlp.Proofs
