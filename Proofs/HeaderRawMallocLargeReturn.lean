module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawMallocLargeJoinFields

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
set_option Elab.async false

theorem raw_malloc_core_remember_wf (inflight : Nat) (γ : GhostName)
    (A : VerifiedLibraries.Mallocng.MallocngAddrs) (brkStart brk : BitVec 64)
    (liveCost peakCost : Nat) (st : MallocngSt) (F : SepProp) :
    (MallocngCoreStInflightA inflight γ A brkStart brk liveCost peakCost st ∗ F) ⊢
    ⌜MallocngWFInflight inflight A.base brkStart brk liveCost peakCost st⌝ ∗
      (MallocngCoreStInflightA inflight γ A brkStart brk liveCost peakCost st ∗ F) := by
  unfold MallocngCoreStInflightA
  simp only [sepConj_assoc]
  exact Entails.pure_left fun h => Entails.pure_right h (Entails.pure_right h (Entails.refl _))

/-- Full actual large malloc, from original prologue to RET, with a live
user block, exact updated count/budget/core, all704 stack bytes, and actual
mapping/physical accounting. The accepted-brk mapping token stays owned.
The size guard is an internal malloc case split, not a decoder premise. -/
theorem raw_malloc_large_return [RlpRawPlaced] (s0 : State) (st : MallocngSt)
    (bud : MallocngBudget) (γ : GhostName) (tp req : BitVec 64)
    (hCount : MallocngCountIvsWF bud (dynamicRootRegions st) st)
    (hlarge : 131051 < req.toNat) (hmax : req.toNat ≤ MallocngMaxAllocSize)
    (hx0 : s0.readReg64 .x0 = req)
    (hpc : s0.pc = rawPl27.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (htp : s0.tpidrEl0 = tp)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl s0.mem) :
    SepWP (rawPC27.rebase rawPl27.base (fun _ => none)) (s0.readReg64 .lr) s0
      (MallocngCoreStInflightA 0 γ (rawAllocatorAddrs rawMpl)
        s0.brkStart s0.brk bud.liveCost bud.peakCost st ∗
        MallocngRuntime (rawAllocatorAddrs rawMpl) tp ∗ stackFrame s0 704 ∗
        MallocngRoTablesA (rawAllocatorAddrs rawMpl))
      (sepPostState (fun sf => sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧
        MallocngProcPreserved s0 sf ∧ physPlusRw s0 ≤ physPlusRw sf ∧
        s0.physMemAvail ≤ sf.physMemAvail + pageAlignUp (req.toNat + 20) +
          4096 + allocMetaPlacedByteBound bud.peakCount ∧
        rwBytes sf.mem ≤ rwBytes s0.mem + pageAlignUp (req.toNat + 20) +
          4096 + allocMetaPlacedByteBound bud.peakCount ∧
        HeapRwUpgrade s0.mem sf.mem (dynamicRootRegions st) ∧
        MallocngMappedDelta 2 (pageAlignUp (req.toNat + 20) +
          allocMetaPlacedByteBound bud.peakCount) s0.mem sf.mem ∧
        alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl sf.mem)
        (fun sf => rawMallocSuccessPost γ tp s0.brkStart bud (dynamicRootRegions st)
          req.toNat s0 sf ∗ ∃∗ sc : State,
          if sf.brk = sc.brk then emp else memMapped sc.brk
            (if (updateSeqSt st).ctx.initDone = 0#32 then 8192 else 4096)))
      (fun sf => ⌜RawMallocLargeOom s0 sf req bud.peakCount⌝) := by
  have hcnt : totalLiveCount st ≤ bud.peakCount := by
    have := hCount.1
    have := hCount.2.1
    omega
  have hpre : (MallocngCoreStInflightA 0 γ (rawAllocatorAddrs rawMpl)
      s0.brkStart s0.brk bud.liveCost bud.peakCost st ∗
      MallocngRuntime (rawAllocatorAddrs rawMpl) tp ∗ stackFrame s0 704 ∗
      MallocngRoTablesA (rawAllocatorAddrs rawMpl)) =
    ((MallocngCoreStInflightA 0 γ (rawAllocatorAddrs rawMpl)
      s0.brkStart s0.brk bud.liveCost bud.peakCost st ∗
      MallocngRuntime (rawAllocatorAddrs rawMpl) tp ∗ stackFrame s0 704) ∗
      MallocngRoTablesA (rawAllocatorAddrs rawMpl)) := by ac_rfl
  rw [hpre]
  refine heapVecU8_seq_frame
    (raw_malloc_large_to_unlocked s0 st bud.liveCost bud.peakCost bud.peakCount γ tp req
      hcnt hlarge hmax hx0 hpc hrun hsp htp hcl)
    (F := MallocngRoTablesA (rawAllocatorAddrs rawMpl)) ?_
  intro sq Q hpcq hrunq ⟨hpq, hQ⟩
  rcases hpq with ⟨hspq, hfpq, h20q, h21q, h23q, hcsq, hprocq, hpotq, hclq⟩
  apply SepWP.weaken_pre (sepConj_mono_left hQ)
  unfold rawMallocLargeGroupStorage
  simp only [sepExists_sepConj_left, sepConj_assoc]
  apply SepWP.exists_elim; intro sm
  apply SepWP.exists_elim; intro sc
  apply SepWP.exists_elim; intro sa
  apply SepWP.exists_elim; intro st'
  apply SepWP.exists_elim; intro m
  apply SepWP.exists_elim; intro mb
  apply SepWP.pure_elim; intro hh
  apply SepWP.weaken_pre (raw_malloc_core_remember_wf _ _ _ _ _ _ _ _ _)
  apply SepWP.pure_elim; intro hwf
  obtain ⟨hnores, hcnt', hmeta, hgrp, hno, hdelta, hzero⟩ :=
    raw_malloc_large_join_fields hCount hh hlarge hmax
  obtain ⟨_, _, _, _, hmod, _, hlenhi, _, _, _, hfit, hmapbound, _⟩ :=
    large_mmap_len_bounds (peakCount := bud.peakCount) hlarge hmax
  let len := pageAlignUp (req.toNat + 20)
  let st2 := mkLargeGroupSt st' m mb len
  let g := mkLargeGroup m mb len
  have hcount2 : MallocngWFInflight 1 (rawAllocatorAddrs rawMpl).base
      s0.brkStart sq.brk bud.liveCost bud.peakCost st2 := hwf
  have hj := raw_malloc_join_suffix (γ := γ) (framePtr := s0.sp - 80#64) (phys := sq.physMemAvail)
    (s0 := s0) (s := sq) (g := g) (st0 := st) (st1 := st2)
    (oom := fun sf => ⌜RawMallocLargeOom s0 sf req bud.peakCount⌝)
    hclq hCount hcnt' hmeta hgrp hno hcount2 hnores
    (by simp [st2, g, mkLargeGroupSt]) (by simp [g, mkLargeGroup])
    (by simp [g, mkLargeGroup]) hmax (hfit m mb)
    (fun ⟨_, hlt⟩ => by simp only [g, mkLargeGroup] at hlt; omega)
    (fun h => by change 63 = 24 at h; omega)
    (fun h => by change 63 = 24 at h; omega)
    (fun _ => hmapbound) (fun _ => by dsimp only [g, mkLargeGroup]; omega)
    hzero htp rfl hdelta hpcq hrunq hspq
    (by simpa only [State.spAligned, beq_iff_eq] using hsp)
    hprocq ⟨hcsq, hfpq, rfl⟩ hh.groupCounter
    (by simpa using h20q) (by simpa using h21q) hh.groupMeta (by simpa using h23q)
  have hjLoaded := SepWP.mono_frozen
    (post' := fun sf Q => alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl sf.mem ∧
      (Q ⊢ rawMallocSuccessPost γ tp s0.brkStart bud (dynamicRootRegions st) req.toNat s0 sf) ∧
      sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧ sf.physMemAvail = sq.physMemAvail ∧
      sf.brk = sq.brk ∧ sf.mem.perm = sq.mem.perm ∧ MallocngProcPreserved s0 sf)
    (Φ := alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl)
    (fun _ _ h hf => h.of_keepsFrozen hf) hclq hj
    (fun sf Q _ _ hclF hp => ⟨hclF, hp⟩)
  let F := if sq.brk = sc.brk then emp else memMapped sc.brk
    (if (updateSeqSt st).ctx.initDone = 0#32 then 8192 else 4096)
  refine SepWP.weaken_pre ?_ (heapVecU8_seq_frame hjLoaded (F := F) ?_)
  · have hScratch : stackFrameAt (s0.sp - 80#64) 624 = memRegion (s0.sp - 704#64) 624 := by
      rw [stackFrameAt_eq_memRegion _ _ (by decide)]
      congr 1
      bv_arith
    have hSaved : MallocImplSavedRegs s0 (s0.sp - 80#64) =
        rawMallocSavedRegs (s0.sp - 80#64) s0 ∗ memRegion (s0.sp - 8#64) 8 := by
      unfold MallocImplSavedRegs rawMallocSavedRegs
      rw [memRegion_eight]
      have he : s0.sp - 80#64 + 72#64 = s0.sp - 8#64 := by bv_arith
      rw [he]
      ac_rfl
    rw [hScratch, hSaved]
    dsimp only [F, st2, len]
    sep_entail
  intro sf Qf hpcf hrunf ⟨hclF, hpost, hspF, hcsF, hphysF, hbrkF, hpermF, hprocF⟩
  apply SepWP.weaken_pre (sepConj_mono_left hpost)
  apply SepWP.done hpcf hrunf
  have hrw := rwBytes_congr (fun a => congrFun hpermF a)
  have hpotF : physPlusRw sf = physPlusRw sq := by simp only [physPlusRw, hphysF, hrw]
  refine ⟨⟨hspF, hcsF, ?_, by rwa [hpotF], by simpa only [hphysF] using hh.physical,
    by simpa only [hrw] using (raw_malloc_large_history_growth hh).1,
    by simpa only [HeapRwUpgrade, hpermF] using raw_malloc_large_history_upgrade hh,
    mappedDelta_congr_perm_right (raw_malloc_large_history_delta hh) hpermF, hclF⟩, ?_⟩
  · exact hprocF
  · apply sepConj_mono_right
    apply Entails.sepExists_right sc
    dsimp only [F]
    rw [hbrkF]
    exact Entails.refl _

end CaseStudies.AlloyRlp.Proofs.Raw
