module
public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorReallocOopCopy
public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorFreeDispatch

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.TierCRealloc
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs
arm64_proof_prelude
set_option maxHeartbeats 2000000
set_option Elab.async false

/-- Actual out-of-place realloc request, complete funded stock malloc, full
memcpy and owned stock free through its original release stores/dispatch.
The new block, initialized prefix, exact current root/global resources and
all saved stack cells survive; no allocator or independent model premise.
The slow/fast return bodies remain separate composition obligations. -/
theorem realloc_oop_malloc_copy_release [RlpTierCHeapPlaced]
    (h : HeapContext) (n : TierCFundingProfile) (sInit s0 : State)
    (γ : GhostName) (tp brkStart oldData : BitVec 64) (oldBs : List (BitVec 8))
    (bgt : MallocngBudget) (ivs : List (BitVec 64 × Nat)) (request : Nat)
    (hold : oldBs.length < 2^64) (hreq : request ≤ tierCFundingMaxRequest n)
    (hpc : s0.pc = tierCReallocPl31.base + 608#64) (hrun : s0.status = .Running)
    (hAl : s0.spAligned = true)
    (h19 : s0.readReg64 .x19 = oldData)
    (h21 : s0.readReg64 .x21 = BitVec.ofNat 64 request)
    (h23 : s0.readReg64 .x23 = oldData + BitVec.ofNat 64 oldBs.length)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem)
    (hf : TierCFundingResourcesFit h n sInit)
    (hcost : bgt.peakCost ≤ tierCFundingPeakCost h n) (hcount : bgt.peakCount ≤ tierCFundingPeakCount h n)
    (hcon : physPlusRw s0 = physPlusRw sInit)
    (hcov : HeapRwCover sInit.mem s0.mem ivs)
    (hmap : ∀ a, (s0.mem.perm a).mapped = true → MallocngInIntervals (h.staticIvs ++ ivs) a) :
    SepWP (tierCReallocPC31.rebase tierCReallocPl31.base (fun _ => none)) (TierCFree.tierCFreePl24.base + 0x228#64) s0
      (MallocngEnv mallocngIface γ tierCEnframeStoreAddrs tp brkStart bgt ivs s0 ∗ stackFrame s0 704 ∗
        MallocngTightBlock γ oldData oldBs.length 16 ∗ (oldData ↦ₛ oldBs))
      (fun sf Q => sf.sp = s0.sp - 48#64 ∧ sf.spAligned = true ∧
        MallocngProcPreserved s0 sf ∧ physPlusRw sf = physPlusRw sInit ∧
        tierCFundingStepReserve h n ≤ sf.physMemAvail ∧
        ∃ roots : List (BitVec 64 × Nat), HeapRwCover sInit.mem sf.mem roots ∧
          (∀ a, (sf.mem.perm a).mapped = true → MallocngInIntervals (h.staticIvs ++ roots) a) ∧
        ∃ data : BitVec 64, MallocngBlockWf data request ∧
        ∃ freeEntry : State, freeEntry.sp = s0.sp ∧
          freeEntry.readReg64 .lr = tierCReallocPl31.base + 652#64 ∧
          CalleeSavedPreserved (s0.writeReg64 .x20 data) freeEntry ∧
          TierCFree.CalleeSaved22_28 freeEntry sf ∧
        ∃ st : MallocngSt, ∃ g : GroupDesc, ∃ idx : Nat, ∃ w5 : BitVec 64,
          g ∈ st.groups ∧ (∃ hIdx : idx < g.slots.length, g.slots[idx]'hIdx = .claimed) ∧
          idx ≤ 31 ∧ (g.sc < 48 ∨ g.sc = 63) ∧ (g.sc = 63 → g.lastIdx = 0) ∧
          MallocngCountIvsWF (mallocngFreeBudget false oldBs.length
            (mallocngAllocBudget true request bgt)) roots st ∧
          sf.readReg32 .x5 = 1#32 <<< idx ∧
          sf.readReg32 .x6 = (2#32 <<< g.lastIdx) - 1#32 ∧
          sf.readReg64 .x7 = tierCEnframeStoreAddrs.libc ∧ sf.readReg64 .x19 = g.metaPtr ∧
          sf.readReg64 .x20 = (BitVec.ofNat 32 idx).zeroExtend 64 ∧
          (Q ⊢ ⌜MallocngNoOrphanMappings ivs roots s0.mem sf.mem⌝ ∗
            MallocngBlockTokenK γ data request 0 ∗ (data ↦ₛ oldBs.take request) ∗
            memRegion (data + BitVec.ofNat 64 (oldBs.take request).length)
              (request - (oldBs.take request).length) ∗
            MallocngRoTablesA tierCEnframeStoreAddrs ∗
            MallocngCoreStInflightA 1 γ tierCEnframeStoreAddrs brkStart sf.brk
              (mallocngFreeBudget false oldBs.length (mallocngAllocBudget true request bgt)).liveCost
              (mallocngFreeBudget false oldBs.length (mallocngAllocBudget true request bgt)).peakCost st ∗
            MallocngRuntime tierCEnframeStoreAddrs tp ∗ stackFrameAt (s0.sp - 48#64) 224 ∗
            TierCFree.LibcFreeSpillSlots s0.sp freeEntry w5 ∗ memRegion (s0.sp - 704#64) 432)) := by
  apply MultiPlacedLib.seq_codeLoaded (mid := nestedMpl.base 24) hcl
  have hRun := realloc_oop_malloc_copy_funded h n sInit s0 γ tp brkStart oldData oldBs bgt ivs request
    hold hreq hpc hrun hAl h19 h21 h23 hcl hf hcost hcount hcon hcov hmap
  refine SepWP.seq hRun ?_
  rintro sm Qm hpcm hrunm ⟨hspm, hprocm, hconm, hresm, h0m, hlrm,
    roots, hcovm, hmapm, data, hw, hcsm, hQm⟩
  apply SepWP.done hpcm hrunm
  intro hclm
  apply SepWP.weaken_pre hQm
  apply SepWP.pure_elim; intro hNo
  have halm : sm.spAligned = true := by simpa only [State.spAligned, hspm] using hAl
  have hFree := TierCFree.free_owned_release γ tp brkStart (mallocngAllocBudget true request bgt)
    roots sm oldData oldBs hpcm hrunm halm h0m hclm
  have hCall := SepWP.of_sameHooks
    (P := tierCReallocPC31.rebase tierCReallocPl31.base (fun _ => none))
    (Q := TierCFree.tierCFreePC24.rebase TierCFree.tierCFreePl24.base (fun _ => none))
    (by intro pc; simp only [tierCReallocPC31, TierCFree.tierCFreePC24, PlacedLib.externAt?_program_rebase_none]) rfl
    ((hclm 24 (by decide)).of_base_code rfl rfl) hFree
  have hStack : stackFrame s0 704 = stackFrame sm 272 ∗ memRegion (s0.sp - 704#64) 432 := by
    unfold stackFrame
    rw [hspm, memRegion_split (s0.sp - 704#64) 432 272 (by decide)]
    rw [show s0.sp - 704#64 + 432#64 = s0.sp - 272#64 by bv_arith]
    exact sepConj_comm _ _
  refine SepWP.weaken_pre ?_ (SepWP.mono (heapVecU8_frame hCall
    (F := MallocngBlockTokenK γ data request 0 ∗ (data ↦ₛ oldBs.take request) ∗
      memRegion (data + BitVec.ofNat 64 (oldBs.take request).length)
        (request - (oldBs.take request).length) ∗ memRegion (s0.sp - 704#64) 432)) ?_)
  · apply Entails.trans (Q :=
      MallocngBlockToken γ oldData oldBs.length ∗ stackFrame s0 704 ∗ (oldData ↦ₛ oldBs) ∗
      MallocngBlockTokenK γ data request 0 ∗ (data ↦ₛ oldBs.take request) ∗
      memRegion (data + BitVec.ofNat 64 (oldBs.take request).length)
        (request - (oldBs.take request).length) ∗
      MallocngEnv mallocngIface γ tierCEnframeStoreAddrs tp brkStart
        (mallocngAllocBudget true request bgt) roots sm)
    · apply Entails.trans (by sep_entail)
        (sepConj_mono_left (mallocngTightBlock_to_token γ oldData oldBs.length 16))
    · rw [hStack]
      sep_entail
  · rintro sf Q _ _ ⟨Qr, hR, hQ⟩
    rcases hR with ⟨hphysf, hpermf, hbrkf, hprocf, hspf, half, hcsf, htp, hbrks,
      st, g, idx, w5, hg, hs, hi, hsc, hlast, hCnt, h5, h6, h7, h19, h20, hQr⟩
    refine ⟨(by simpa only [hspm] using hspf), half, MallocngProcPreserved.trans hprocm hprocf,
      (by unfold physPlusRw; rw [hphysf, rwBytes_congr (congrFun hpermf)]; exact hconm),
      (by simpa only [hphysf] using hresm), roots,
      heapRwCover_of_perm _ _ _ roots hcovm (congrFun hpermf),
      (by simpa only [hpermf] using hmapm), data, hw, sm, hspm, hlrm, hcsm, hcsf,
      st, g, idx, w5, hg, hs, hi, hsc, hlast, hCnt, h5, h6, h7, h19, h20,
      Entails.trans hQ ?_⟩
    apply Entails.trans (sepConj_mono_left hQr)
    apply Entails.pure_right (by simpa only [MallocngNoOrphanMappings, hpermf] using hNo)
    rw [hspm]
    sep_entail

end CaseStudies.AlloyRlp.Proofs.TierCRealloc
