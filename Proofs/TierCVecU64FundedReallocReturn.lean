module
public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorReallocFundedCall
public import CaseStudies.AlloyRlp.Proofs.TierCVecU64FundedReturn

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs
arm64_proof_prelude
set_option maxHeartbeats 2000000
set_option Elab.async false

/-- Complete funded stock realloc and the actual word-vector finish_grow
stores/frame return, preserving exact initialized bytes and tight16 ownership
with the same successor roots indexing all current resource invariants. -/
theorem tierCVecU64_funded_realloc_finish_return [RlpTierCHeapPlaced]
    (h : HeapContext) (n : Nat) (sInit : State) (γ : GhostName)
    (entry s0 : State) (out oldData req tp brkStart : BitVec 64)
    (oldSz : Nat) (oldBs : List (BitVec 8))
    (hWf : (MallocngTightInitBlock γ 16).pureWf oldData (oldSz, oldBs))
    (b : MallocngBudget) (ivs : List (BitVec 64 × Nat))
    (hreq : req.toNat ≤ tierCFundingMaxRequest (tierCU64DecodeFundingProfile n))
    (hpc : s0.pc = nestedMpl.base 30) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx0 : s0.readReg64 .x0 = oldData)
    (hx1 : s0.readReg64 .x1 = req)
    (hx19 : s0.readReg64 .x19 = out) (hx20 : s0.readReg64 .x20 = req)
    (hlr : s0.readReg64 .lr = nestedPl8.base + 176#64)
    (hstable : heapU64FinishStable entry s0)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem)
    (hf : TierCFundingResourcesFit h (tierCU64DecodeFundingProfile n) sInit)
    (hcost : b.peakCost ≤ tierCFundingPeakCost h (tierCU64DecodeFundingProfile n)) (hcount : b.peakCount ≤ tierCFundingPeakCount h (tierCU64DecodeFundingProfile n))
    (hconserve : physPlusRw s0 = physPlusRw sInit)
    (hcover : HeapRwCover sInit.mem s0.mem ivs)
    (hmapped : ∀ a, (s0.mem.perm a).mapped = true → MallocngInIntervals (h.staticIvs ++ ivs) a) :
    SepWP (nestedPC8.rebase nestedPl8.base (fun _ => none)) (entry.readReg64 .lr) s0
      ((MallocngEnv mallocngIface γ tierCEnframeStoreAddrs tp brkStart b ivs s0 ∗
        (MallocngTightInitBlock γ 16).interp oldData (oldSz, oldBs) ∗
        stackFrameAt s0.sp mallocngStackBytes) ∗ memRegion out 24 ∗ heapU64FinishSaved s0.sp entry)
      (fun sf Q => sf.sp = s0.sp + 48#64 ∧ CalleeSavedPreserved entry sf ∧
        sf.readReg64 .lr = entry.readReg64 .lr ∧ MallocngProcPreserved entry sf ∧
        physPlusRw sf = physPlusRw sInit ∧ tierCFundingStepReserve h (tierCU64DecodeFundingProfile n) ≤ sf.physMemAvail ∧
        ∃ roots : List (BitVec 64 × Nat), HeapRwCover sInit.mem sf.mem roots ∧
          (∀ a, (sf.mem.perm a).mapped = true → MallocngInIntervals (h.staticIvs ++ roots) a) ∧
          MallocngNoOrphanMappings ivs roots s0.mem sf.mem ∧
        ∃ data : BitVec 64, (MallocngTightInitBlock γ 16).pureWf data (req.toNat, oldBs.take req.toNat) ∧
          (Q ⊢ ((out ↦₆₄ 0#64) ∗ ((out + 8#64) ↦₆₄ data) ∗
              ((out + 16#64) ↦₆₄ req) ∗ memRegion s0.sp 48) ∗
            (MallocngTightInitBlock γ 16).interp data (req.toNat, oldBs.take req.toNat) ∗
            MallocngEnv mallocngIface γ tierCEnframeStoreAddrs tp brkStart
              (mallocngReallocBudget true (some (oldSz, oldBs)) req.toNat b) roots sf ∗
            stackFrameAt s0.sp mallocngStackBytes)) := by
  have hcall := tierCAllocator_realloc_funded_call
    (nestedPC8.rebase nestedPl8.base (fun _ => none))
    (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _) rfl
    h (tierCU64DecodeFundingProfile n) sInit s0 γ tp brkStart oldData oldSz oldBs hWf b ivs req.toNat hreq hpc hrun hsp hx0
    (by rw [hx1]; bv_omega) hcl hf hcost hcount hconserve hcover hmapped
  rw [hlr] at hcall
  apply MultiPlacedLib.seq_codeLoaded (mid := nestedPl8.base + 176#64) hcl
  refine heapVecU8_seq_frame hcall ?_
  rintro sm Q hpcm hrunm ⟨hspm, hcsm, hprocm, hconm, hresm, roots, hcovm, hmapm, data, hw, h0m, hQ⟩
  apply SepWP.weaken_pre (sepConj_mono_left hQ)
  wp_focus_pure; intro hno
  wp_focus_pure; intro hpure
  apply SepWP.done hpcm hrunm
  intro hclm
  have hstablem := heapU64FinishStable_trans hstable
    (heapU64FinishStable_of_calleeSaved hcsm hprocm)
  have hepi := tierCVecU64_finish_ok_preserved entry sm out data req false hpure.1
    hpcm hrunm (by simpa only [State.spAligned, hspm] using hsp)
    h0m (hcsm.1.trans hx19) (hcsm.2.1.trans hx20) hstablem
  have hepi' : SepWP _ _ _ _
      (sepPost (fun sf => ProofLib.NonSyscallPreserved sm sf ∧
        sf.sp = sm.sp + 48#64 ∧ CalleeSavedPreserved entry sf ∧
        sf.readReg64 .lr = entry.readReg64 .lr ∧ MallocngProcPreserved entry sf)
        ((out ↦₆₄ 0#64) ∗ ((out + 8#64) ↦₆₄ data) ∗
          ((out + 16#64) ↦₆₄ req) ∗ memRegion sm.sp 48)) :=
    SepWP.mono hepi (fun _ _ _ _ hp => ⟨⟨hp.1, hp.2.1⟩, hp.2.2⟩)
  refine SepWP.mono (SepWP.weaken_pre (by rw [hspm]; sep_entail) (SepWP.frame_sepPost hepi'
    (F := (MallocngTightInitBlock γ 16).interp data (req.toNat, oldBs.take req.toNat) ∗
      MallocngEnv mallocngIface γ tierCEnframeStoreAddrs tp brkStart
        (mallocngReallocBudget true (some (oldSz, oldBs)) req.toNat b) roots sm ∗
      stackFrameAt s0.sp mallocngStackBytes))) ?_ (by wp_close_oom_default)
  rintro sf Pf hpcf hrunf ⟨⟨hvm, hspf, hcsf, hlrf, hprocf⟩, hQf⟩
  have htail : MallocngProcPreserved sm sf := by
    have hprocm' := hstablem.2.2.2.2.2.2.2.2
    unfold MallocngProcPreserved at *
    simp_all
  refine ⟨by simpa only [hspm] using hspf, hcsf, hlrf, hprocf,
    (by unfold physPlusRw; rw [hvm.2.2.2.2.1, rwBytes_congr (congrFun hvm.2.1)]; exact hconm),
    (by simpa only [hvm.2.2.2.2.1] using hresm), roots,
    heapRwCover_of_perm _ _ _ roots hcovm (congrFun hvm.2.1),
    (by simpa only [hvm.2.1] using hmapm),
    (by simpa only [MallocngNoOrphanMappings, hvm.2.1] using hno), data, hpure, Entails.trans hQf ?_⟩
  rw [← heapVecU8_env_prefix mallocngIface γ tierCEnframeStoreAddrs tp brkStart
    (mallocngReallocBudget true (some (oldSz, oldBs)) req.toNat b) roots sm sf htail hvm.2.2.1, hspm]
  sep_entail

end CaseStudies.AlloyRlp.Proofs
