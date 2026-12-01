module
public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorReallocFundedCall
public import CaseStudies.AlloyRlp.Proofs.NestedByteFundedReturn

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs
arm64_proof_prelude
set_option maxHeartbeats 2000000
set_option Elab.async false

/-- Complete funded stock realloc and the actual byte-vector finish_grow
stores/frame return, preserving exact initialized bytes and tight16 ownership
with the same successor roots indexing all current resource invariants. -/
theorem nestedByte_funded_realloc_finish_return [RlpTierCHeapPlaced]
    (h : HeapContext) (n : Nat) (sInit : State) (γ : GhostName)
    (entry s0 : State) (out oldData req tp brkStart : BitVec 64)
    (oldSz : Nat) (oldBs : List (BitVec 8))
    (hWf : (MallocngTightInitBlock γ 16).pureWf oldData (oldSz, oldBs))
    (b : MallocngBudget) (ivs : List (BitVec 64 × Nat))
    (hreq : req.toNat ≤ tierCMaxRequest n)
    (hpc : s0.pc = nestedMpl.base 30) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx0 : s0.readReg64 .x0 = oldData)
    (hx1 : s0.readReg64 .x1 = req)
    (hx19 : s0.readReg64 .x19 = req) (hx20 : s0.readReg64 .x20 = out)
    (hlr : s0.readReg64 .lr = nestedBytePl42.base + 44#64)
    (hstable : nestedByteGrowStable entry s0)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem)
    (hf : TierCNestedDecodeResourcesFit h n sInit)
    (hcost : b.peakCost ≤ tierCPeakCost h n) (hcount : b.peakCount ≤ tierCPeakCount h n)
    (hconserve : physPlusRw s0 = physPlusRw sInit)
    (hcover : HeapRwCover sInit.mem s0.mem ivs)
    (hmapped : ∀ a, (s0.mem.perm a).mapped = true → MallocngInIntervals (h.staticIvs ++ ivs) a) :
    SepWP (nestedBytePC42.rebase nestedBytePl42.base (fun _ => none)) (entry.readReg64 .lr) s0
      ((MallocngEnv mallocngIface γ tierCEnframeStoreAddrs tp brkStart b ivs s0 ∗
        (MallocngTightInitBlock γ 16).interp oldData (oldSz, oldBs) ∗
        stackFrameAt s0.sp mallocngStackBytes) ∗ memRegion out 24 ∗ nestedByteFinishSaved s0.sp entry)
      (fun sf Q => sf.sp = s0.sp + 32#64 ∧ CalleeSavedPreserved entry sf ∧
        sf.readReg64 .lr = entry.readReg64 .lr ∧ MallocngProcPreserved entry sf ∧
        physPlusRw sf = physPlusRw sInit ∧ tierCStepReserve h n ≤ sf.physMemAvail ∧
        ∃ roots : List (BitVec 64 × Nat), HeapRwCover sInit.mem sf.mem roots ∧
          (∀ a, (sf.mem.perm a).mapped = true → MallocngInIntervals (h.staticIvs ++ roots) a) ∧
          MallocngNoOrphanMappings ivs roots s0.mem sf.mem ∧
        ∃ data : BitVec 64, (MallocngTightInitBlock γ 16).pureWf data (req.toNat, oldBs.take req.toNat) ∧
          (Q ⊢ ((out ↦₆₄ 0#64) ∗ ((out + 8#64) ↦₆₄ data) ∗
              ((out + 16#64) ↦₆₄ req) ∗ memRegion s0.sp 32) ∗
            (MallocngTightInitBlock γ 16).interp data (req.toNat, oldBs.take req.toNat) ∗
            MallocngEnv mallocngIface γ tierCEnframeStoreAddrs tp brkStart
              (mallocngReallocBudget true (some (oldSz, oldBs)) req.toNat b) roots sf ∗
            stackFrameAt s0.sp mallocngStackBytes)) := by
  have hcall := tierCAllocator_realloc_funded_call
    (nestedBytePC42.rebase nestedBytePl42.base (fun _ => none))
    (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _) rfl
    h (tierCNestedDecodeFundingProfile n) sInit s0 γ tp brkStart oldData oldSz oldBs hWf b ivs req.toNat hreq hpc hrun hsp hx0
    (by rw [hx1]; bv_omega) hcl hf hcost hcount hconserve hcover hmapped
  rw [hlr] at hcall
  apply MultiPlacedLib.seq_codeLoaded (mid := nestedBytePl42.base + 44#64) hcl
  refine heapVecU8_seq_frame hcall ?_
  rintro sm Q hpcm hrunm ⟨hspm, hcsm, hprocm, hconm, hresm, roots, hcovm, hmapm, data, hw, h0m, hQ⟩
  apply SepWP.weaken_pre (sepConj_mono_left hQ)
  wp_focus_pure; intro hno
  wp_focus_pure; intro hpure
  apply SepWP.done hpcm hrunm
  intro hclm
  have hstablem := nestedByteGrowStable_trans hstable
    (nestedByteGrowStable_of_calleeSaved hcsm hprocm)
  have hReq : BitVec.ofNat 64 req.toNat = req := by bv_omega
  have hepi := nestedByte_finish_realloc_ok_preserved entry sm out data req.toNat hpure.1
    hpcm hrunm (by simpa only [State.spAligned, hspm] using hsp)
    h0m (by rw [hReq]; exact hcsm.1.trans hx19) (hcsm.2.1.trans hx20) hstablem
  rw [hReq] at hepi
  have hepi' : SepWP _ _ _ _
      (sepPost (fun sf => ProofLib.NonSyscallPreserved sm sf ∧
        sf.sp = sm.sp + 32#64 ∧ CalleeSavedPreserved entry sf ∧
        sf.readReg64 .lr = entry.readReg64 .lr ∧ MallocngProcPreserved entry sf)
        ((out ↦₆₄ 0#64) ∗ ((out + 8#64) ↦₆₄ data) ∗
          ((out + 16#64) ↦₆₄ req) ∗ memRegion sm.sp 32)) :=
    SepWP.mono hepi (fun _ _ _ _ hp => ⟨⟨hp.1, hp.2.1⟩, hp.2.2⟩)
  refine SepWP.mono (SepWP.weaken_pre (by rw [hspm]; sep_entail) (SepWP.frame_sepPost hepi'
    (F := (MallocngTightInitBlock γ 16).interp data (req.toNat, oldBs.take req.toNat) ∗
      MallocngEnv mallocngIface γ tierCEnframeStoreAddrs tp brkStart
        (mallocngReallocBudget true (some (oldSz, oldBs)) req.toNat b) roots sm ∗
      stackFrameAt s0.sp mallocngStackBytes))) ?_ (by wp_close_oom_default)
  rintro sf Pf hpcf hrunf ⟨⟨hvm, hspf, hcsf, hlrf, hprocf⟩, hQf⟩
  have htail : MallocngProcPreserved sm sf := by
    have hprocm' := hstablem.2.2.2.2.2.2.2.2.2
    unfold MallocngProcPreserved at *
    simp_all
  refine ⟨by simpa only [hspm] using hspf, hcsf, hlrf, hprocf,
    (by unfold physPlusRw; rw [hvm.2.2.2.2.1, rwBytes_congr (congrFun hvm.2.1)]; exact hconm),
    (by change tierCStepReserve h n ≤ _ at hresm; simpa only [hvm.2.2.2.2.1] using hresm), roots,
    heapRwCover_of_perm _ _ _ roots hcovm (congrFun hvm.2.1),
    (by simpa only [hvm.2.1] using hmapm),
    (by simpa only [MallocngNoOrphanMappings, hvm.2.1] using hno), data, hpure, Entails.trans hQf ?_⟩
  rw [← heapVecU8_env_prefix mallocngIface γ tierCEnframeStoreAddrs tp brkStart
    (mallocngReallocBudget true (some (oldSz, oldBs)) req.toNat b) roots sm sf htail hvm.2.2.1, hspm]
  sep_entail

end CaseStudies.AlloyRlp.Proofs
