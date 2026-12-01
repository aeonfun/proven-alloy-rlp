module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorFundedTightCall
public import CaseStudies.AlloyRlp.Proofs.TierCVecU64AllocatorResume

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 2000000
set_option Elab.async false

/-- Actual funded stock malloc followed by finish_grow's real stores and
48-byte frame restoration. The exact successor environment and global
resources are returned to the growing decoder, without an allocator premise. -/
theorem tierCVecU64_funded_malloc_finish_return [RlpTierCHeapPlaced]
    (h : HeapContext) (n : Nat) (sInit : State) (γ : GhostName)
    (entry s0 : State) (out req tp brkStart : BitVec 64) (b : MallocngBudget)
    (ivs : List (BitVec 64 × Nat))
    (hreq : req.toNat ≤ tierCFundingMaxRequest (tierCU64DecodeFundingProfile n))
    (hpc : s0.pc = nestedMpl.base 22) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx0 : s0.readReg64 .x0 = req)
    (hx19 : s0.readReg64 .x19 = out) (hx20 : s0.readReg64 .x20 = req)
    (hlr : s0.readReg64 .lr = nestedPl8.base + 200#64)
    (hstable : heapU64FinishStable entry s0)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem)
    (hf : TierCFundingResourcesFit h (tierCU64DecodeFundingProfile n) sInit)
    (hcost : b.peakCost ≤ tierCFundingPeakCost h (tierCU64DecodeFundingProfile n)) (hcount : b.peakCount ≤ tierCFundingPeakCount h (tierCU64DecodeFundingProfile n))
    (hconserve : physPlusRw s0 = physPlusRw sInit)
    (hcover : HeapRwCover sInit.mem s0.mem ivs)
    (hmapped : ∀ a, (s0.mem.perm a).mapped = true → MallocngInIntervals (h.staticIvs ++ ivs) a) :
    SepWP (nestedPC8.rebase nestedPl8.base (fun _ => none)) (entry.readReg64 .lr) s0
      ((MallocngEnv mallocngIface γ tierCEnframeStoreAddrs tp brkStart b ivs s0 ∗
        stackFrameAt s0.sp mallocngStackBytes) ∗ memRegion out 24 ∗ heapU64FinishSaved s0.sp entry)
      (fun sf Q => sf.sp = s0.sp + 48#64 ∧ CalleeSavedPreserved entry sf ∧
        sf.readReg64 .lr = entry.readReg64 .lr ∧ MallocngProcPreserved entry sf ∧
        physPlusRw sf = physPlusRw sInit ∧ tierCFundingStepReserve h (tierCU64DecodeFundingProfile n) ≤ sf.physMemAvail ∧
        ∃ roots : List (BitVec 64 × Nat), HeapRwCover sInit.mem sf.mem roots ∧
          (∀ a, (sf.mem.perm a).mapped = true → MallocngInIntervals (h.staticIvs ++ roots) a) ∧
          MallocngNoOrphanMappings ivs roots s0.mem sf.mem ∧
        ∃ data : BitVec 64, data ≠ 0#64 ∧ 16 ∣ data.toNat ∧ data.toNat + req.toNat < 2^64 ∧
          (Q ⊢ ((out ↦₆₄ 0#64) ∗ ((out + 8#64) ↦₆₄ data) ∗
              ((out + 16#64) ↦₆₄ req) ∗ memRegion s0.sp 48) ∗
            (MallocngBlockTokenK γ data req.toNat 0 ∗ memRegion data req.toNat) ∗
            MallocngEnv mallocngIface γ tierCEnframeStoreAddrs tp brkStart
              (mallocngAllocBudget true req.toNat b) roots sf ∗ stackFrameAt s0.sp mallocngStackBytes))
      (fun _ => ⌜False⌝) := by
  have hcall := tierCAllocator_malloc_funded_tight_call
    (nestedPC8.rebase nestedPl8.base (fun _ => none))
    (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _) rfl
    h (tierCU64DecodeFundingProfile n) sInit s0 γ tp brkStart b ivs req.toNat hreq (by rw [hx0])
    hpc hrun hsp hcl hf hcost hcount hconserve hcover hmapped
  rw [hlr] at hcall
  apply MultiPlacedLib.seq_codeLoaded (mid := nestedPl8.base + 200#64) hcl
  refine heapVecU8_seq_frame hcall ?_
  intro sm Q hpcm hrunm hm
  rcases hm with ⟨roots, hspm, hcsm, hprocm, hconm, hresm, hcovm, hmapm, hQ⟩
  apply SepWP.weaken_pre (sepConj_mono_left hQ)
  simp only [sepConj_assoc]
  apply SepWP.pure_elim
  rintro ⟨⟨hne, halign, hwrap48, _⟩, hno⟩
  have hwrap : (sm.readReg64 .x0).toNat + req.toNat < 2^64 := by omega
  apply SepWP.done hpcm hrunm
  intro hclm
  have hstablem := heapU64FinishStable_trans hstable
    (heapU64FinishStable_of_calleeSaved hcsm hprocm)
  have hepi := tierCVecU64_finish_ok_preserved entry sm out (sm.readReg64 .x0) req true hne
    (by simpa using hpcm) hrunm (by simpa only [State.spAligned, hspm] using hsp)
    rfl (hcsm.1.trans hx19) (hcsm.2.1.trans hx20) hstablem
  have hepi' : SepWP _ _ _ _
      (sepPost (fun sf => ProofLib.NonSyscallPreserved sm sf ∧
        sf.sp = sm.sp + 48#64 ∧ CalleeSavedPreserved entry sf ∧
        sf.readReg64 .lr = entry.readReg64 .lr ∧ MallocngProcPreserved entry sf)
        ((out ↦₆₄ 0#64) ∗ ((out + 8#64) ↦₆₄ sm.readReg64 .x0) ∗
          ((out + 16#64) ↦₆₄ req) ∗ memRegion sm.sp 48)) :=
    SepWP.mono hepi (fun _ _ _ _ hp => ⟨⟨hp.1, hp.2.1⟩, hp.2.2⟩)
  refine SepWP.mono (SepWP.weaken_pre (by rw [hspm]; sep_entail) (SepWP.frame_sepPost hepi'
    (F := MallocngBlockTokenK γ (sm.readReg64 .x0) req.toNat 0 ∗
      memRegion (sm.readReg64 .x0) req.toNat ∗
      MallocngEnv mallocngIface γ tierCEnframeStoreAddrs tp brkStart
        (mallocngAllocBudget true req.toNat b) roots sm ∗ stackFrameAt s0.sp mallocngStackBytes))) ?_
    (by wp_close_oom_default)
  intro sf Pf hpcf hrunf hpost
  rcases hpost with ⟨⟨hvm, hspf, hcsf, hlrf, hprocf⟩, hQf⟩
  have htail : MallocngProcPreserved sm sf := by
    have hprocm' := hstablem.2.2.2.2.2.2.2.2
    unfold MallocngProcPreserved at *
    simp_all
  refine ⟨by simpa only [hspm] using hspf, hcsf, hlrf, hprocf,
    (by unfold physPlusRw; rw [hvm.2.2.2.2.1, rwBytes_congr (congrFun hvm.2.1)]; exact hconm),
    (by simpa only [hvm.2.2.2.2.1] using hresm), roots,
    heapRwCover_of_perm _ _ _ roots hcovm (congrFun hvm.2.1),
    (by simpa only [hvm.2.1] using hmapm),
    (by simpa only [MallocngNoOrphanMappings, hvm.2.1] using hno),
    sm.readReg64 .x0, hne, halign, hwrap, Entails.trans hQf ?_⟩
  rw [← heapVecU8_env_prefix mallocngIface γ tierCEnframeStoreAddrs tp brkStart
    (mallocngAllocBudget true req.toNat b) roots sm sf htail hvm.2.2.1, hspm]
  sep_entail

end CaseStudies.AlloyRlp.Proofs
