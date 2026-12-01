module

public import CaseStudies.AlloyRlp.Proofs.TierBVectorOom
public import CaseStudies.AlloyRlp.Proofs.TierBVectorPureRecheck
public import CaseStudies.AlloyRlp.Proofs.HeapVecU64Grow
public import CaseStudies.AlloyRlp.Proofs.HeapVecU64FinishGrow
import all CaseStudies.AlloyRlp.Proofs.TierBVectorPureRecheck
import all CaseStudies.AlloyRlp.Proofs.HeapVecU8AllocatorFinish
import all CaseStudies.AlloyRlp.Proofs.HeapVecU64AllocatorFinish

import all CaseStudies.AlloyRlp.Proofs.HeapVecU64Grow
import all CaseStudies.AlloyRlp.Proofs.HeapVecU64FinishGrow
import all CaseStudies.AlloyRlp.Proofs.HeapVecU64FinishResume
import all CaseStudies.AlloyRlp.Proofs.HeapVecU64AllocRequests
import all CaseStudies.AlloyRlp.Proofs.HeapVecU64AllocatorPrefix
import all CaseStudies.AlloyRlp.Proofs.HeapVecU64AllocatorResume

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.TierBVectorCalls
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng
open VerifiedLibraries.Mallocng.Proofs
open CaseStudies.AlloyRlp.Proofs.TierBVectorPureRechecked.CaseStudies.AlloyRlp.Proofs

export CaseStudies.AlloyRlp.Proofs.TierBVectorPureRechecked.CaseStudies.AlloyRlp.Proofs
  (heapPC8 heapPC11 heapPC12 heapPC66
    heapVecU8_finish_to_malloc_preserved heapVecU8_finish_to_realloc_preserved
    heapVecU8_finish_alloc_ok_preserved heapVecU8_finish_realloc_ok_preserved
    heapVecU64_finish_to_malloc_preserved heapVecU64_finish_realloc_enter_preserved
    heapVecU64_finish_ok_preserved)

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

private theorem malloc_post_eq (J : MallocngIface) (svc : State → State)
    (γ : GhostName) (A : VerifiedLibraries.Mallocng.MallocngAddrs) (base : BitVec 64) :
    (tierBVectorMallocSpec J svc γ A base).post = (allocatorMallocSpec J svc γ A base).post := rfl

private theorem realloc_post_eq (J : MallocngIface) (svc : State → State)
    (γ : GhostName) (A : VerifiedLibraries.Mallocng.MallocngAddrs) (base : BitVec 64) :
    (tierBVectorReallocSpec J svc γ A base).post = (allocatorReallocSpec J svc γ A base).post := rfl

/-- From the real malloc entry through finish-grow's successful return, with
the returned block, scratch, budget, and no-orphan environment all retained.
The allocator may still terminate in its exact OOM outcome. No final LR
preservation is required of malloc: finish-grow restores its saved LR. -/
theorem heapVecU8_malloc_finish_return [RlpHeapPlaced] {J : MallocngIface}
    (hAlloc : TierBProvedAllocator J heapMpl) (γ : GhostName)
    (entry s0 : State) (out req tp brkStart : BitVec 64) (b : MallocngBudget)
    (ivs : List (BitVec 64 × Nat))
    (hreq : req.toNat ≤ MallocngMaxAllocSize)
    (hpc : s0.pc = heapMpl.base 44) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx0 : s0.readReg64 .x0 = req)
    (hx19 : s0.readReg64 .x19 = req) (hx20 : s0.readReg64 .x20 = out)
    (hlr : s0.readReg64 .lr = heapPl66.base + 100#64)
    (hstable : heapU8GrowStable entry s0)
    (hcl : alloyRlpHeapMultiLib.CodeLoaded heapMpl s0.mem) :
    let A := mallocngAddrsOfPlacement (heapAllocatorSparsePlacement heapMpl)
    SepWP (heapPC12.rebase heapPl12.base (fun _ => none)) (entry.readReg64 .lr) s0
      ((MallocngEnv J γ A tp brkStart b ivs s0 ∗ stackFrameAt s0.sp mallocngStackBytes) ∗
        memRegion out 24 ∗ heapU8FinishSaved s0.sp entry)
      (fun sf Q =>
        sf.sp = s0.sp + 32#64 ∧ CalleeSavedPreserved entry sf ∧
        sf.readReg64 .lr = entry.readReg64 .lr ∧ MallocngProcPreserved entry sf ∧
        ∃ data : BitVec 64, data ≠ 0#64 ∧ 16 ∣ data.toNat ∧
          data.toNat + req.toNat < 2^64 ∧
          MallocngCallAccounting 16 (MallocngStepBound req.toNat b.peakCount) s0 sf ∧
          (Q ⊢
            ((out ↦₆₄ 0#64) ∗ ((out + 8#64) ↦₆₄ data) ∗
              ((out + 16#64) ↦₆₄ req) ∗ memRegion s0.sp 32) ∗
            (J.Block γ data req.toNat ∗ memRegion data req.toNat) ∗
            MallocngPostEnv J γ A tp brkStart (mallocngAllocBudget true req.toNat b) ivs s0 sf ∗
            stackFrameAt s0.sp mallocngStackBytes))
      (fun sf => ⌜MallocngTightOomCond appendWritableSvc req.toNat b.peakCount s0 sf⌝) := by
  dsimp only
  apply MultiPlacedLib.seq_codeLoaded (mid := s0.readReg64 .lr) hcl
  have hcall := tierBVector_malloc_cross hAlloc γ
    (heapPC12.rebase heapPl12.base (fun _ => none))
    (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _) rfl
  refine SepWP.call_subroutine_frame hcall
    (x := (req, s0.sp, tp, brkStart, b, ivs))
    (F := memRegion out 24 ∗ heapU8FinishSaved s0.sp entry)
    hpc hrun hsp rfl ?_ ?_ ?_ ?_ ?_
  · intro R hm
    simpa [MultiPlacedLib.withCodeLoaded, tierBVectorMallocSpec, allocatorMallocSpec, mallocngMallocTightSpec, hcl, hx0,
      Arm64.CType.SizeT, Arm64.CType.SemType.valWf, sepConj_assoc] using hm
  · intro R sf hs hm
    simp [MultiPlacedLib.withCodeLoaded, tierBVectorMallocSpec, allocatorMallocSpec, mallocngMallocTightSpec] at hm
  · intro R code sf hs hm
    simp [MultiPlacedLib.withCodeLoaded, tierBVectorMallocSpec, allocatorMallocSpec, mallocngMallocTightSpec] at hm
  · intro sm hpcm hrunm hspm hcsm
    simp only [MultiPlacedLib.withCodeLoaded]
    rw [malloc_post_eq]
    rw [heapVecU8_malloc_post _ _ _ _ _ _ _ _ _ _ _ _ _ hreq]
    simp only [sepConj_assoc]
    apply SepWP.pure_elim
    rintro ⟨⟨hne, halign, hwrap⟩, haccount⟩
    apply SepWP.done hpcm hrunm
    intro hclm
    have hstablem := heapU8GrowStable_trans hstable
      (heapVecU8_allocator_return_stable hcsm haccount.1)
    have hspal : sm.spAligned = true := by simpa only [State.spAligned, hspm] using hsp
    have h19 : sm.readReg64 .x19 = BitVec.ofNat 64 req.toNat := by
      simpa using hcsm.1.trans hx19
    have h20 : sm.readReg64 .x20 = out := hcsm.2.1.trans hx20
    apply MultiPlacedLib.sepWP_of_other_block_hooks (i := 12) (X := fun _ => none) (svc := appendWritableSvc) (j := 66) (by decide) rfl hclm
    have hepi := heapVecU8_finish_alloc_ok_preserved entry sm out (sm.readReg64 .x0)
      req.toNat hne (hpcm.trans hlr) hrunm hspal rfl h19 h20 hstablem
    have hepi' : SepWP _ _ _ _
        (sepPost (fun sf => ProofLib.NonSyscallPreserved sm sf ∧
          sf.sp = sm.sp + 32#64 ∧ CalleeSavedPreserved entry sf ∧
          sf.readReg64 .lr = entry.readReg64 .lr ∧ MallocngProcPreserved entry sf)
          ((out ↦₆₄ 0#64) ∗ ((out + 8#64) ↦₆₄ sm.readReg64 .x0) ∗
            ((out + 16#64) ↦₆₄ BitVec.ofNat 64 req.toNat) ∗ memRegion sm.sp 32)) :=
      SepWP.mono hepi (fun _ _ _ _ hp => ⟨⟨hp.1, hp.2.1⟩, hp.2.2⟩)
    refine SepWP.mono (SepWP.weaken_pre ?_
      (SepWP.frame_sepPost hepi'
        (F := (J.Block γ (sm.readReg64 .x0) req.toNat ∗
          memRegion (sm.readReg64 .x0) req.toNat) ∗
          MallocngPostEnv J γ
            (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement heapMpl))
            tp brkStart (mallocngAllocBudget true req.toNat b) ivs s0 sm ∗
          stackFrameAt s0.sp mallocngStackBytes))) ?_ (by wp_close_oom_default)
    · rw [hspm]
      sep_entail
    · intro sf Pf hpcf hrunf hpost
      rcases hpost with ⟨⟨hvm, hspf, hcsf, hlrf, hprocf⟩, hQ⟩
      have htail : MallocngProcPreserved sm sf := by
        have hprocm : MallocngProcPreserved entry sm := by
          rcases hstablem with ⟨_, _, _, _, _, _, _, _, _, hp⟩
          exact hp
        unfold MallocngProcPreserved at *
        simp_all
      refine ⟨hspm ▸ hspf, hcsf, hlrf, hprocf, sm.readReg64 .x0,
        hne, halign, hwrap,
        heapVecU8_callAccounting_resume haccount htail hvm.2.1, ?_⟩
      simp only [hspm, BitVec.ofNat_toNat, BitVec.setWidth_eq] at hQ
      have henv := heapVecU8_postEnv_resume J γ
        (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement heapMpl))
        tp brkStart (mallocngAllocBudget true req.toNat b) ivs s0 sm sf
        htail hvm.2.2.1 hvm.2.1
      have hout := sepConj_mono_right
        (P := (out ↦₆₄ 0#64) ∗ ((out + 8#64) ↦₆₄ sm.readReg64 .x0) ∗
          ((out + 16#64) ↦₆₄ req) ∗ memRegion s0.sp 32)
        (sepConj_mono_right
          (P := J.Block γ (sm.readReg64 .x0) req.toNat ∗ memRegion (sm.readReg64 .x0) req.toNat)
          (sepConj_mono_left (Q := stackFrameAt s0.sp mallocngStackBytes) henv))
      exact Entails.trans hQ (by simpa only [sepConj_assoc] using hout)
  · intro R sf hs hm
    exact Satisfies.drop_mid (F := memRegion out 24 ∗ heapU8FinishSaved s0.sp entry)
      (by simpa [MultiPlacedLib.withCodeLoaded, tierBVectorMallocSpec, allocatorMallocSpec, mallocngMallocTightSpec, hreq,
        sepConj_assoc] using hm)

/-- The repeated-growth twin: the actual realloc entry consumes the old
partly initialized block, and finish-grow returns the new block and preserved
prefix. Accounting includes the upstream alignment allowance even for u8. -/
theorem heapVecU8_realloc_finish_return [RlpHeapPlaced] {J : MallocngIface}
    (hAlloc : TierBProvedAllocator J heapMpl) (γ : GhostName)
    (entry s0 : State) (out oldData req tp brkStart : BitVec 64)
    (capacity : Nat) (oldBs : List (BitVec 8)) (b : MallocngBudget)
    (ivs : List (BitVec 64 × Nat))
    (hreq : req.toNat ≤ MallocngMaxAllocSize)
    (hpc : s0.pc = heapMpl.base 52) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx0 : s0.readReg64 .x0 = oldData)
    (hx1 : s0.readReg64 .x1 = req)
    (hx19 : s0.readReg64 .x19 = req) (hx20 : s0.readReg64 .x20 = out)
    (hlr : s0.readReg64 .lr = heapPl66.base + 44#64)
    (hstable : heapU8GrowStable entry s0)
    (hcl : alloyRlpHeapMultiLib.CodeLoaded heapMpl s0.mem) :
    let A := mallocngAddrsOfPlacement (heapAllocatorSparsePlacement heapMpl)
    let kept := oldBs.take req.toNat
    SepWP (heapPC12.rebase heapPl12.base (fun _ => none)) (entry.readReg64 .lr) s0
      ((⌜(MallocngInitBlock J γ).pureWf oldData (capacity, oldBs)⌝ ∗
        (MallocngInitBlock J γ).interp oldData (capacity, oldBs) ∗
        MallocngEnv J γ A tp brkStart b ivs s0 ∗ stackFrameAt s0.sp mallocngStackBytes) ∗
        memRegion out 24 ∗ heapU8FinishSaved s0.sp entry)
      (fun sf Q =>
        sf.sp = s0.sp + 32#64 ∧ CalleeSavedPreserved entry sf ∧
        sf.readReg64 .lr = entry.readReg64 .lr ∧ MallocngProcPreserved entry sf ∧
        ∃ data : BitVec 64, data ≠ 0#64 ∧ 16 ∣ data.toNat ∧
          data.toNat + req.toNat < 2^64 ∧ kept.length ≤ req.toNat ∧
          MallocngCallAccounting 16
            (MallocngStepBound (req.toNat + MaxAlignedAllocAlign) b.peakCount) s0 sf ∧
          (Q ⊢
            ((out ↦₆₄ 0#64) ∗ ((out + 8#64) ↦₆₄ data) ∗
              ((out + 16#64) ↦₆₄ req) ∗ memRegion s0.sp 32) ∗
            (MallocngInitBlock J γ).interp data (req.toNat, kept) ∗
            MallocngPostEnv J γ A tp brkStart
              (mallocngReallocBudget true (some (capacity, oldBs)) req.toNat b) ivs s0 sf ∗
            stackFrameAt s0.sp mallocngStackBytes))
      (fun sf =>
        ⌜MallocngTightOomCond appendWritableSvc req.toNat
          b.peakCount s0 sf⌝) := by
  dsimp only
  apply MultiPlacedLib.seq_codeLoaded (mid := s0.readReg64 .lr) hcl
  have hcall := tierBVector_realloc_cross hAlloc γ
    (heapPC12.rebase heapPl12.base (fun _ => none))
    (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _) rfl
  refine SepWP.call_subroutine_frame hcall
    (x := (oldData, req, s0.sp, some (capacity, oldBs), tp, brkStart, b, ivs))
    (F := memRegion out 24 ∗ heapU8FinishSaved s0.sp entry)
    hpc hrun hsp rfl ?_ ?_ ?_ ?_ ?_
  · intro R hm
    simpa [MultiPlacedLib.withCodeLoaded, tierBVectorReallocSpec, mallocngReallocTightSpec, hcl, hx0, hx1,
      Arm64.CType.SizeT, Arm64.CType.SemType.valWf,
      Arm64.CType.OptOwn, Arm64.CType.CondOwn, sepConj_assoc] using hm
  · intro R sf hs hm
    simp [MultiPlacedLib.withCodeLoaded, tierBVectorReallocSpec, mallocngReallocTightSpec] at hm
  · intro R code sf hs hm
    simp [MultiPlacedLib.withCodeLoaded, tierBVectorReallocSpec, mallocngReallocTightSpec] at hm
  · intro sm hpcm hrunm hspm hcsm
    simp only [MultiPlacedLib.withCodeLoaded]
    rw [realloc_post_eq]
    rw [heapVecU8_realloc_post _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hreq]
    simp only [sepConj_assoc, Option.map_some, Option.getD_some]
    apply SepWP.pure_elim
    rintro ⟨⟨hne, halign, hwrap, hkept⟩, haccount⟩
    apply SepWP.done hpcm hrunm
    intro hclm
    have hstablem := heapU8GrowStable_trans hstable
      (heapVecU8_allocator_return_stable hcsm haccount.1)
    have hspal : sm.spAligned = true := by simpa only [State.spAligned, hspm] using hsp
    have h19 : sm.readReg64 .x19 = BitVec.ofNat 64 req.toNat := by
      simpa using hcsm.1.trans hx19
    have h20 : sm.readReg64 .x20 = out := hcsm.2.1.trans hx20
    apply MultiPlacedLib.sepWP_of_other_block_hooks (i := 12) (X := fun _ => none) (svc := appendWritableSvc) (j := 66) (by decide) rfl hclm
    have hepi := heapVecU8_finish_realloc_ok_preserved entry sm out (sm.readReg64 .x0)
      req.toNat hne (hpcm.trans hlr) hrunm hspal rfl h19 h20 hstablem
    have hepi' : SepWP _ _ _ _
        (sepPost (fun sf => ProofLib.NonSyscallPreserved sm sf ∧
          sf.sp = sm.sp + 32#64 ∧ CalleeSavedPreserved entry sf ∧
          sf.readReg64 .lr = entry.readReg64 .lr ∧ MallocngProcPreserved entry sf)
          ((out ↦₆₄ 0#64) ∗ ((out + 8#64) ↦₆₄ sm.readReg64 .x0) ∗
            ((out + 16#64) ↦₆₄ BitVec.ofNat 64 req.toNat) ∗ memRegion sm.sp 32)) :=
      SepWP.mono hepi (fun _ _ _ _ hp => ⟨⟨hp.1, hp.2.1⟩, hp.2.2⟩)
    refine SepWP.mono (SepWP.weaken_pre ?_
      (SepWP.frame_sepPost hepi'
        (F := (MallocngInitBlock J γ).interp (sm.readReg64 .x0)
          (req.toNat, oldBs.take req.toNat) ∗
          MallocngPostEnv J γ
            (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement heapMpl))
            tp brkStart (mallocngReallocBudget true (some (capacity, oldBs)) req.toNat b)
            ivs s0 sm ∗ stackFrameAt s0.sp mallocngStackBytes))) ?_ (by wp_close_oom_default)
    · rw [hspm]
      dsimp only [MallocngInitBlock]
      sep_entail
    · intro sf Pf hpcf hrunf hpost
      rcases hpost with ⟨⟨hvm, hspf, hcsf, hlrf, hprocf⟩, hQ⟩
      have htail : MallocngProcPreserved sm sf := by
        have hprocm : MallocngProcPreserved entry sm := by
          rcases hstablem with ⟨_, _, _, _, _, _, _, _, _, hp⟩
          exact hp
        unfold MallocngProcPreserved at *
        simp_all
      refine ⟨hspm ▸ hspf, hcsf, hlrf, hprocf, sm.readReg64 .x0,
        hne, halign, hwrap, hkept,
        heapVecU8_callAccounting_resume haccount htail hvm.2.1, ?_⟩
      simp only [hspm, BitVec.ofNat_toNat, BitVec.setWidth_eq] at hQ
      have henv := heapVecU8_postEnv_resume J γ
        (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement heapMpl))
        tp brkStart (mallocngReallocBudget true (some (capacity, oldBs)) req.toNat b)
        ivs s0 sm sf htail hvm.2.2.1 hvm.2.1
      have hout := sepConj_mono_right
        (P := (out ↦₆₄ 0#64) ∗ ((out + 8#64) ↦₆₄ sm.readReg64 .x0) ∗
          ((out + 16#64) ↦₆₄ req) ∗ memRegion s0.sp 32)
        (sepConj_mono_right
          (P := (MallocngInitBlock J γ).interp (sm.readReg64 .x0)
            (req.toNat, oldBs.take req.toNat))
          (sepConj_mono_left (Q := stackFrameAt s0.sp mallocngStackBytes) henv))
      exact Entails.trans hQ (by simpa only [sepConj_assoc] using hout)
  · intro R sf hs hm
    exact Satisfies.drop_mid (F := memRegion out 24 ∗ heapU8FinishSaved s0.sp entry)
      (by simpa [MultiPlacedLib.withCodeLoaded, tierBVectorReallocSpec, mallocngReallocTightSpec, hreq,
        sepConj_assoc] using hm)


theorem heapVecU64_malloc_finish_return [RlpHeapPlaced] {J : MallocngIface}
    (hAlloc : TierBProvedAllocator J heapMpl) (γ : GhostName)
    (entry s0 : State) (out req tp brkStart : BitVec 64) (b : MallocngBudget)
    (ivs : List (BitVec 64 × Nat))
    (hreq : req.toNat ≤ MallocngMaxAllocSize)
    (hpc : s0.pc = heapMpl.base 44) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx0 : s0.readReg64 .x0 = req)
    (hx19 : s0.readReg64 .x19 = out) (hx20 : s0.readReg64 .x20 = req)
    (hlr : s0.readReg64 .lr = heapPl8.base + 200#64)
    (hstable : heapU64FinishStable entry s0)
    (hcl : alloyRlpHeapMultiLib.CodeLoaded heapMpl s0.mem) :
    let A := mallocngAddrsOfPlacement (heapAllocatorSparsePlacement heapMpl)
    SepWP (heapPC8.rebase heapPl8.base (fun _ => none)) (entry.readReg64 .lr) s0
      ((MallocngEnv J γ A tp brkStart b ivs s0 ∗ stackFrameAt s0.sp mallocngStackBytes) ∗
        memRegion out 24 ∗ heapU64FinishSaved s0.sp entry)
      (fun sf Q =>
        sf.sp = s0.sp + 48#64 ∧ CalleeSavedPreserved entry sf ∧
        sf.readReg64 .lr = entry.readReg64 .lr ∧ MallocngProcPreserved entry sf ∧
        ∃ data : BitVec 64, data ≠ 0#64 ∧ 16 ∣ data.toNat ∧
          data.toNat + req.toNat < 2^64 ∧
          MallocngCallAccounting 16 (MallocngStepBound req.toNat b.peakCount) s0 sf ∧
          (Q ⊢
            ((out ↦₆₄ 0#64) ∗ ((out + 8#64) ↦₆₄ data) ∗
              ((out + 16#64) ↦₆₄ req) ∗ memRegion s0.sp 48) ∗
            (J.Block γ data req.toNat ∗ memRegion data req.toNat) ∗
            MallocngPostEnv J γ A tp brkStart (mallocngAllocBudget true req.toNat b) ivs s0 sf ∗
            stackFrameAt s0.sp mallocngStackBytes))
      (fun sf => ⌜MallocngTightOomCond appendWritableSvc req.toNat b.peakCount s0 sf⌝) := by
  dsimp only
  apply MultiPlacedLib.seq_codeLoaded (mid := s0.readReg64 .lr) hcl
  have hcall := tierBVector_malloc_cross hAlloc γ
    (heapPC8.rebase heapPl8.base (fun _ => none))
    (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _) rfl
  refine SepWP.call_subroutine_frame hcall
    (x := (req, s0.sp, tp, brkStart, b, ivs))
    (F := memRegion out 24 ∗ heapU64FinishSaved s0.sp entry)
    hpc hrun hsp rfl ?_ ?_ ?_ ?_ ?_
  · intro R hm
    simpa [MultiPlacedLib.withCodeLoaded, tierBVectorMallocSpec, allocatorMallocSpec, mallocngMallocTightSpec, hcl, hx0,
      Arm64.CType.SizeT, Arm64.CType.SemType.valWf, sepConj_assoc] using hm
  · intro R sf hs hm
    simp [MultiPlacedLib.withCodeLoaded, tierBVectorMallocSpec, allocatorMallocSpec, mallocngMallocTightSpec] at hm
  · intro R code sf hs hm
    simp [MultiPlacedLib.withCodeLoaded, tierBVectorMallocSpec, allocatorMallocSpec, mallocngMallocTightSpec] at hm
  · intro sm hpcm hrunm hspm hcsm
    simp only [MultiPlacedLib.withCodeLoaded]
    rw [malloc_post_eq]
    rw [heapVecU8_malloc_post _ _ _ _ _ _ _ _ _ _ _ _ _ hreq]
    simp only [sepConj_assoc]
    apply SepWP.pure_elim
    rintro ⟨⟨hne, halign, hwrap⟩, haccount⟩
    apply SepWP.done hpcm hrunm
    intro hclm
    have hstablem := heapU64FinishStable_trans hstable
      (heapU64FinishStable_of_calleeSaved hcsm haccount.1)
    have hspal : sm.spAligned = true := by simpa only [State.spAligned, hspm] using hsp
    have h19 : sm.readReg64 .x19 = out := hcsm.1.trans hx19
    have h20 : sm.readReg64 .x20 = req := hcsm.2.1.trans hx20
    apply MultiPlacedLib.sepWP_of_other_block_hooks (i := 8) (X := fun _ => none) (svc := appendWritableSvc) (j := 8) (by decide) rfl hclm
    have hepi := heapVecU64_finish_ok_preserved entry sm out (sm.readReg64 .x0)
      req true hne (hpcm.trans hlr) hrunm hspal rfl h19 h20 hstablem
    have hepi' : SepWP _ _ _ _
        (sepPost (fun sf => ProofLib.NonSyscallPreserved sm sf ∧
          sf.sp = sm.sp + 48#64 ∧ CalleeSavedPreserved entry sf ∧
          sf.readReg64 .lr = entry.readReg64 .lr ∧ MallocngProcPreserved entry sf)
          ((out ↦₆₄ 0#64) ∗ ((out + 8#64) ↦₆₄ sm.readReg64 .x0) ∗
            ((out + 16#64) ↦₆₄ req) ∗ memRegion sm.sp 48)) :=
      SepWP.mono hepi (fun _ _ _ _ hp => ⟨⟨hp.1, hp.2.1⟩, hp.2.2⟩)
    refine SepWP.mono (SepWP.weaken_pre ?_
      (SepWP.frame_sepPost hepi'
        (F := (J.Block γ (sm.readReg64 .x0) req.toNat ∗
          memRegion (sm.readReg64 .x0) req.toNat) ∗
          MallocngPostEnv J γ
            (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement heapMpl))
            tp brkStart (mallocngAllocBudget true req.toNat b) ivs s0 sm ∗
          stackFrameAt s0.sp mallocngStackBytes))) ?_ (by wp_close_oom_default)
    · rw [hspm]
      sep_entail
    · intro sf Pf hpcf hrunf hpost
      rcases hpost with ⟨⟨hvm, hspf, hcsf, hlrf, hprocf⟩, hQ⟩
      have htail : MallocngProcPreserved sm sf := by
        have hprocm : MallocngProcPreserved entry sm := by
          rcases hstablem with ⟨_, _, _, _, _, _, _, _, hp⟩
          exact hp
        unfold MallocngProcPreserved at *
        simp_all
      refine ⟨hspm ▸ hspf, hcsf, hlrf, hprocf, sm.readReg64 .x0,
        hne, halign, hwrap,
        heapVecU8_callAccounting_resume haccount htail hvm.2.1, ?_⟩
      simp only [hspm] at hQ
      have henv := heapVecU8_postEnv_resume J γ
        (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement heapMpl))
        tp brkStart (mallocngAllocBudget true req.toNat b) ivs s0 sm sf
        htail hvm.2.2.1 hvm.2.1
      have hout := sepConj_mono_right
        (P := (out ↦₆₄ 0#64) ∗ ((out + 8#64) ↦₆₄ sm.readReg64 .x0) ∗
          ((out + 16#64) ↦₆₄ req) ∗ memRegion s0.sp 48)
        (sepConj_mono_right
          (P := J.Block γ (sm.readReg64 .x0) req.toNat ∗ memRegion (sm.readReg64 .x0) req.toNat)
          (sepConj_mono_left (Q := stackFrameAt s0.sp mallocngStackBytes) henv))
      exact Entails.trans hQ (by simpa only [sepConj_assoc] using hout)
  · intro R sf hs hm
    exact Satisfies.drop_mid (F := memRegion out 24 ∗ heapU64FinishSaved s0.sp entry)
      (by simpa [MultiPlacedLib.withCodeLoaded, tierBVectorMallocSpec, allocatorMallocSpec, mallocngMallocTightSpec, hreq,
        sepConj_assoc] using hm)

/-- The repeated-growth twin: the actual realloc entry consumes the old
partly initialized block, and finish-grow returns the new block and preserved
prefix. Accounting includes the upstream alignment allowance even for u8. -/
theorem heapVecU64_realloc_finish_return [RlpHeapPlaced] {J : MallocngIface}
    (hAlloc : TierBProvedAllocator J heapMpl) (γ : GhostName)
    (entry s0 : State) (out oldData req tp brkStart : BitVec 64)
    (capacity : Nat) (oldBs : List (BitVec 8)) (b : MallocngBudget)
    (ivs : List (BitVec 64 × Nat))
    (hreq : req.toNat ≤ MallocngMaxAllocSize)
    (hpc : s0.pc = heapMpl.base 52) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx0 : s0.readReg64 .x0 = oldData)
    (hx1 : s0.readReg64 .x1 = req)
    (hx19 : s0.readReg64 .x19 = out) (hx20 : s0.readReg64 .x20 = req)
    (hlr : s0.readReg64 .lr = heapPl8.base + 176#64)
    (hstable : heapU64FinishStable entry s0)
    (hcl : alloyRlpHeapMultiLib.CodeLoaded heapMpl s0.mem) :
    let A := mallocngAddrsOfPlacement (heapAllocatorSparsePlacement heapMpl)
    let kept := oldBs.take req.toNat
    SepWP (heapPC8.rebase heapPl8.base (fun _ => none)) (entry.readReg64 .lr) s0
      ((⌜(MallocngInitBlock J γ).pureWf oldData (capacity, oldBs)⌝ ∗
        (MallocngInitBlock J γ).interp oldData (capacity, oldBs) ∗
        MallocngEnv J γ A tp brkStart b ivs s0 ∗ stackFrameAt s0.sp mallocngStackBytes) ∗
        memRegion out 24 ∗ heapU64FinishSaved s0.sp entry)
      (fun sf Q =>
        sf.sp = s0.sp + 48#64 ∧ CalleeSavedPreserved entry sf ∧
        sf.readReg64 .lr = entry.readReg64 .lr ∧ MallocngProcPreserved entry sf ∧
        ∃ data : BitVec 64, data ≠ 0#64 ∧ 16 ∣ data.toNat ∧
          data.toNat + req.toNat < 2^64 ∧ kept.length ≤ req.toNat ∧
          MallocngCallAccounting 16
            (MallocngStepBound (req.toNat + MaxAlignedAllocAlign) b.peakCount) s0 sf ∧
          (Q ⊢
            ((out ↦₆₄ 0#64) ∗ ((out + 8#64) ↦₆₄ data) ∗
              ((out + 16#64) ↦₆₄ req) ∗ memRegion s0.sp 48) ∗
            (MallocngInitBlock J γ).interp data (req.toNat, kept) ∗
            MallocngPostEnv J γ A tp brkStart
              (mallocngReallocBudget true (some (capacity, oldBs)) req.toNat b) ivs s0 sf ∗
            stackFrameAt s0.sp mallocngStackBytes))
      (fun sf =>
        ⌜MallocngTightOomCond appendWritableSvc req.toNat
          b.peakCount s0 sf⌝) := by
  dsimp only
  apply MultiPlacedLib.seq_codeLoaded (mid := s0.readReg64 .lr) hcl
  have hcall := tierBVector_realloc_cross hAlloc γ
    (heapPC8.rebase heapPl8.base (fun _ => none))
    (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _) rfl
  refine SepWP.call_subroutine_frame hcall
    (x := (oldData, req, s0.sp, some (capacity, oldBs), tp, brkStart, b, ivs))
    (F := memRegion out 24 ∗ heapU64FinishSaved s0.sp entry)
    hpc hrun hsp rfl ?_ ?_ ?_ ?_ ?_
  · intro R hm
    simpa [MultiPlacedLib.withCodeLoaded, tierBVectorReallocSpec, mallocngReallocTightSpec, hcl, hx0, hx1,
      Arm64.CType.SizeT, Arm64.CType.SemType.valWf,
      Arm64.CType.OptOwn, Arm64.CType.CondOwn, sepConj_assoc] using hm
  · intro R sf hs hm
    simp [MultiPlacedLib.withCodeLoaded, tierBVectorReallocSpec, mallocngReallocTightSpec] at hm
  · intro R code sf hs hm
    simp [MultiPlacedLib.withCodeLoaded, tierBVectorReallocSpec, mallocngReallocTightSpec] at hm
  · intro sm hpcm hrunm hspm hcsm
    simp only [MultiPlacedLib.withCodeLoaded]
    rw [realloc_post_eq]
    rw [heapVecU8_realloc_post _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hreq]
    simp only [sepConj_assoc, Option.map_some, Option.getD_some]
    apply SepWP.pure_elim
    rintro ⟨⟨hne, halign, hwrap, hkept⟩, haccount⟩
    apply SepWP.done hpcm hrunm
    intro hclm
    have hstablem := heapU64FinishStable_trans hstable
      (heapU64FinishStable_of_calleeSaved hcsm haccount.1)
    have hspal : sm.spAligned = true := by simpa only [State.spAligned, hspm] using hsp
    have h19 : sm.readReg64 .x19 = out := hcsm.1.trans hx19
    have h20 : sm.readReg64 .x20 = req := hcsm.2.1.trans hx20
    apply MultiPlacedLib.sepWP_of_other_block_hooks (i := 8) (X := fun _ => none) (svc := appendWritableSvc) (j := 8) (by decide) rfl hclm
    have hepi := heapVecU64_finish_ok_preserved entry sm out (sm.readReg64 .x0)
      req false hne (hpcm.trans hlr) hrunm hspal rfl h19 h20 hstablem
    have hepi' : SepWP _ _ _ _
        (sepPost (fun sf => ProofLib.NonSyscallPreserved sm sf ∧
          sf.sp = sm.sp + 48#64 ∧ CalleeSavedPreserved entry sf ∧
          sf.readReg64 .lr = entry.readReg64 .lr ∧ MallocngProcPreserved entry sf)
          ((out ↦₆₄ 0#64) ∗ ((out + 8#64) ↦₆₄ sm.readReg64 .x0) ∗
            ((out + 16#64) ↦₆₄ req) ∗ memRegion sm.sp 48)) :=
      SepWP.mono hepi (fun _ _ _ _ hp => ⟨⟨hp.1, hp.2.1⟩, hp.2.2⟩)
    refine SepWP.mono (SepWP.weaken_pre ?_
      (SepWP.frame_sepPost hepi'
        (F := (MallocngInitBlock J γ).interp (sm.readReg64 .x0)
          (req.toNat, oldBs.take req.toNat) ∗
          MallocngPostEnv J γ
            (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement heapMpl))
            tp brkStart (mallocngReallocBudget true (some (capacity, oldBs)) req.toNat b)
            ivs s0 sm ∗ stackFrameAt s0.sp mallocngStackBytes))) ?_ (by wp_close_oom_default)
    · rw [hspm]
      dsimp only [MallocngInitBlock]
      sep_entail
    · intro sf Pf hpcf hrunf hpost
      rcases hpost with ⟨⟨hvm, hspf, hcsf, hlrf, hprocf⟩, hQ⟩
      have htail : MallocngProcPreserved sm sf := by
        have hprocm : MallocngProcPreserved entry sm := by
          rcases hstablem with ⟨_, _, _, _, _, _, _, _, hp⟩
          exact hp
        unfold MallocngProcPreserved at *
        simp_all
      refine ⟨hspm ▸ hspf, hcsf, hlrf, hprocf, sm.readReg64 .x0,
        hne, halign, hwrap, hkept,
        heapVecU8_callAccounting_resume haccount htail hvm.2.1, ?_⟩
      simp only [hspm] at hQ
      have henv := heapVecU8_postEnv_resume J γ
        (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement heapMpl))
        tp brkStart (mallocngReallocBudget true (some (capacity, oldBs)) req.toNat b)
        ivs s0 sm sf htail hvm.2.2.1 hvm.2.1
      have hout := sepConj_mono_right
        (P := (out ↦₆₄ 0#64) ∗ ((out + 8#64) ↦₆₄ sm.readReg64 .x0) ∗
          ((out + 16#64) ↦₆₄ req) ∗ memRegion s0.sp 48)
        (sepConj_mono_right
          (P := (MallocngInitBlock J γ).interp (sm.readReg64 .x0)
            (req.toNat, oldBs.take req.toNat))
          (sepConj_mono_left (Q := stackFrameAt s0.sp mallocngStackBytes) henv))
      exact Entails.trans hQ (by simpa only [sepConj_assoc] using hout)
  · intro R sf hs hm
    exact Satisfies.drop_mid (F := memRegion out 24 ∗ heapU64FinishSaved s0.sp entry)
      (by simpa [MultiPlacedLib.withCodeLoaded, tierBVectorReallocSpec, mallocngReallocTightSpec, hreq,
        sepConj_assoc] using hm)


/-- The whole first-allocation finish-grow routine, including the real
marker, System shim, malloc call, and saved-frame return. Placement and concrete-interface identity identify the proved allocator.
The internal OOM outcome retains the tight original-request predicate. -/
theorem heapVecU8_finish_malloc [RlpHeapPlaced] {J : MallocngIface}
    (hAlloc : TierBProvedAllocator J heapMpl) (γ : GhostName)
    (s0 : State) (out tp brkStart : BitVec 64) (capacity : Nat)
    (b : MallocngBudget) (ivs : List (BitVec 64 × Nat))
    (hpos : 0 < capacity) (hcap : capacity < 2^63)
    (hreq : capacity ≤ MallocngMaxAllocSize)
    (hpc : s0.pc = heapPl66.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx0 : s0.readReg64 .x0 = out)
    (hx1 : s0.readReg64 .x1 = 0#64)
    (hx3 : s0.readReg64 .x3 = BitVec.ofNat 64 capacity)
    (hcl : alloyRlpHeapMultiLib.CodeLoaded heapMpl s0.mem) :
    let A := mallocngAddrsOfPlacement (heapAllocatorSparsePlacement heapMpl)
    SepWP (heapPC66.rebase heapPl66.base (fun _ => none)) (s0.readReg64 .lr) s0
      ((memRegion out 24 ∗ memRegion (s0.sp - 32#64) 32) ∗
        MallocngEnv J γ A tp brkStart b ivs s0 ∗
        stackFrameAt (s0.sp - 32#64) mallocngStackBytes)
      (fun sf Q =>
        sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧
        sf.readReg64 .lr = s0.readReg64 .lr ∧ MallocngProcPreserved s0 sf ∧
        ∃ data : BitVec 64, data ≠ 0#64 ∧ 16 ∣ data.toNat ∧
          data.toNat + capacity < 2^64 ∧
          MallocngCallAccounting 16 (MallocngStepBound capacity b.peakCount) s0 sf ∧
          (Q ⊢
            ((out ↦₆₄ 0#64) ∗ ((out + 8#64) ↦₆₄ data) ∗
              ((out + 16#64) ↦₆₄ BitVec.ofNat 64 capacity) ∗
              memRegion (s0.sp - 32#64) 32) ∗
            (J.Block γ data capacity ∗ memRegion data capacity) ∗
            MallocngPostEnv J γ A tp brkStart (mallocngAllocBudget true capacity b) ivs s0 sf ∗
            stackFrameAt (s0.sp - 32#64) mallocngStackBytes))
      (fun sf => ⌜TierBVectorGrowthOom heapMpl J γ tp brkStart capacity b ivs s0 sf⌝) := by
  dsimp only
  apply MultiPlacedLib.seq_codeLoaded (mid := heapMpl.base 44) hcl
  have hpref := heapVecU8_finish_to_malloc_preserved s0 out capacity hpos hcap
    hpc hrun hsp hcl hx0 hx1 hx3
  have hpref' : SepWP _ _ _ _
      (sepPost (fun sm => Steps (heapPC66.rebase heapPl66.base (fun _ => none)) s0 sm ∧
        ProofLib.NonSyscallPreserved s0 sm ∧
        sm.sp = s0.sp - 32#64 ∧ sm.readReg64 .fp = s0.sp - 32#64 ∧
        sm.readReg64 .lr = heapPl66.base + 100#64 ∧
        sm.readReg64 .x0 = BitVec.ofNat 64 capacity ∧
        sm.readReg64 .x19 = BitVec.ofNat 64 capacity ∧ sm.readReg64 .x20 = out ∧
        heapU8GrowStable s0 sm)
        (memRegion out 24 ∗ heapU8FinishSaved (s0.sp - 32#64) s0))
      (fun sf => ⌜TierBVectorGrowthOom heapMpl J γ tp brkStart capacity b ivs s0 sf⌝) :=
    SepWP.mono (heapVecU8_with_steps hpref)
      (fun _ _ _ _ hp => ⟨⟨hp.1, hp.2.1, hp.2.2.1⟩, hp.2.2.2⟩)
  refine SepWP.bind_sepPost hpref'
    (F := MallocngEnv J γ
      (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement heapMpl)) tp brkStart b ivs s0 ∗
      stackFrameAt (s0.sp - 32#64) mallocngStackBytes) (by sep_entail) ?_
  intro sm hpcm hrunm hm
  rcases hm with ⟨hsteps, hvm, hspm, hfpm, hlrm, h0m, h19m, h20m, hstablem⟩
  apply SepWP.done hpcm hrunm
  intro hclm
  have hprocm : MallocngProcPreserved s0 sm := by
    rcases hstablem with ⟨_, _, _, _, _, _, _, _, _, hp⟩
    exact hp
  have hspal : sm.spAligned = true := by
    unfold State.spAligned at *
    rw [hspm]
    bv_bits
  have hbound : (BitVec.ofNat 64 capacity).toNat = capacity := by
    simp only [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  apply MultiPlacedLib.sepWP_of_other_block_hooks (i := 66) (X := fun _ => none) (svc := appendWritableSvc) (j := 12) (by decide) rfl hclm
  have hret := heapVecU8_malloc_finish_return hAlloc γ s0 sm out
    (BitVec.ofNat 64 capacity) tp brkStart b ivs (by simpa only [hbound] using hreq)
    hpcm hrunm hspal h0m h19m h20m hlrm hstablem hclm
  have hret := heap_sepWP_oom_fact hret
    (φ := sm.mem ⊨ MallocngEnv J γ (heapEntryMallocngAddrs heapMpl)
      tp brkStart b ivs sm) (by
      intro R hm
      exact heap_satisfies_left (heap_satisfies_left (heap_satisfies_left hm)))
  refine SepWP.mono (SepWP.weaken_pre ?_ (hret)) ?_ ?_

  · rw [hspm, ← heapVecU8_env_prefix J γ _ tp brkStart b ivs s0 sm hprocm hvm.2.2.1]
    sep_entail
  · intro sf Pf hpcf hrunf hpost
    rcases hpost with ⟨hspf, hcsf, hlrf, hprocf, data, hne, halign, hwrap, haccount, hQ⟩
    refine ⟨?_, hcsf, hlrf, hprocf, data, hne, halign, ?_, ?_, ?_⟩
    · rw [hspm] at hspf
      simpa only [BitVec.sub_add_cancel] using hspf
    · simpa only [hbound] using hwrap
    · exact heapVecU8_callAccounting_prefix hprocm hvm.2.1
        (by simpa only [hbound] using haccount)
    · simpa only [hspm, hbound,
        heapVecU8_postEnv_prefix J γ _ tp brkStart
          (mallocngAllocBudget true capacity b) ivs s0 sm sf hvm.2.1] using hQ
  · intro sf R hs hm
    simp only [sepConj_assoc, satisfies_pure_sepConj, hbound] at hm ⊢
    exact ⟨⟨sm, tierBVector_prefix_steps
      (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _)
      rfl hsteps, hrunm, Or.inl ⟨hpcm, by rw [h0m, hbound]⟩, hm.2.1, ⟨ivs, hm.1, heapOom_noOrphan_of_perm ivs hvm.2.1⟩⟩, hm.2.2⟩

/-- Whole repeated-growth finish-grow routine. The old block is used exactly
once by realloc, with its initialized prefix retained on the new block and
the exact budget/no-orphan transition indexed by the original entry state. -/
theorem heapVecU8_finish_realloc [RlpHeapPlaced] {J : MallocngIface}
    (hAlloc : TierBProvedAllocator J heapMpl) (γ : GhostName)
    (s0 : State) (out oldData tp brkStart : BitVec 64) (oldCapacity capacity : Nat)
    (oldBs : List (BitVec 8)) (b : MallocngBudget) (ivs : List (BitVec 64 × Nat))
    (hold : 0 < oldCapacity) (holdb : oldCapacity < 2^64)
    (hpos : 0 < capacity) (hcap : capacity < 2^63)
    (hreq : capacity ≤ MallocngMaxAllocSize)
    (hpc : s0.pc = heapPl66.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx0 : s0.readReg64 .x0 = out)
    (hx1 : s0.readReg64 .x1 = BitVec.ofNat 64 oldCapacity)
    (hx2 : s0.readReg64 .x2 = oldData)
    (hx3 : s0.readReg64 .x3 = BitVec.ofNat 64 capacity)
    (hcl : alloyRlpHeapMultiLib.CodeLoaded heapMpl s0.mem) :
    let A := mallocngAddrsOfPlacement (heapAllocatorSparsePlacement heapMpl)
    let kept := oldBs.take capacity
    SepWP (heapPC66.rebase heapPl66.base (fun _ => none)) (s0.readReg64 .lr) s0
      ((memRegion out 24 ∗ memRegion (s0.sp - 32#64) 32) ∗
        ⌜(MallocngInitBlock J γ).pureWf oldData (oldCapacity, oldBs)⌝ ∗
        (MallocngInitBlock J γ).interp oldData (oldCapacity, oldBs) ∗
        MallocngEnv J γ A tp brkStart b ivs s0 ∗
        stackFrameAt (s0.sp - 32#64) mallocngStackBytes)
      (fun sf Q =>
        sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧
        sf.readReg64 .lr = s0.readReg64 .lr ∧ MallocngProcPreserved s0 sf ∧
        ∃ data : BitVec 64, data ≠ 0#64 ∧ 16 ∣ data.toNat ∧
          data.toNat + capacity < 2^64 ∧ kept.length ≤ capacity ∧
          MallocngCallAccounting 16
            (MallocngStepBound (capacity + MaxAlignedAllocAlign) b.peakCount) s0 sf ∧
          (Q ⊢
            ((out ↦₆₄ 0#64) ∗ ((out + 8#64) ↦₆₄ data) ∗
              ((out + 16#64) ↦₆₄ BitVec.ofNat 64 capacity) ∗
              memRegion (s0.sp - 32#64) 32) ∗
            (MallocngInitBlock J γ).interp data (capacity, kept) ∗
            MallocngPostEnv J γ A tp brkStart
              (mallocngReallocBudget true (some (oldCapacity, oldBs)) capacity b) ivs s0 sf ∗
            stackFrameAt (s0.sp - 32#64) mallocngStackBytes))
      (fun sf =>
        ⌜TierBVectorGrowthOom heapMpl J γ tp brkStart capacity b ivs s0 sf⌝) := by
  dsimp only
  apply MultiPlacedLib.seq_codeLoaded (mid := heapMpl.base 52) hcl
  have hpref := heapVecU8_finish_to_realloc_preserved s0 out oldData oldCapacity capacity
    hold holdb hpos hcap hpc hrun hsp hcl hx0 hx1 hx2 hx3
  have hpref' : SepWP _ _ _ _
      (sepPost (fun sm => Steps (heapPC66.rebase heapPl66.base (fun _ => none)) s0 sm ∧
        ProofLib.NonSyscallPreserved s0 sm ∧
        sm.sp = s0.sp - 32#64 ∧ sm.readReg64 .fp = s0.sp - 32#64 ∧
        sm.readReg64 .lr = heapPl66.base + 44#64 ∧
        sm.readReg64 .x0 = oldData ∧ sm.readReg64 .x1 = BitVec.ofNat 64 capacity ∧
        sm.readReg64 .x19 = BitVec.ofNat 64 capacity ∧ sm.readReg64 .x20 = out ∧
        heapU8GrowStable s0 sm)
        (memRegion out 24 ∗ heapU8FinishSaved (s0.sp - 32#64) s0))
      (fun sf => ⌜TierBVectorGrowthOom heapMpl J γ tp brkStart capacity b ivs s0 sf⌝) :=
    SepWP.mono (heapVecU8_with_steps hpref)
      (fun _ _ _ _ hp => ⟨⟨hp.1, hp.2.1, hp.2.2.1⟩, hp.2.2.2⟩)
  refine SepWP.bind_sepPost hpref'
    (F := ⌜(MallocngInitBlock J γ).pureWf oldData (oldCapacity, oldBs)⌝ ∗
      (MallocngInitBlock J γ).interp oldData (oldCapacity, oldBs) ∗
      MallocngEnv J γ
        (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement heapMpl)) tp brkStart b ivs s0 ∗
      stackFrameAt (s0.sp - 32#64) mallocngStackBytes)
    (by dsimp only [MallocngInitBlock]; sep_entail) ?_
  intro sm hpcm hrunm hm
  rcases hm with ⟨hsteps, hvm, hspm, hfpm, hlrm, h0m, h1m, h19m, h20m, hstablem⟩
  apply SepWP.done hpcm hrunm
  intro hclm
  have hprocm : MallocngProcPreserved s0 sm := by
    rcases hstablem with ⟨_, _, _, _, _, _, _, _, _, hp⟩
    exact hp
  have hspal : sm.spAligned = true := by
    unfold State.spAligned at *
    rw [hspm]
    bv_bits
  have hbound : (BitVec.ofNat 64 capacity).toNat = capacity := by
    simp only [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  apply MultiPlacedLib.sepWP_of_other_block_hooks (i := 66) (X := fun _ => none) (svc := appendWritableSvc) (j := 12) (by decide) rfl hclm
  have hret := heapVecU8_realloc_finish_return hAlloc γ s0 sm out oldData
    (BitVec.ofNat 64 capacity) tp brkStart oldCapacity oldBs b ivs
    (by simpa only [hbound] using hreq)
    hpcm hrunm hspal h0m h1m h19m h20m hlrm hstablem hclm
  have hret := heap_sepWP_oom_fact hret
    (φ := sm.mem ⊨ MallocngEnv J γ (heapEntryMallocngAddrs heapMpl)
      tp brkStart b ivs sm) (by
      intro R hm
      exact heap_satisfies_left (Satisfies.drop_left (Satisfies.drop_left
        (heap_satisfies_left (heap_satisfies_left hm)))))
  refine SepWP.mono (SepWP.weaken_pre ?_ (hret)) ?_ ?_

  · rw [hspm, ← heapVecU8_env_prefix J γ _ tp brkStart b ivs s0 sm hprocm hvm.2.2.1]
    dsimp only [MallocngInitBlock]
    sep_entail
  · intro sf Pf hpcf hrunf hpost
    rcases hpost with ⟨hspf, hcsf, hlrf, hprocf, data,
      hne, halign, hwrap, hkept, haccount, hQ⟩
    refine ⟨?_, hcsf, hlrf, hprocf, data, hne, halign, ?_, ?_, ?_, ?_⟩
    · rw [hspm] at hspf
      simpa only [BitVec.sub_add_cancel] using hspf
    · simpa only [hbound] using hwrap
    · simpa only [hbound] using hkept
    · exact heapVecU8_callAccounting_prefix hprocm hvm.2.1
        (by simpa only [hbound] using haccount)
    · simpa only [hspm, hbound,
        heapVecU8_postEnv_prefix J γ _ tp brkStart
          (mallocngReallocBudget true (some (oldCapacity, oldBs)) capacity b)
          ivs s0 sm sf hvm.2.1] using hQ
  · intro sf R hs hm
    simp only [sepConj_assoc, satisfies_pure_sepConj, hbound] at hm ⊢
    exact ⟨⟨sm, tierBVector_prefix_steps
      (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _)
      rfl hsteps, hrunm, Or.inr ⟨hpcm, by rw [h1m, hbound]⟩, hm.2.1, ⟨ivs, hm.1, heapOom_noOrphan_of_perm ivs hvm.2.1⟩⟩, hm.2.2⟩


theorem heapVecU64_finish_malloc [RlpHeapPlaced] {J : MallocngIface}
    (hAlloc : TierBProvedAllocator J heapMpl) (γ : GhostName)
    (s0 : State) (out tp brkStart : BitVec 64) (capacity : Nat)
    (b : MallocngBudget) (ivs : List (BitVec 64 × Nat))
    (hpos : 0 < capacity) (hcap : capacity < 2^60)
    (hreq : 8 * capacity ≤ MallocngMaxAllocSize)
    (hpc : s0.pc = heapPl8.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx0 : s0.readReg64 .x0 = out)
    (hx1 : s0.readReg64 .x1 = 0#64)
    (hx3 : s0.readReg64 .x3 = BitVec.ofNat 64 capacity)
    (hx4 : s0.readReg64 .x4 = 8#64) (hx5 : s0.readReg64 .x5 = 8#64)
    (hcl : alloyRlpHeapMultiLib.CodeLoaded heapMpl s0.mem) :
    let A := mallocngAddrsOfPlacement (heapAllocatorSparsePlacement heapMpl)
    SepWP (heapPC8.rebase heapPl8.base (fun _ => none)) (s0.readReg64 .lr) s0
      ((memRegion out 24 ∗ memRegion (s0.sp - 48#64) 48) ∗
        MallocngEnv J γ A tp brkStart b ivs s0 ∗
        stackFrameAt (s0.sp - 48#64) mallocngStackBytes)
      (fun sf Q =>
        sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧
        sf.readReg64 .lr = s0.readReg64 .lr ∧ MallocngProcPreserved s0 sf ∧
        ∃ data : BitVec 64, data ≠ 0#64 ∧ 16 ∣ data.toNat ∧
          data.toNat + 8 * capacity < 2^64 ∧
          MallocngCallAccounting 16 (MallocngStepBound (8 * capacity) b.peakCount) s0 sf ∧
          (Q ⊢
            ((out ↦₆₄ 0#64) ∗ ((out + 8#64) ↦₆₄ data) ∗
              ((out + 16#64) ↦₆₄ BitVec.ofNat 64 (8 * capacity)) ∗
              memRegion (s0.sp - 48#64) 48) ∗
            (J.Block γ data (8 * capacity) ∗ memRegion data (8 * capacity)) ∗
            MallocngPostEnv J γ A tp brkStart (mallocngAllocBudget true (8 * capacity) b) ivs s0 sf ∗
            stackFrameAt (s0.sp - 48#64) mallocngStackBytes))
      (fun sf => ⌜TierBVectorGrowthOom heapMpl J γ tp brkStart (8 * capacity) b ivs s0 sf⌝) := by
  dsimp only
  apply MultiPlacedLib.seq_codeLoaded (mid := heapMpl.base 44) hcl
  have hpref := heapVecU64_finish_to_malloc_preserved s0 out capacity hpos hcap
    hpc hrun hsp hcl hx0 hx1 hx3 hx4 hx5
  have hpref' : SepWP _ _ _ _
      (sepPost (fun sm => Steps (heapPC8.rebase heapPl8.base (fun _ => none)) s0 sm ∧
        ProofLib.NonSyscallPreserved s0 sm ∧
        sm.sp = s0.sp - 48#64 ∧ sm.readReg64 .fp = s0.sp - 48#64 ∧
        sm.readReg64 .lr = heapPl8.base + 200#64 ∧
        sm.readReg64 .x0 = BitVec.ofNat 64 (8 * capacity) ∧
        sm.readReg64 .x19 = out ∧ sm.readReg64 .x20 = BitVec.ofNat 64 (8 * capacity) ∧
        sm.readReg64 .x21 = 8#64 ∧
        heapU64FinishStable s0 sm)
        (memRegion out 24 ∗ heapU64FinishSaved (s0.sp - 48#64) s0))
      (fun sf => ⌜TierBVectorGrowthOom heapMpl J γ tp brkStart (8 * capacity) b ivs s0 sf⌝) :=
    SepWP.mono (heapVecU8_with_steps hpref)
      (fun _ _ _ _ hp => ⟨⟨hp.1, hp.2.1, hp.2.2.1⟩, hp.2.2.2⟩)
  refine SepWP.bind_sepPost hpref'
    (F := MallocngEnv J γ
      (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement heapMpl)) tp brkStart b ivs s0 ∗
      stackFrameAt (s0.sp - 48#64) mallocngStackBytes) (by sep_entail) ?_
  intro sm hpcm hrunm hm
  rcases hm with ⟨hsteps, hvm, hspm, hfpm, hlrm, h0m, h19m, h20m, h21m, hstablem⟩
  apply SepWP.done hpcm hrunm
  intro hclm
  have hprocm : MallocngProcPreserved s0 sm := by
    rcases hstablem with ⟨_, _, _, _, _, _, _, _, hp⟩
    exact hp
  have hspal : sm.spAligned = true := by
    unfold State.spAligned at *
    rw [hspm]
    bv_bits
  have hbound : (BitVec.ofNat 64 (8 * capacity)).toNat = 8 * capacity := by
    simp only [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  apply MultiPlacedLib.sepWP_of_other_block_hooks (i := 8) (X := fun _ => none) (svc := appendWritableSvc) (j := 8) (by decide) rfl hclm
  have hret := heapVecU64_malloc_finish_return hAlloc γ s0 sm out
    (BitVec.ofNat 64 (8 * capacity)) tp brkStart b ivs (by simpa only [hbound] using hreq)
    hpcm hrunm hspal h0m h19m h20m hlrm hstablem hclm
  have hret := heap_sepWP_oom_fact hret
    (φ := sm.mem ⊨ MallocngEnv J γ (heapEntryMallocngAddrs heapMpl)
      tp brkStart b ivs sm) (by
      intro R hm
      exact heap_satisfies_left (heap_satisfies_left (heap_satisfies_left hm)))
  refine SepWP.mono (SepWP.weaken_pre ?_ (hret)) ?_ ?_

  · rw [hspm, ← heapVecU8_env_prefix J γ _ tp brkStart b ivs s0 sm hprocm hvm.2.2.1]
    sep_entail
  · intro sf Pf hpcf hrunf hpost
    rcases hpost with ⟨hspf, hcsf, hlrf, hprocf, data, hne, halign, hwrap, haccount, hQ⟩
    refine ⟨?_, hcsf, hlrf, hprocf, data, hne, halign, ?_, ?_, ?_⟩
    · rw [hspm] at hspf
      simpa only [BitVec.sub_add_cancel] using hspf
    · simpa only [hbound] using hwrap
    · exact heapVecU8_callAccounting_prefix hprocm hvm.2.1
        (by simpa only [hbound] using haccount)
    · simpa only [hspm, hbound,
        heapVecU8_postEnv_prefix J γ _ tp brkStart
          (mallocngAllocBudget true (8 * capacity) b) ivs s0 sm sf hvm.2.1] using hQ
  · intro sf R hs hm
    simp only [sepConj_assoc, satisfies_pure_sepConj, hbound] at hm ⊢
    exact ⟨⟨sm, tierBVector_prefix_steps
      (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _)
      rfl hsteps, hrunm, Or.inl ⟨hpcm, by rw [h0m, hbound]⟩, hm.2.1, ⟨ivs, hm.1, heapOom_noOrphan_of_perm ivs hvm.2.1⟩⟩, hm.2.2⟩

/-- Whole repeated-growth finish-grow routine. The old block is used exactly
once by realloc, with its initialized prefix retained on the new block and
the exact budget/no-orphan transition indexed by the original entry state. -/
theorem heapVecU64_finish_realloc [RlpHeapPlaced] {J : MallocngIface}
    (hAlloc : TierBProvedAllocator J heapMpl) (γ : GhostName)
    (s0 : State) (out oldData tp brkStart : BitVec 64) (oldCapacity capacity : Nat)
    (oldBs : List (BitVec 8)) (b : MallocngBudget) (ivs : List (BitVec 64 × Nat))
    (hold : 0 < oldCapacity) (holdb : oldCapacity < 2^64)
    (hpos : 0 < capacity) (hcap : capacity < 2^60)
    (hreq : 8 * capacity ≤ MallocngMaxAllocSize)
    (hpc : s0.pc = heapPl8.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx0 : s0.readReg64 .x0 = out)
    (hx1 : s0.readReg64 .x1 = BitVec.ofNat 64 oldCapacity)
    (hx2 : s0.readReg64 .x2 = oldData)
    (hx3 : s0.readReg64 .x3 = BitVec.ofNat 64 capacity)
    (hx4 : s0.readReg64 .x4 = 8#64) (hx5 : s0.readReg64 .x5 = 8#64)
    (hcl : alloyRlpHeapMultiLib.CodeLoaded heapMpl s0.mem) :
    let A := mallocngAddrsOfPlacement (heapAllocatorSparsePlacement heapMpl)
    let kept := oldBs.take (8 * capacity)
    SepWP (heapPC8.rebase heapPl8.base (fun _ => none)) (s0.readReg64 .lr) s0
      ((memRegion out 24 ∗ memRegion (s0.sp - 48#64) 48) ∗
        ⌜(MallocngInitBlock J γ).pureWf oldData (8 * oldCapacity, oldBs)⌝ ∗
        (MallocngInitBlock J γ).interp oldData (8 * oldCapacity, oldBs) ∗
        MallocngEnv J γ A tp brkStart b ivs s0 ∗
        stackFrameAt (s0.sp - 48#64) mallocngStackBytes)
      (fun sf Q =>
        sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧
        sf.readReg64 .lr = s0.readReg64 .lr ∧ MallocngProcPreserved s0 sf ∧
        ∃ data : BitVec 64, data ≠ 0#64 ∧ 16 ∣ data.toNat ∧
          data.toNat + 8 * capacity < 2^64 ∧ kept.length ≤ 8 * capacity ∧
          MallocngCallAccounting 16
            (MallocngStepBound (8 * capacity + MaxAlignedAllocAlign) b.peakCount) s0 sf ∧
          (Q ⊢
            ((out ↦₆₄ 0#64) ∗ ((out + 8#64) ↦₆₄ data) ∗
              ((out + 16#64) ↦₆₄ BitVec.ofNat 64 (8 * capacity)) ∗
              memRegion (s0.sp - 48#64) 48) ∗
            (MallocngInitBlock J γ).interp data (8 * capacity, kept) ∗
            MallocngPostEnv J γ A tp brkStart
              (mallocngReallocBudget true (some (8 * oldCapacity, oldBs)) (8 * capacity) b) ivs s0 sf ∗
            stackFrameAt (s0.sp - 48#64) mallocngStackBytes))
      (fun sf =>
        ⌜TierBVectorGrowthOom heapMpl J γ tp brkStart (8 * capacity) b ivs s0 sf⌝) := by
  dsimp only
  apply MultiPlacedLib.seq_codeLoaded (mid := heapMpl.base 52) hcl
  have hpref := heapVecU64_finish_realloc_enter_preserved s0 out oldData oldCapacity capacity
    hold holdb hpos hcap hpc hrun hsp hx0 hx1 hx2 hx3 hx4 hx5
  have hpref' : SepWP _ _ _ _
      (sepPost (fun sm => Steps (heapPC8.rebase heapPl8.base (fun _ => none)) s0 sm ∧
        ProofLib.NonSyscallPreserved s0 sm ∧
        sm.sp = s0.sp - 48#64 ∧ sm.readReg64 .fp = s0.sp - 48#64 ∧
        sm.readReg64 .lr = heapPl8.base + 176#64 ∧
        sm.readReg64 .x0 = oldData ∧ sm.readReg64 .x1 = BitVec.ofNat 64 (8 * capacity) ∧
        sm.readReg64 .x19 = out ∧ sm.readReg64 .x20 = BitVec.ofNat 64 (8 * capacity) ∧
        sm.readReg64 .x21 = 8#64 ∧
        heapU64FinishStable s0 sm)
        (memRegion out 24 ∗ heapU64FinishSaved (s0.sp - 48#64) s0))
      (fun sf => ⌜TierBVectorGrowthOom heapMpl J γ tp brkStart (8 * capacity) b ivs s0 sf⌝) :=
    SepWP.mono (heapVecU8_with_steps hpref)
      (fun _ _ _ _ hp => ⟨⟨hp.1, hp.2.1, hp.2.2.1⟩, hp.2.2.2⟩)
  refine SepWP.bind_sepPost hpref'
    (F := ⌜(MallocngInitBlock J γ).pureWf oldData (8 * oldCapacity, oldBs)⌝ ∗
      (MallocngInitBlock J γ).interp oldData (8 * oldCapacity, oldBs) ∗
      MallocngEnv J γ
        (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement heapMpl)) tp brkStart b ivs s0 ∗
      stackFrameAt (s0.sp - 48#64) mallocngStackBytes)
    (by dsimp only [MallocngInitBlock]; sep_entail) ?_
  intro sm hpcm hrunm hm
  rcases hm with ⟨hsteps, hvm, hspm, hfpm, hlrm, h0m, h1m, h19m, h20m, h21m, hstablem⟩
  apply SepWP.done hpcm hrunm
  intro hclm
  have hprocm : MallocngProcPreserved s0 sm := by
    rcases hstablem with ⟨_, _, _, _, _, _, _, _, hp⟩
    exact hp
  have hspal : sm.spAligned = true := by
    unfold State.spAligned at *
    rw [hspm]
    bv_bits
  have hbound : (BitVec.ofNat 64 (8 * capacity)).toNat = 8 * capacity := by
    simp only [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  apply MultiPlacedLib.sepWP_of_other_block_hooks (i := 8) (X := fun _ => none) (svc := appendWritableSvc) (j := 8) (by decide) rfl hclm
  have hret := heapVecU64_realloc_finish_return hAlloc γ s0 sm out oldData
    (BitVec.ofNat 64 (8 * capacity)) tp brkStart (8 * oldCapacity) oldBs b ivs
    (by simpa only [hbound] using hreq)
    hpcm hrunm hspal h0m h1m h19m h20m hlrm hstablem hclm
  have hret := heap_sepWP_oom_fact hret
    (φ := sm.mem ⊨ MallocngEnv J γ (heapEntryMallocngAddrs heapMpl)
      tp brkStart b ivs sm) (by
      intro R hm
      exact heap_satisfies_left (Satisfies.drop_left (Satisfies.drop_left
        (heap_satisfies_left (heap_satisfies_left hm)))))
  refine SepWP.mono (SepWP.weaken_pre ?_ (hret)) ?_ ?_

  · rw [hspm, ← heapVecU8_env_prefix J γ _ tp brkStart b ivs s0 sm hprocm hvm.2.2.1]
    dsimp only [MallocngInitBlock]
    sep_entail
  · intro sf Pf hpcf hrunf hpost
    rcases hpost with ⟨hspf, hcsf, hlrf, hprocf, data,
      hne, halign, hwrap, hkept, haccount, hQ⟩
    refine ⟨?_, hcsf, hlrf, hprocf, data, hne, halign, ?_, ?_, ?_, ?_⟩
    · rw [hspm] at hspf
      simpa only [BitVec.sub_add_cancel] using hspf
    · simpa only [hbound] using hwrap
    · simpa only [hbound] using hkept
    · exact heapVecU8_callAccounting_prefix hprocm hvm.2.1
        (by simpa only [hbound] using haccount)
    · simpa only [hspm, hbound,
        heapVecU8_postEnv_prefix J γ _ tp brkStart
          (mallocngReallocBudget true (some (8 * oldCapacity, oldBs)) (8 * capacity) b)
          ivs s0 sm sf hvm.2.1] using hQ
  · intro sf R hs hm
    simp only [sepConj_assoc, satisfies_pure_sepConj, hbound] at hm ⊢
    exact ⟨⟨sm, tierBVector_prefix_steps
      (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _)
      rfl hsteps, hrunm, Or.inr ⟨hpcm, by rw [h1m, hbound]⟩, hm.2.1, ⟨ivs, hm.1, heapOom_noOrphan_of_perm ivs hvm.2.1⟩⟩, hm.2.2⟩

end CaseStudies.AlloyRlp.Proofs.TierBVectorCalls
