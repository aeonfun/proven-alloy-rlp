module

public import CaseStudies.AlloyRlp.Proofs.DecodeAppendTightResume
import all CaseStudies.AlloyRlp.Proofs.DecodeAppendRestrictedRecheck

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj Arm64.CType ProofLib ProofLib.StdStartup VerifiedLibraries VerifiedLibraries.Mallocng
open VerifiedLibraries.Mallocng.Proofs
arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Current environment with the exact interval list retained as an index. -/
def AppendFailureEnvIvsAt (mpl : MultiPlacement) (b : MallocngBudget)
    (ivs : List (BitVec 64 × Nat)) (s : State) : Prop :=
  ∃ γ tp brkStart, s.mem ⊨ MallocngEnv mallocngIface γ
    (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (appendAllocatorHeapPlacement mpl)))
    tp brkStart b ivs s

theorem appendIvs_malloc_finish_return [RlpTierCHeapPlaced] {J : MallocngIface}
    (hAlloc : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl → appendProvedAllocator J (appendAllocatorHeapPlacement mpl)) (γ : GhostName)
    (entry s0 : State) (out req tp brkStart : BitVec 64) (b : MallocngBudget)
    (ivs : List (BitVec 64 × Nat))
    (hreq : req.toNat ≤ MallocngMaxAllocSize)
    (hpc : s0.pc = tchMpl.base 22) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx0 : s0.readReg64 .x0 = req)
    (hx19 : s0.readReg64 .x19 = out) (hx20 : s0.readReg64 .x20 = req)
    (hlr : s0.readReg64 .lr = tchPl8.base + 200#64)
    (hstable : appendFinishStable entry s0)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded tchMpl s0.mem) :
    let A := mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (appendAllocatorHeapPlacement tchMpl))
    SepWP ((tchPC8.rebase tchPl8.base (fun _ => none)).withSvc allocMallocng) (entry.readReg64 .lr) s0
      ((MallocngEnv J γ A tp brkStart b ivs s0 ∗ stackFrameAt s0.sp mallocngStackBytes) ∗
        memRegion out 24 ∗ appendFinishSaved s0.sp entry)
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
      (fun sf => ⌜AppendFailureEnvIvsAt tchMpl b ivs s0 ∧
        MallocngTightOomCond allocMallocng req.toNat b.peakCount s0 sf⌝) := by
  dsimp only
  refine append_wp_oom_entry_fact (hf := by
    intro R hp
    have he := Satisfies.of_sep_left (Satisfies.of_sep_left (Satisfies.of_sep_left hp))
    have hJ := hAlloc tchMpl RlpTierCHeapPlaced.placeable
    change J = mallocngIface at hJ
    exact ⟨γ, tp, brkStart, by simpa only [hJ] using he⟩) ?_
  apply MultiPlacedLib.seq_codeLoaded (mid := s0.readReg64 .lr) hcl
  have hcall := appendTight_subroutine_in_context ((tchPC8.rebase tchPl8.base (fun _ => none)).withSvc allocMallocng)
    (by intro pc; rw [Program.withSvc_externAt?]; exact appendGrow8_noHooks pc) rfl (appendTight_malloc_ok hAlloc γ)
  refine SepWP.call_subroutine_frame hcall
    (x := (req, s0.sp, tp, brkStart, b, ivs))
    (F := memRegion out 24 ∗ appendFinishSaved s0.sp entry)
    hpc hrun hsp rfl ?_ ?_ ?_ ?_ ?_
  · intro R hm
    simpa [MultiPlacedLib.withCodeLoaded, appendTightMallocSpec, hcl, hx0,
      Arm64.CType.SizeT, Arm64.CType.SemType.valWf, sepConj_assoc] using hm
  · intro R sf hs hm
    simp [MultiPlacedLib.withCodeLoaded, appendTightMallocSpec] at hm
  · intro R code sf hs hm
    simp [MultiPlacedLib.withCodeLoaded, appendTightMallocSpec] at hm
  · intro sm hpcm hrunm hspm hcsm
    simp only [MultiPlacedLib.withCodeLoaded]
    rw [appendTight_malloc_post _ _ _ _ _ _ _ _ _ _ _ _ _ hreq]
    simp only [sepConj_assoc]
    apply SepWP.pure_elim
    rintro ⟨⟨hne, halign, hwrap⟩, haccount⟩
    apply SepWP.done hpcm hrunm
    intro hclm
    have hstablem := appendFinishStable_trans hstable
      (appendFinishStable_of_calleeSaved hcsm haccount.1)
    have hspal : sm.spAligned = true := by simpa only [State.spAligned, hspm] using hsp
    have h19 : sm.readReg64 .x19 = out := hcsm.1.trans hx19
    have h20 : sm.readReg64 .x20 = BitVec.ofNat 64 req.toNat := by
      simpa using hcsm.2.1.trans hx20
    have hepi := AppendRestrictedRechecked.CaseStudies.AlloyRlp.Proofs.append_segment_preserved (prog := ((tchPC8.rebase tchPl8.base (fun _ => none)).withSvc allocMallocng)) (by intro pc; rw [Program.withSvc_externAt?]; exact appendGrow8_noHooks pc) rfl
      (append_finish_allocator_return_pure false entry sm out (sm.readReg64 .x0)
        req.toNat hne (hpcm.trans hlr) hrunm hspal rfl h19 h20 hstablem)
    have hepi' : SepWP _ _ _ _
        (sepPost (fun sf => ProofLib.NonSyscallPreserved sm sf ∧
          sf.sp = sm.sp + 48#64 ∧ CalleeSavedPreserved entry sf ∧
          sf.readReg64 .lr = entry.readReg64 .lr ∧ MallocngProcPreserved entry sf)
          ((out ↦₆₄ 0#64) ∗ ((out + 8#64) ↦₆₄ sm.readReg64 .x0) ∗
            ((out + 16#64) ↦₆₄ BitVec.ofNat 64 req.toNat) ∗ memRegion sm.sp 48)) :=
      hepi
    refine SepWP.mono (SepWP.weaken_pre ?_
      (SepWP.frame_sepPost hepi'
        (F := (J.Block γ (sm.readReg64 .x0) req.toNat ∗
          memRegion (sm.readReg64 .x0) req.toNat) ∗
          MallocngPostEnv J γ
            (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (appendAllocatorHeapPlacement tchMpl)))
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
      simp only [hspm, BitVec.ofNat_toNat, BitVec.setWidth_eq] at hQ
      have henv := heapVecU8_postEnv_resume J γ
        (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (appendAllocatorHeapPlacement tchMpl)))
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
    exact Satisfies.drop_mid (F := memRegion out 24 ∗ appendFinishSaved s0.sp entry)
      (by simpa [MultiPlacedLib.withCodeLoaded, appendTightMallocSpec, hreq,
        sepConj_assoc] using hm)


/-- Realloc consumes the old allocation once and returns its preserved
initialized prefix through the same actual finish-grow success tail. -/
theorem appendIvs_realloc_finish_return [RlpTierCHeapPlaced] {J : MallocngIface}
    (hAlloc : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl → appendProvedAllocator J (appendAllocatorHeapPlacement mpl)) (γ : GhostName)
    (entry s0 : State) (out oldData req tp brkStart : BitVec 64)
    (capacity : Nat) (oldBs : List (BitVec 8)) (b : MallocngBudget)
    (ivs : List (BitVec 64 × Nat))
    (hreq : req.toNat ≤ MallocngMaxAllocSize)
    (hpc : s0.pc = tchMpl.base 30) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx0 : s0.readReg64 .x0 = oldData)
    (hx1 : s0.readReg64 .x1 = req)
    (hx19 : s0.readReg64 .x19 = out) (hx20 : s0.readReg64 .x20 = req)
    (hlr : s0.readReg64 .lr = tchPl8.base + 176#64)
    (hstable : appendFinishStable entry s0)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded tchMpl s0.mem) :
    let A := mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (appendAllocatorHeapPlacement tchMpl))
    let kept := oldBs.take req.toNat
    SepWP ((tchPC8.rebase tchPl8.base (fun _ => none)).withSvc allocMallocng) (entry.readReg64 .lr) s0
      ((⌜(MallocngInitBlock J γ).pureWf oldData (capacity, oldBs)⌝ ∗
        (MallocngInitBlock J γ).interp oldData (capacity, oldBs) ∗
        MallocngEnv J γ A tp brkStart b ivs s0 ∗ stackFrameAt s0.sp mallocngStackBytes) ∗
        memRegion out 24 ∗ appendFinishSaved s0.sp entry)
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
        ⌜AppendFailureEnvIvsAt tchMpl b ivs s0 ∧
          MallocngTightOomCond allocMallocng req.toNat b.peakCount s0 sf⌝) := by
  dsimp only
  refine append_wp_oom_entry_fact (hf := by
    intro R hp
    have he := Satisfies.of_sep_left (Satisfies.of_sep_right (Satisfies.of_sep_right (Satisfies.of_sep_left (Satisfies.of_sep_left hp))))
    have hJ := hAlloc tchMpl RlpTierCHeapPlaced.placeable
    change J = mallocngIface at hJ
    exact ⟨γ, tp, brkStart, by simpa only [hJ] using he⟩) ?_
  apply MultiPlacedLib.seq_codeLoaded (mid := s0.readReg64 .lr) hcl
  have hcall := appendTight_subroutine_in_context ((tchPC8.rebase tchPl8.base (fun _ => none)).withSvc allocMallocng)
    (by intro pc; rw [Program.withSvc_externAt?]; exact appendGrow8_noHooks pc) rfl (appendTight_realloc_ok hAlloc γ)
  refine SepWP.call_subroutine_frame hcall
    (x := (oldData, req, s0.sp, some (capacity, oldBs), tp, brkStart, b, ivs))
    (F := memRegion out 24 ∗ appendFinishSaved s0.sp entry)
    hpc hrun hsp rfl ?_ ?_ ?_ ?_ ?_
  · intro R hm
    simpa [MultiPlacedLib.withCodeLoaded, appendTightReallocSpec, hcl, hx0, hx1,
      Arm64.CType.SizeT, Arm64.CType.SemType.valWf,
      Arm64.CType.OptOwn, Arm64.CType.CondOwn, sepConj_assoc] using hm
  · intro R sf hs hm
    simp [MultiPlacedLib.withCodeLoaded, appendTightReallocSpec] at hm
  · intro R code sf hs hm
    simp [MultiPlacedLib.withCodeLoaded, appendTightReallocSpec] at hm
  · intro sm hpcm hrunm hspm hcsm
    simp only [MultiPlacedLib.withCodeLoaded]
    rw [appendTight_realloc_post _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hreq]
    simp only [sepConj_assoc, Option.map_some, Option.getD_some]
    apply SepWP.pure_elim
    rintro ⟨⟨hne, halign, hwrap, hkept⟩, haccount⟩
    apply SepWP.done hpcm hrunm
    intro hclm
    have hstablem := appendFinishStable_trans hstable
      (appendFinishStable_of_calleeSaved hcsm haccount.1)
    have hspal : sm.spAligned = true := by simpa only [State.spAligned, hspm] using hsp
    have h19 : sm.readReg64 .x19 = out := hcsm.1.trans hx19
    have h20 : sm.readReg64 .x20 = BitVec.ofNat 64 req.toNat := by
      simpa using hcsm.2.1.trans hx20
    have hepi := AppendRestrictedRechecked.CaseStudies.AlloyRlp.Proofs.append_segment_preserved (prog := ((tchPC8.rebase tchPl8.base (fun _ => none)).withSvc allocMallocng)) (by intro pc; rw [Program.withSvc_externAt?]; exact appendGrow8_noHooks pc) rfl
      (append_finish_allocator_return_pure true entry sm out (sm.readReg64 .x0)
        req.toNat hne (hpcm.trans hlr) hrunm hspal rfl h19 h20 hstablem)
    have hepi' : SepWP _ _ _ _
        (sepPost (fun sf => ProofLib.NonSyscallPreserved sm sf ∧
          sf.sp = sm.sp + 48#64 ∧ CalleeSavedPreserved entry sf ∧
          sf.readReg64 .lr = entry.readReg64 .lr ∧ MallocngProcPreserved entry sf)
          ((out ↦₆₄ 0#64) ∗ ((out + 8#64) ↦₆₄ sm.readReg64 .x0) ∗
            ((out + 16#64) ↦₆₄ BitVec.ofNat 64 req.toNat) ∗ memRegion sm.sp 48)) :=
      hepi
    refine SepWP.mono (SepWP.weaken_pre ?_
      (SepWP.frame_sepPost hepi'
        (F := (MallocngInitBlock J γ).interp (sm.readReg64 .x0)
          (req.toNat, oldBs.take req.toNat) ∗
          MallocngPostEnv J γ
            (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (appendAllocatorHeapPlacement tchMpl)))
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
      simp only [hspm, BitVec.ofNat_toNat, BitVec.setWidth_eq] at hQ
      have henv := heapVecU8_postEnv_resume J γ
        (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (appendAllocatorHeapPlacement tchMpl)))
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
    exact Satisfies.drop_mid (F := memRegion out 24 ∗ appendFinishSaved s0.sp entry)
      (by simpa [MultiPlacedLib.withCodeLoaded, appendTightReallocSpec, hreq,
        sepConj_assoc] using hm)


end CaseStudies.AlloyRlp.Proofs
