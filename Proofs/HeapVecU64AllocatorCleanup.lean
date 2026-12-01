module

public import CaseStudies.AlloyRlp.Proofs.HeapVecU64Cleanup
public import CaseStudies.AlloyRlp.Proofs.HeapVecU8AllocatorCleanup

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj Arm64.CType ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

theorem heapVecU64_free_call [RlpHeapPlaced] {J : MallocngIface}
    (hAlloc : AllocatorContract J heapMpl) (γ : GhostName)
    (data tp brkStart : BitVec 64) (capacity : Nat) (b : MallocngBudget)
    (ivs : List (BitVec 64 × Nat)) (s0 : State)
    (hpc : s0.pc = heapMpl.base 43) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx0 : s0.readReg64 .x0 = data)
    (hcl : alloyRlpHeapMultiLib.CodeLoaded heapMpl s0.mem) :
    let A := mallocngAddrsOfPlacement (heapAllocatorSparsePlacement heapMpl)
    SepWP (heapPC11.rebase heapPl11.base (fun _ => none)) (s0.readReg64 .lr) s0
      (⌜(MallocngFreeableBlock J γ).pureWf data capacity⌝ ∗
        (MallocngFreeableBlock J γ).interp data capacity ∗
        MallocngEnv J γ A tp brkStart b ivs s0 ∗ stackFrameAt s0.sp mallocngStackBytes)
      (fun sf Q =>
        sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧ heapU8GrowStable s0 sf ∧
        (Q ⊢ ⌜MallocngCallAccounting 0 0 s0 sf⌝ ∗
          MallocngPostEnv J γ A tp brkStart
            (mallocngFreeBudget (data == 0#64) capacity b) ivs s0 sf ∗
          stackFrameAt s0.sp mallocngStackBytes)) := by
  dsimp only
  have hcall := heapVecU8_free_cross hAlloc γ
    (heapPC11.rebase heapPl11.base (fun _ => none))
    (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _) rfl
  refine SepWP.call_subroutine_frame hcall
    (x := (data, s0.sp, capacity, tp, brkStart, b, ivs)) (F := emp)
    hpc hrun hsp rfl ?_ ?_ ?_ ?_ ?_
  · intro R hm
    simpa [MultiPlacedLib.withCodeLoaded, allocatorFreeSpec, hcl, hx0,
      sepConj_assoc] using hm
  · intro R sf hs hm
    simp [MultiPlacedLib.withCodeLoaded, allocatorFreeSpec] at hm
  · intro R code sf hs hm
    simp [MultiPlacedLib.withCodeLoaded, allocatorFreeSpec] at hm
  · intro sf hpcf hrunf hspf hcsf
    simp only [MultiPlacedLib.withCodeLoaded, allocatorFreeSpec, sepConj_emp]
    apply SepWP.pure_elim
    intro haccount
    apply SepWP.done hpcf hrunf
    exact ⟨hspf, hcsf, heapVecU8_allocator_return_stable hcsf haccount.1,
      Entails.pure_right haccount (Entails.refl _)⟩
  · intro R sf hs hm
    simp [MultiPlacedLib.withCodeLoaded, allocatorFreeSpec] at hm

/-- Actual u64 cleanup through the stock free call. The allocation is charged
in bytes while the decoder's capacity word counts eight-byte elements. -/
theorem heapVecU64_cleanup_free [RlpHeapPlaced] {J : MallocngIface}
    (hAlloc : AllocatorContract J heapMpl) (γ : GhostName)
    (s0 : State) (data tp brkStart : BitVec 64) (capacity : Nat)
    (b : MallocngBudget) (ivs : List (BitVec 64 × Nat))
    (hp : 0 < capacity) (hc : capacity < 2^64)
    (hpc : s0.pc = heapPl11.base + 268#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hcl : alloyRlpHeapMultiLib.CodeLoaded heapMpl s0.mem) :
    let A := mallocngAddrsOfPlacement (heapAllocatorSparsePlacement heapMpl)
    SepWP (heapPC11.rebase heapPl11.base (fun _ => none)) (heapPl11.base + 284#64) s0
      ((s0.sp ↦₆₄ BitVec.ofNat 64 capacity) ∗ ((s0.sp + 8#64) ↦₆₄ data) ∗
        ⌜(MallocngFreeableBlock J γ).pureWf data (8 * capacity)⌝ ∗
        (MallocngFreeableBlock J γ).interp data (8 * capacity) ∗
        MallocngEnv J γ A tp brkStart b ivs s0 ∗
        stackFrameAt s0.sp mallocngStackBytes)
      (fun sf Q =>
        sf.readReg64 .x20 = s0.readReg64 .x20 ∧ heapU64CleanupStable s0 sf ∧
        MallocngCallAccounting 0 0 s0 sf ∧
        (Q ⊢ (s0.sp ↦₆₄ BitVec.ofNat 64 capacity) ∗ ((s0.sp + 8#64) ↦₆₄ data) ∗
          MallocngPostEnv J γ A tp brkStart
            (mallocngFreeBudget (data == 0#64) (8 * capacity) b) ivs s0 sf ∗
          stackFrameAt s0.sp mallocngStackBytes)) := by
  dsimp only
  have hpref := SepWP.lift_noSyscalls
    (prog := heapPC11.rebase heapPl11.base (fun _ => none))
    (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _)
    (heapVecU64_free_request s0 data capacity hp hc hpc hrun hsp)
  have hpref' : SepWP _ _ _ _
      (sepPost (fun sm => ProofLib.NonSyscallPreserved s0 sm ∧
        sm.readReg64 .x0 = data ∧ sm.readReg64 .lr = heapPl11.base + 284#64 ∧
        sm.readReg64 .x20 = s0.readReg64 .x20 ∧ heapU64CleanupStable s0 sm)
        ((s0.sp ↦₆₄ BitVec.ofNat 64 capacity) ∗ ((s0.sp + 8#64) ↦₆₄ data))) :=
    SepWP.mono hpref (fun _ _ _ _ h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩)
  apply MultiPlacedLib.seq_codeLoaded (mid := heapMpl.base 43) hcl
  refine SepWP.bind_sepPost hpref'
    (F := ⌜(MallocngFreeableBlock J γ).pureWf data (8 * capacity)⌝ ∗
      (MallocngFreeableBlock J γ).interp data (8 * capacity) ∗
      MallocngEnv J γ (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement heapMpl))
        tp brkStart b ivs s0 ∗ stackFrameAt s0.sp mallocngStackBytes)
    (by dsimp only [MallocngFreeableBlock]; sep_entail) ?_
  intro sm hpcm hrunm hm
  rcases hm with ⟨hvm, h0m, hlrm, h20m, hstablem⟩
  rcases hstablem with ⟨hspm, h19m, h26m, h27m, h28m, hvecm, hprocm⟩
  apply SepWP.done hpcm hrunm
  intro hclm
  have hcall := heapVecU64_free_call hAlloc γ data tp brkStart (8 * capacity) b ivs sm
    hpcm hrunm (by simpa only [State.spAligned, hspm] using hsp) h0m hclm
  dsimp only at hcall
  rw [hlrm] at hcall
  refine SepWP.weaken_pre ?_ (heapVecU8_seq_frame
    (F := (s0.sp ↦₆₄ BitVec.ofNat 64 capacity) ∗ ((s0.sp + 8#64) ↦₆₄ data))
    hcall ?_)
  · rw [hspm, ← heapVecU8_env_prefix J γ _ tp brkStart b ivs s0 sm hprocm hvm.2.2.1]
    dsimp only [MallocngFreeableBlock]
    sep_entail
  · intro sf Q hpcf hrunf hf
    rcases hf with ⟨hspf, hcsf, hstablef, hQ⟩
    apply SepWP.weaken_pre (sepConj_mono_left hQ)
    simp only [sepConj_assoc]
    apply SepWP.pure_elim
    intro haccount
    apply SepWP.done hpcf hrunf
    have hprocf := haccount.1
    have hstable : heapU64CleanupStable s0 sf := by
      unfold heapU64CleanupStable CalleeSavedPreserved MallocngProcPreserved at *
      simp_all
    refine ⟨hcsf.2.1.trans h20m, hstable,
      heapVecU8_callAccounting_prefix hprocm hvm.2.1 haccount, ?_⟩
    rw [heapVecU8_postEnv_prefix J γ _ tp brkStart
      (mallocngFreeBudget (data == 0#64) (8 * capacity) b) ivs s0 sm sf hvm.2.1, hspm]
    sep_entail

/-- Complete allocated-vector cleanup through the real decoder RET. Every
error-table entry clears the HeapOut and restores the original decoder frame;
free consumes the vector and recovers its released-budget heap environment.
The allocator's normal return need not preserve LR. -/
theorem heapVecU64_cleanup_free_return [RlpHeapPlaced] {J : MallocngIface}
    (hAlloc : AllocatorContract J heapMpl) (γ : GhostName)
    (entry s0 : State) (data out tp brkStart : BitVec 64) (capacity index : Nat)
    (b : MallocngBudget) (ivs : List (BitVec 64 × Nat))
    (hp : 0 < capacity) (hc : capacity < 2^64) (hi : index < 10)
    (hpc : s0.pc = heapPl11.base + 268#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hcl : alloyRlpHeapMultiLib.CodeLoaded heapMpl s0.mem)
    (hx19 : s0.readReg64 .x19 = out)
    (hx20 : s0.readReg64 .x20 = BitVec.ofNat 64 index)
    (hx26 : s0.readReg64 .x26 = entry.readReg64 .x26)
    (hx27 : s0.readReg64 .x27 = entry.readReg64 .x27)
    (hx28 : s0.readReg64 .x28 = entry.readReg64 .x28)
    (hv : calleeSavedVRegs s0 = calleeSavedVRegs entry) :
    let A := mallocngAddrsOfPlacement (heapAllocatorSparsePlacement heapMpl)
    SepWP (heapPC11.rebase heapPl11.base (fun _ => none)) (entry.readReg64 .lr) s0
      (((s0.sp ↦₆₄ BitVec.ofNat 64 capacity) ∗ ((s0.sp + 8#64) ↦₆₄ data) ∗
        ⌜(MallocngFreeableBlock J γ).pureWf data (8 * capacity)⌝ ∗
        (MallocngFreeableBlock J γ).interp data (8 * capacity) ∗
        MallocngEnv J γ A tp brkStart b ivs s0 ∗
        stackFrameAt s0.sp mallocngStackBytes) ∗
        memRegion (s0.sp + 16#64) 48 ∗ heapU64SavedRegs s0.sp entry ∗
        memRegion out 40 ∗
        pointsToBytesRO (heapMpl.ρ heapErrorTableSym) alloyRlpHeapPlacedData1)
      (fun sf Q =>
        sf.readReg64 .x0 = BitVec.ofNat 64 (heapU8ErrorCode index) ∧
        sf.sp = s0.sp + 144#64 ∧ CalleeSavedPreserved entry sf ∧
        MallocngProcPreserved s0 sf ∧ MallocngCallAccounting 0 0 s0 sf ∧
        (Q ⊢ memRegion s0.sp 144 ∗
          pointsToBytes out ((heapRecord 0 0 { error := heapU8ErrorCode index }).map
            UInt8.toBitVec) ∗
          pointsToBytesRO (heapMpl.ρ heapErrorTableSym) alloyRlpHeapPlacedData1 ∗
          MallocngPostEnv J γ A tp brkStart
            (mallocngFreeBudget (data == 0#64) (8 * capacity) b) ivs s0 sf ∗
          stackFrameAt s0.sp mallocngStackBytes)) := by
  dsimp only
  apply MultiPlacedLib.seq_codeLoaded (mid := heapPl11.base + 284#64) hcl
  refine heapVecU8_seq_frame
    (heapVecU64_cleanup_free hAlloc γ s0 data tp brkStart capacity b ivs
      hp hc hpc hrun hsp hcl) ?_
  intro sm Q hpcm hrunm hm
  rcases hm with ⟨h20m, hstablem, haccount, hQ⟩
  rcases hstablem with ⟨hspm, h19m, h26m, h27m, h28m, hvecm, hprocm⟩
  apply SepWP.done hpcm hrunm
  intro hclm
  have htail := SepWP.lift_noSyscalls
    (prog := heapPC11.rebase heapPl11.base (fun _ => none))
    (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _)
    (heapVecU64_error_return entry sm out index hi hpcm hrunm
      (by simpa only [State.spAligned, hspm] using hsp)
      (h19m.trans hx19) (h20m.trans hx20) (h26m.trans hx26)
      (h27m.trans hx27) (h28m.trans hx28) (hvecm.trans hv))
  have htail' : SepWP _ _ _ _
      (sepPost (fun sf => ProofLib.NonSyscallPreserved sm sf ∧
        sf.readReg64 .x0 = BitVec.ofNat 64 (heapU8ErrorCode index) ∧
        sf.sp = sm.sp + 144#64 ∧ CalleeSavedPreserved entry sf ∧
        MallocngProcPreserved sm sf)
        (memRegion sm.sp 144 ∗
          pointsToBytes out ((heapRecord 0 0 { error := heapU8ErrorCode index }).map
            UInt8.toBitVec) ∗
          pointsToBytesRO (heapMpl.ρ heapErrorTableSym) alloyRlpHeapPlacedData1)) :=
    SepWP.mono htail (fun _ _ _ _ h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩)
  refine SepWP.mono (SepWP.weaken_pre ?_ (SepWP.frame_sepPost htail'
    (F := MallocngPostEnv J γ
      (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement heapMpl)) tp brkStart
      (mallocngFreeBudget (data == 0#64) (8 * capacity) b) ivs s0 sm ∗
      stackFrameAt s0.sp mallocngStackBytes))) ?_
  · apply Entails.trans (sepConj_mono_left hQ)
    rw [hspm]
    have hcells : ((s0.sp ↦₆₄ BitVec.ofNat 64 capacity) ∗
        ((s0.sp + 8#64) ↦₆₄ data)) ⊢ memRegion s0.sp 16 := by
      rw [memRegion_split s0.sp 8 8 (by decide)]
      exact sepConj_mono (pointsTo64_entails_memRegion _ _)
        (pointsTo64_entails_memRegion _ _)
    refine Entails.trans ?_ (Entails.trans
      (sepConj_mono_left (Q := memRegion (s0.sp + 16#64) 48 ∗
        heapU64SavedRegs s0.sp entry ∗ memRegion out 40 ∗
        pointsToBytesRO (heapMpl.ρ heapErrorTableSym) alloyRlpHeapPlacedData1 ∗
        MallocngPostEnv J γ
          (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement heapMpl)) tp brkStart
          (mallocngFreeBudget (data == 0#64) (8 * capacity) b) ivs s0 sm ∗
        stackFrameAt s0.sp mallocngStackBytes) hcells) ?_)
    · sep_entail
    · rw [memRegion_split s0.sp 16 48 (by decide)]
      sep_entail
  · intro sf R hpcf hrunf hf
    rcases hf with ⟨⟨hvm, h0f, hspf, hcsf, hprocf⟩, hR⟩
    have hproc : MallocngProcPreserved s0 sf := by
      unfold MallocngProcPreserved at *
      simp_all
    refine ⟨h0f, by simpa only [hspm] using hspf, hcsf, hproc,
      heapVecU8_callAccounting_resume haccount hprocf hvm.2.1, ?_⟩
    apply Entails.trans hR
    rw [hspm]
    have he := heapVecU8_postEnv_resume J γ
        (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement heapMpl)) tp brkStart
      (mallocngFreeBudget (data == 0#64) (8 * capacity) b) ivs s0 sm sf hprocf
      hvm.2.2.1 hvm.2.1
    refine Entails.trans ?_ (Entails.trans
      (sepConj_mono_right (P := memRegion s0.sp 144 ∗
        pointsToBytes out ((heapRecord 0 0 { error := heapU8ErrorCode index }).map
          UInt8.toBitVec) ∗
        pointsToBytesRO (heapMpl.ρ heapErrorTableSym) alloyRlpHeapPlacedData1)
        (sepConj_mono_left (Q := stackFrameAt s0.sp mallocngStackBytes) he)) ?_)
    all_goals sep_entail

end CaseStudies.AlloyRlp.Proofs
