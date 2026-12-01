module

public import CaseStudies.AlloyRlp.Proofs.TierCVecU64WrapperErrorFree
public import CaseStudies.AlloyRlp.Proofs.HeapVecU8LoopCleanup
public import CaseStudies.AlloyRlp.Proofs.TierCVecU64AppendLoopModel

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Actual wrapper frame after decode_append returns an error. -/
def tierCU64WrapperErrorFrame (sp : BitVec 64) (entry : State)
    (data : BitVec 64) (capacity index : Nat) : SepProp :=
  memRegion sp 16 ∗ ((sp + 16#64) ↦₆₄ BitVec.ofNat 64 capacity) ∗
    ((sp + 24#64) ↦₆₄ data) ∗ memRegion (sp + 32#64) 8 ∗
    ((sp + 40#64) ↦₆₄ BitVec.ofNat 64 index) ∗ memRegion (sp + 48#64) 16 ∗
    tierCU64WrapperSaved sp entry

def tierCU64WrapperCleanupBudget (capacity : Nat) (b : MallocngBudget) : MallocngBudget :=
  if capacity = 0 then b else mallocngFreeBudget false (8 * capacity) b

/-- Complete actual wrapper error continuation, including the zero-capacity
skip or capacity-sized stock free, all table reads/stores and full ABI RET.
The initialized allocation and every spare byte are consumed exactly once. -/
theorem tierCVecU64_wrapper_error_cleanup [RlpTierCHeapPlaced] {J : MallocngIface}
    (hAlloc : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl → AllocatorContract J (tierCAllocatorPlacement mpl)) (γ : GhostName) (entry s0 : State)
    (data out tp brkStart : BitVec 64) (capacity index : Nat) (bs : List (BitVec 8))
    (b : MallocngBudget) (ivs : List (BitVec 64 × Nat))
    (hi : index < 10) (hcap : capacity < 2^64)
    (hwf : capacity ≠ 0 → (MallocngInitBlock J γ).pureWf data (8 * capacity, bs))
    (hpc : s0.pc = nestedPl12.base + 60#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hfp : s0.readReg64 .fp = s0.sp + 64#64)
    (hx19 : s0.readReg64 .x19 = out) (hstable : heapU64FinishStable entry s0)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem) :
    let A := mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
    SepWP (nestedPC12.rebase nestedPl12.base (fun _ => none)) (entry.readReg64 .lr) s0
      (tierCU64WrapperErrorFrame s0.sp entry data capacity index ∗
        tierCU64GrowOld J γ data capacity bs ∗ memRegion out 40 ∗
        pointsToBytesRO (nestedMpl.ρ tierCU64ErrorTableSym) alloyRlpTierCHeapPlacedData4 ∗
        MallocngEnv J γ A tp brkStart b ivs s0 ∗ stackFrameAt s0.sp mallocngStackBytes)
      (fun sf Q => sf.readReg64 .x0 = BitVec.ofNat 64 (heapU8ErrorCode index) ∧
        sf.sp = s0.sp + 112#64 ∧ CalleeSavedPreserved entry sf ∧ MallocngProcPreserved s0 sf ∧
        (Q ⊢ memRegion s0.sp 112 ∗ pointsToBytes out
          ((heapRecord 0 0 { error := heapU8ErrorCode index }).map UInt8.toBitVec) ∗
          pointsToBytesRO (nestedMpl.ρ tierCU64ErrorTableSym) alloyRlpTierCHeapPlacedData4 ∗
          MallocngPostEnv J γ A tp brkStart (tierCU64WrapperCleanupBudget capacity b) ivs s0 sf ∗
          stackFrameAt s0.sp mallocngStackBytes)) := by
  dsimp only
  have hd := SepWP.lift_noSyscalls
    (prog := nestedPC12.rebase nestedPl12.base (fun _ => none))
    (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _)
    (pure_tierCVecU64_wrapper_error_dispatch s0 data capacity index hi hcap hpc hrun hsp hfp)
  have hd' : SepWP _ _ _ _
      (sepPost (fun sf => ProofLib.NonSyscallPreserved s0 sf ∧ sf.sp = s0.sp ∧
        sf.readReg64 .x21 = BitVec.ofNat 64 index ∧ sf.readReg64 .x19 = s0.readReg64 .x19 ∧
        heapU64FinishStable s0 sf ∧
        (capacity ≠ 0 → sf.readReg64 .x0 = data ∧ sf.readReg64 .lr = nestedPl12.base + 88#64))
        (((s0.sp + 16#64) ↦₆₄ BitVec.ofNat 64 capacity) ∗ ((s0.sp + 24#64) ↦₆₄ data) ∗
          ((s0.sp + 40#64) ↦₆₄ BitVec.ofNat 64 index))) :=
    SepWP.mono hd (fun _ _ _ _ hp => ⟨⟨hp.1, hp.2.1⟩, hp.2.2⟩)
  apply MultiPlacedLib.seq_codeLoaded
    (mid := if capacity = 0 then nestedPl12.base + 152#64 else nestedMpl.base 21) hcl
  refine SepWP.bind_sepPost hd'
    (F := memRegion s0.sp 16 ∗ memRegion (s0.sp + 32#64) 8 ∗ memRegion (s0.sp + 48#64) 16 ∗
      tierCU64WrapperSaved s0.sp entry ∗ tierCU64GrowOld J γ data capacity bs ∗ memRegion out 40 ∗
      pointsToBytesRO (nestedMpl.ρ tierCU64ErrorTableSym) alloyRlpTierCHeapPlacedData4 ∗
      MallocngEnv J γ (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement
        (tierCAllocatorPlacement nestedMpl))) tp brkStart b ivs s0 ∗ stackFrameAt s0.sp mallocngStackBytes)
    (by unfold tierCU64WrapperErrorFrame; sep_entail) ?_
  intro sm hpcm hrunm hm
  rcases hm with ⟨hvm, hspm, h21m, h19m, hstablem, hcallm⟩
  have hprocm : MallocngProcPreserved s0 sm := hstablem.2.2.2.2.2.2.2.2
  have hstable' : heapU64FinishStable entry sm := by
    unfold heapU64FinishStable MallocngProcPreserved at *; simp_all
  apply SepWP.done hpcm hrunm
  intro hclm
  have hframe : (((s0.sp + 16#64) ↦₆₄ BitVec.ofNat 64 capacity) ∗
      ((s0.sp + 24#64) ↦₆₄ data) ∗ ((s0.sp + 40#64) ↦₆₄ BitVec.ofNat 64 index)) ∗
      (memRegion s0.sp 16 ∗ memRegion (s0.sp + 32#64) 8 ∗ memRegion (s0.sp + 48#64) 16) ⊢
      memRegion s0.sp 64 := by
    apply Entails.trans (sepConj_mono_left (sepConj_mono (pointsTo64_entails_memRegion _ _)
      (sepConj_mono (pointsTo64_entails_memRegion _ _) (pointsTo64_entails_memRegion _ _))))
    rw [memRegion_split s0.sp 16 48 (by decide), memRegion_split (s0.sp + 16#64) 8 40 (by decide),
      memRegion_split (s0.sp + 16#64 + 8#64) 8 32 (by decide),
      memRegion_split (s0.sp + 16#64 + 8#64 + 8#64) 8 24 (by decide),
      memRegion_split (s0.sp + 16#64 + 8#64 + 8#64 + 8#64) 8 16 (by decide)]
    sep_entail
  by_cases hz : capacity = 0
  · simp only [hz, ↓reduceIte] at hpcm
    have ht := SepWP.lift_noSyscalls
      (prog := nestedPC12.rebase nestedPl12.base (fun _ => none))
      (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _)
      (pure_tierCVecU64_wrapper_error_return entry sm out index hi hpcm hrunm
        (by simpa only [State.spAligned, hspm] using hsp) (h19m.trans hx19) h21m hstable')
    have ht' : SepWP _ _ _ _
        (sepPost (fun sf => ProofLib.NonSyscallPreserved sm sf ∧
          sf.readReg64 .x0 = BitVec.ofNat 64 (heapU8ErrorCode index) ∧
          sf.sp = sm.sp + 112#64 ∧ CalleeSavedPreserved entry sf ∧ MallocngProcPreserved sm sf)
          (memRegion sm.sp 112 ∗ pointsToBytes out
            ((heapRecord 0 0 { error := heapU8ErrorCode index }).map UInt8.toBitVec) ∗
            pointsToBytesRO (nestedMpl.ρ tierCU64ErrorTableSym) alloyRlpTierCHeapPlacedData4)) :=
      SepWP.mono ht (fun _ _ _ _ hp => ⟨⟨hp.1, hp.2.1⟩, hp.2.2⟩)
    refine SepWP.mono (SepWP.weaken_pre ?_ (SepWP.frame_sepPost ht'
      (F := MallocngEnv J γ (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement
        (tierCAllocatorPlacement nestedMpl))) tp brkStart b ivs s0 ∗ stackFrameAt s0.sp mallocngStackBytes))) ?_
    · simp only [tierCU64GrowOld, hz, ↓reduceIte]
      rw [hspm]
      refine Entails.trans ?_ (sepConj_mono_left (sepConj_mono_left hframe))
      sep_entail
    · intro sf R hpcf hrunf hf
      rcases hf with ⟨⟨hvmf, h0f, hspf, hcsf, hprocf⟩, hR⟩
      have hproc : MallocngProcPreserved s0 sf := by unfold MallocngProcPreserved at *; simp_all
      refine ⟨h0f, by simpa only [hspm] using hspf, hcsf, hproc, Entails.trans hR ?_⟩
      have he := heapVecU8_env_to_post J γ
        (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl)))
        tp brkStart b ivs s0 sf hproc
        (by rw [hvmf.2.2.1, hvm.2.2.1]) (hvmf.2.1.trans hvm.2.1)
      rw [hspm]
      simp only [tierCU64WrapperCleanupBudget, hz, ↓reduceIte]
      exact Entails.trans (sepConj_mono_right (sepConj_mono_left he)) (by sep_entail)
  · simp only [hz, ↓reduceIte] at hpcm
    have hdata : data ≠ 0#64 := (hwf hz).1
    have hd0 : (data == 0#64) = false := by simp_all
    have hfreewf : (MallocngFreeableBlock J γ).pureWf data (8 * capacity) := by
      simp only [MallocngFreeableBlock, hdata, ↓reduceIte]
      exact ⟨(hwf hz).2.1, (hwf hz).2.2.1⟩
    have ht := tierCVecU64_wrapper_error_free_return hAlloc γ entry sm data out tp brkStart capacity index b ivs hi
      hpcm hrunm (by simpa only [State.spAligned, hspm] using hsp)
      (hcallm hz).1 (hcallm hz).2 (h19m.trans hx19) h21m hstable' hclm
    dsimp only at ht
    refine SepWP.mono (SepWP.weaken_pre ?_ ht) ?_
    · rw [hspm, ← heapVecU8_env_prefix J γ _ tp brkStart b ivs s0 sm hprocm hvm.2.2.1]
      simp only [tierCU64GrowOld, hz, ↓reduceIte]
      rw [pure_sepConj_of_true (hwf hz)]
      have hf := sepConj_mono (heapU8_init_freeable J γ data (8 * capacity) bs (hwf hz)) hframe
      refine Entails.trans (Q :=
        ((MallocngInitBlock J γ).interp data (8 * capacity, bs) ∗
          ((((s0.sp + 16#64) ↦₆₄ BitVec.ofNat 64 capacity) ∗
            ((s0.sp + 24#64) ↦₆₄ data) ∗ ((s0.sp + 40#64) ↦₆₄ BitVec.ofNat 64 index)) ∗
            (memRegion s0.sp 16 ∗ memRegion (s0.sp + 32#64) 8 ∗ memRegion (s0.sp + 48#64) 16))) ∗
          tierCU64WrapperSaved s0.sp entry ∗ memRegion out 40 ∗
          pointsToBytesRO (nestedMpl.ρ tierCU64ErrorTableSym) alloyRlpTierCHeapPlacedData4 ∗
          MallocngEnv J γ (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement
            (tierCAllocatorPlacement nestedMpl))) tp brkStart b ivs s0 ∗ stackFrameAt s0.sp mallocngStackBytes)
        (by dsimp only [MallocngInitBlock]; sep_entail) ?_
      apply Entails.trans (sepConj_mono_left hf)
      simp only [MallocngFreeableBlock, hdata, ↓reduceIte] at hfreewf ⊢
      apply Entails.trans (Entails.pure_right hfreewf (Entails.refl _))
      sep_entail
    · intro sf R hpcf hrunf hf
      rcases hf with ⟨h0f, hspf, hcsf, hprocf, _, hR⟩
      have hproc : MallocngProcPreserved s0 sf := by unfold MallocngProcPreserved at *; simp_all
      refine ⟨h0f, by simpa only [hspm] using hspf, hcsf, hproc, Entails.trans hR ?_⟩
      rw [hspm, heapVecU8_postEnv_prefix J γ _ tp brkStart
        (mallocngFreeBudget (data == 0#64) (8 * capacity) b) ivs s0 sm sf hvm.2.1]
      simp only [tierCU64WrapperCleanupBudget, hz, hd0, ↓reduceIte]
      exact Entails.refl _

end CaseStudies.AlloyRlp.Proofs
