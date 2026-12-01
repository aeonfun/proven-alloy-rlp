module

public import CaseStudies.AlloyRlp.Proofs.NestedChildErrorRequest

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Forget only scratch values after error cleanup, recovering the complete
actual child frame while preserving the separately owned Rust error result. -/
theorem nestedChild_error_frame (sp data : BitVec 64) (capacity : Nat)
    (scratch : List (BitVec 8)) (hs : scratch.length = 15) :
    (sp ↦₆₄ BitVec.ofNat 64 capacity) ∗ ((sp + 8#64) ↦₆₄ data) ∗
      memRegion (sp + 16#64) 24 ∗ pointsToBytes (sp + 40#64) scratch ∗
      memRegion (sp + 55#64) 25 ∗ memRegion (sp + 80#64) 48 ⊢ memRegion sp 128 := by
  rw [memRegion_split sp 8 120 (by decide),
    memRegion_split (sp + 8#64) 8 112 (by decide),
    show sp + 8#64 + 8#64 = sp + 16#64 by bv_arith,
    memRegion_split (sp + 16#64) 24 88 (by decide),
    show sp + 16#64 + 24#64 = sp + 40#64 by bv_arith,
    memRegion_split (sp + 40#64) 15 73 (by decide),
    show sp + 40#64 + 15#64 = sp + 55#64 by bv_arith,
    memRegion_split (sp + 55#64) 25 48 (by decide),
    show sp + 55#64 + 25#64 = sp + 80#64 by bv_arith]
  try simp only [sepConj_assoc]
  repeat' first
    | exact Entails.refl _
    | exact pointsTo64_entails_memRegion _ _
    | apply sepConj_mono
  simpa only [hs] using pointsToBytes_entails_memRegion (sp + 40#64) scratch

/-- Actual allocated-child error from Result construction through stock free
and RET, with the complete frame, exact released budget and no-orphan heap.
The owned partially initialized allocation is consumed; no allocator success
premise or extra outcome is introduced. -/
theorem nestedChild_allocated_error_return [RlpTierCHeapPlaced] {J : MallocngIface}
    (hAlloc : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl → AllocatorContract J (tierCAllocatorPlacement mpl)) (γ : GhostName)
    (entry s0 : State) (out data code tp brkStart : BitVec 64) (capacity : Nat)
    (scratch : List (BitVec 8)) (hs : scratch.length = 15)
    (b : MallocngBudget) (ivs : List (BitVec 64 × Nat))
    (hc : 0 < capacity) (hb : capacity < 2^64)
    (hpc : s0.pc = nestedChildPl10.base + 740#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx0 : s0.readReg64 .x0 = out)
    (hx19 : s0.readReg64 .x19 = code)
    (hx23 : s0.readReg64 .x23 = entry.readReg64 .x23)
    (hx24 : s0.readReg64 .x24 = entry.readReg64 .x24)
    (hx25 : s0.readReg64 .x25 = entry.readReg64 .x25)
    (hx26 : s0.readReg64 .x26 = entry.readReg64 .x26)
    (hx27 : s0.readReg64 .x27 = entry.readReg64 .x27)
    (hx28 : s0.readReg64 .x28 = entry.readReg64 .x28)
    (hv : calleeSavedVRegs s0 = calleeSavedVRegs entry)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem) :
    let A := mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
    SepWP (nestedChildPC10.rebase nestedChildPl10.base (fun _ => none)) (entry.readReg64 .lr) s0
      (((s0.sp ↦₆₄ BitVec.ofNat 64 capacity) ∗ ((s0.sp + 8#64) ↦₆₄ data) ∗
        pointsToBytes (s0.sp + 40#64) scratch ∗ memRegion out 32) ∗
        ⌜(MallocngFreeableBlock J γ).pureWf data capacity⌝ ∗
        (MallocngFreeableBlock J γ).interp data capacity ∗
        MallocngEnv J γ A tp brkStart b ivs s0 ∗ stackFrameAt s0.sp mallocngStackBytes ∗
        memRegion (s0.sp + 16#64) 24 ∗ memRegion (s0.sp + 55#64) 25 ∗ nestedChildSaved s0.sp entry)
      (fun sf Q => sf.sp = s0.sp + 128#64 ∧ CalleeSavedPreserved entry sf ∧
        MallocngProcPreserved s0 sf ∧ MallocngCallAccounting 0 0 s0 sf ∧
        (Q ⊢ memRegion s0.sp 128 ∗ nestedChildErr out code ∗
          MallocngPostEnv J γ A tp brkStart (mallocngFreeBudget (data == 0#64) capacity b) ivs s0 sf ∗
          stackFrameAt s0.sp mallocngStackBytes)) := by
  dsimp only
  have hp := SepWP.lift_noSyscalls
    (prog := nestedChildPC10.rebase nestedChildPl10.base (fun _ => none))
    (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _)
    (pure_nestedChild_error_free_request s0 out data code capacity scratch hc hb hs hpc hrun hsp hx0 hx19)
  have hp' : SepWP _ _ _ _
      (sepPost (fun sm => ProofLib.NonSyscallPreserved s0 sm ∧ sm.readReg64 .x0 = data ∧
        sm.readReg64 .lr = nestedChildPl10.base + 784#64 ∧ nestedChildCleanupStable s0 sm)
        ((s0.sp ↦₆₄ BitVec.ofNat 64 capacity) ∗ ((s0.sp + 8#64) ↦₆₄ data) ∗
          pointsToBytes (s0.sp + 40#64) scratch ∗ nestedChildErr out code)) :=
    SepWP.mono hp (fun _ _ _ _ ht => ⟨⟨ht.1, ht.2.1⟩, ht.2.2⟩)
  apply MultiPlacedLib.seq_codeLoaded (mid := nestedMpl.base 21) hcl
  refine SepWP.bind_sepPost hp'
    (F := ⌜(MallocngFreeableBlock J γ).pureWf data capacity⌝ ∗
      (MallocngFreeableBlock J γ).interp data capacity ∗
      MallocngEnv J γ (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement
        (tierCAllocatorPlacement nestedMpl))) tp brkStart b ivs s0 ∗
      stackFrameAt s0.sp mallocngStackBytes ∗ memRegion (s0.sp + 16#64) 24 ∗
      memRegion (s0.sp + 55#64) 25 ∗ nestedChildSaved s0.sp entry) (by dsimp only [MallocngFreeableBlock]; sep_entail) ?_
  intro sm hpcm hrunm hm
  rcases hm with ⟨hvm, h0m, hlrm, hstablem⟩
  rcases hstablem with ⟨hspm, hfpm, h21m, h22m, h23m, h24m, h25m, h26m, h27m, h28m, hvecm, hprocm⟩
  apply SepWP.done hpcm hrunm
  intro hclm
  have hf := nestedChild_stock_free_return hAlloc γ entry sm data tp brkStart capacity b ivs
    hpcm hrunm (by simpa only [State.spAligned, hspm] using hsp) h0m hlrm
    (h23m.trans hx23) (h24m.trans hx24) (h25m.trans hx25) (h26m.trans hx26)
    (h27m.trans hx27) (h28m.trans hx28) (hvecm.trans hv) hclm
  dsimp only at hf
  let frame := (s0.sp ↦₆₄ BitVec.ofNat 64 capacity) ∗ ((s0.sp + 8#64) ↦₆₄ data) ∗
    memRegion (s0.sp + 16#64) 24 ∗ pointsToBytes (s0.sp + 40#64) scratch ∗
    memRegion (s0.sp + 55#64) 25 ∗ nestedChildErr out code
  refine SepWP.weaken_pre ?_ (heapVecU8_seq_frame (F := frame) hf ?_)
  · rw [← heapVecU8_env_prefix J γ _ tp brkStart b ivs s0 sm hprocm hvm.2.2.1, hspm]
    simp only [frame]
    sep_entail
  · intro sf R hpcf hrunf hfree
    apply SepWP.done hpcf hrunf
    rcases hfree with ⟨hspf, hcsf, hprocf, haccount, hR⟩
    have hproc : MallocngProcPreserved s0 sf := by unfold MallocngProcPreserved at *; simp_all
    refine ⟨by simpa only [hspm] using hspf, hcsf, hproc,
      heapVecU8_callAccounting_prefix hprocm hvm.2.1 haccount, ?_⟩
    apply Entails.trans (sepConj_mono_left hR)
    rw [heapVecU8_postEnv_prefix J γ _ tp brkStart
      (mallocngFreeBudget (data == 0#64) capacity b) ivs s0 sm sf hvm.2.1, hspm]
    apply Entails.trans (Q := ((s0.sp ↦₆₄ BitVec.ofNat 64 capacity) ∗
      ((s0.sp + 8#64) ↦₆₄ data) ∗ memRegion (s0.sp + 16#64) 24 ∗
      pointsToBytes (s0.sp + 40#64) scratch ∗ memRegion (s0.sp + 55#64) 25 ∗
      memRegion (s0.sp + 80#64) 48) ∗ nestedChildErr out code ∗
      MallocngPostEnv J γ (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement
        (tierCAllocatorPlacement nestedMpl))) tp brkStart
        (mallocngFreeBudget (data == 0#64) capacity b) ivs s0 sf ∗
      stackFrameAt s0.sp mallocngStackBytes) (by simp only [frame]; sep_entail)
      (sepConj_mono_left (nestedChild_error_frame s0.sp data capacity scratch hs))

end CaseStudies.AlloyRlp.Proofs
