module

public import CaseStudies.AlloyRlp.Proofs.HeapVecU8AllocatorCleanup

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj Arm64.CType ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Every malformed later child, including the slow decoder's errors, runs
through actual free and RET. The partially initialized vector and its spare
bytes are consumed, the original input is preserved, the output is cleared,
and all decoder/allocator scratch and the released-budget environment return.
The statement retains the sparse nominal base and does not assert the final
arbitrary-interface export bridge. -/
theorem heapVecU8_item_error_free_return [RlpHeapPlaced] {J : MallocngIface}
    (hAlloc : AllocatorContract J heapMpl) (γ : GhostName)
    (entry s0 : State) (first : UInt8) (tail : List UInt8)
    (p data out tp brkStart : BitVec 64) (capacity length : Nat)
    (b : MallocngBudget) (ivs : List (BitVec 64 × Nat))
    (e : DecodeError) (he : decodeUInt 1 (first :: tail) = .error e)
    (hp : 0 < capacity) (hc : capacity < 2^64)
    (hb : (first :: tail).length < 2^64)
    (hfit : p.toNat + (first :: tail).length ≤ 2^64)
    (hpc : s0.pc = heapPl12.base + 380#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hcl : alloyRlpHeapMultiLib.CodeLoaded heapMpl s0.mem)
    (hfp : s0.readReg64 .fp = s0.sp + 64#64)
    (hx8 : s0.readReg64 .x8 = BitVec.ofNat 64 (first :: tail).length)
    (hx19 : s0.readReg64 .x19 = 1#64)
    (hx22 : s0.readReg64 .x22 = out)
    (hx25 : s0.readReg64 .x25 = entry.readReg64 .x25)
    (hx26 : s0.readReg64 .x26 = entry.readReg64 .x26)
    (hx27 : s0.readReg64 .x27 = entry.readReg64 .x27)
    (hx28 : s0.readReg64 .x28 = entry.readReg64 .x28)
    (hv : calleeSavedVRegs s0 = calleeSavedVRegs entry) :
    let A := mallocngAddrsOfPlacement (heapAllocatorSparsePlacement heapMpl)
    SepWP (heapPC12.rebase heapPl12.base (fun _ => none)) (entry.readReg64 .lr) s0
      ((heapU8LoopLocals s0.sp p data capacity length (first :: tail).length ∗
        inputBytes p (first :: tail) ∗ memRegion (s0.sp + 40#64) 16) ∗
        ⌜(MallocngFreeableBlock J γ).pureWf data capacity⌝ ∗
        (MallocngFreeableBlock J γ).interp data capacity ∗
        MallocngEnv J γ A tp brkStart b ivs s0 ∗
        stackFrameAt s0.sp mallocngStackBytes ∗
        memRegion (s0.sp + 56#64) 8 ∗ heapU8SavedRegs s0.sp entry ∗
        memRegion out 40 ∗
        pointsToBytesRO (heapMpl.ρ heapErrorTableSym) alloyRlpHeapPlacedData1)
      (fun sf Q => sf.readReg64 .x0 = BitVec.ofNat 64 e.code ∧
        sf.sp = s0.sp + 128#64 ∧ CalleeSavedPreserved entry sf ∧
        MallocngProcPreserved s0 sf ∧ MallocngCallAccounting 0 0 s0 sf ∧
        (Q ⊢ inputBytes p (first :: tail) ∗ memRegion s0.sp 128 ∗
          pointsToBytes out ((heapRecord 0 0 { error := e.code }).map UInt8.toBitVec) ∗
          pointsToBytesRO (heapMpl.ρ heapErrorTableSym) alloyRlpHeapPlacedData1 ∗
          MallocngPostEnv J γ A tp brkStart
            (mallocngFreeBudget (data == 0#64) capacity b) ivs s0 sf ∗
          stackFrameAt s0.sp mallocngStackBytes)) := by
  dsimp only
  have hprefix := SepWP.lift_noSyscalls
    (prog := heapPC12.rebase heapPl12.base (fun _ => none))
    (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _)
    (heapVecU8_pure_item_error s0 first tail p data capacity length e he hb hfit
      hpc hrun hsp hcl hfp hx8 hx19)
  have hprefix' : SepWP _ _ _ _
      (sepPost (fun sm => ProofLib.NonSyscallPreserved s0 sm ∧
        (∃ index : Nat, index < 10 ∧ heapU8ErrorCode index = e.code ∧
          sm.readReg64 .x19 = BitVec.ofNat 64 index) ∧ heapU8CleanupStable s0 sm)
        ((s0.sp ↦₆₄ BitVec.ofNat 64 capacity) ∗ ((s0.sp + 8#64) ↦₆₄ data) ∗
          ((s0.sp + 16#64) ↦₆₄ BitVec.ofNat 64 length) ∗
          memRegion (s0.sp + 24#64) 32 ∗ inputBytes p (first :: tail))) :=
    SepWP.mono hprefix (fun _ _ _ _ h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩)
  apply MultiPlacedLib.seq_codeLoaded (mid := heapPl12.base + 708#64) hcl
  refine SepWP.bind_sepPost hprefix'
    (F := ⌜(MallocngFreeableBlock J γ).pureWf data capacity⌝ ∗
      (MallocngFreeableBlock J γ).interp data capacity ∗
      MallocngEnv J γ (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement heapMpl))
        tp brkStart b ivs s0 ∗ stackFrameAt s0.sp mallocngStackBytes ∗
      memRegion (s0.sp + 56#64) 8 ∗ heapU8SavedRegs s0.sp entry ∗
      memRegion out 40 ∗
      pointsToBytesRO (heapMpl.ρ heapErrorTableSym) alloyRlpHeapPlacedData1)
    (by dsimp only [MallocngFreeableBlock]; sep_entail) ?_
  intro sm hpcm hrunm hm
  rcases hm with ⟨hvm, ⟨index, hi, hcode, h19m⟩, hstablem⟩
  rcases hstablem with ⟨hspm, h22m, h25m, h26m, h27m, h28m, hvecm, hprocm⟩
  apply SepWP.done hpcm hrunm
  intro hclm
  have hfree := heapVecU8_cleanup_free_return hAlloc γ entry sm data out tp brkStart
    capacity index b ivs hp hc hi hpcm hrunm
    (by simpa only [State.spAligned, hspm] using hsp) hclm
    (h22m.trans hx22) h19m (h25m.trans hx25) (h26m.trans hx26)
    (h27m.trans hx27) (h28m.trans hx28) (hvecm.trans hv)
  dsimp only at hfree
  refine SepWP.weaken_pre ?_ (heapVecU8_seq_frame
    (F := inputBytes p (first :: tail)) hfree ?_)
  · rw [hspm, ← heapVecU8_env_prefix J γ _ tp brkStart b ivs s0 sm hprocm hvm.2.2.1]
    have hrest : ((s0.sp + 16#64) ↦₆₄ BitVec.ofNat 64 length) ∗
        memRegion (s0.sp + 24#64) 32 ∗ memRegion (s0.sp + 56#64) 8 ⊢
        memRegion (s0.sp + 16#64) 48 := by
      rw [memRegion_split (s0.sp + 16#64) 8 40 (by decide)]
      have h24 : s0.sp + 16#64 + 8#64 = s0.sp + 24#64 := by bv_arith
      rw [h24, memRegion_split (s0.sp + 24#64) 32 8 (by decide)]
      have h56 : s0.sp + 24#64 + 32#64 = s0.sp + 56#64 := by bv_arith
      rw [h56]
      exact sepConj_mono_left (pointsTo64_entails_memRegion _ _)
    dsimp only [MallocngFreeableBlock]
    refine Entails.trans ?_ (Entails.trans
      (sepConj_mono_left (Q :=
        ((s0.sp ↦₆₄ BitVec.ofNat 64 capacity) ∗ ((s0.sp + 8#64) ↦₆₄ data) ∗
          ⌜(MallocngFreeableBlock J γ).pureWf data capacity⌝ ∗
          (MallocngFreeableBlock J γ).interp data capacity ∗
          MallocngEnv J γ (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement heapMpl))
            tp brkStart b ivs s0 ∗ stackFrameAt s0.sp mallocngStackBytes) ∗
        heapU8SavedRegs s0.sp entry ∗ memRegion out 40 ∗
        pointsToBytesRO (heapMpl.ρ heapErrorTableSym) alloyRlpHeapPlacedData1 ∗
        inputBytes p (first :: tail)) hrest) ?_)
    all_goals dsimp only [MallocngFreeableBlock]; sep_entail
  · intro sf R hpcf hrunf hf
    apply SepWP.done hpcf hrunf
    rcases hf with ⟨h0f, hspf, hcsf, hprocf, haccount, hR⟩
    have hproc : MallocngProcPreserved s0 sf := by
      unfold MallocngProcPreserved at *
      simp_all
    refine ⟨by simpa only [hcode] using h0f,
      by simpa only [hspm] using hspf, hcsf, hproc,
      heapVecU8_callAccounting_prefix hprocm hvm.2.1 haccount, ?_⟩
    apply Entails.trans (sepConj_mono_left hR)
    rw [hspm, hcode, heapVecU8_postEnv_prefix J γ _ tp brkStart
      (mallocngFreeBudget (data == 0#64) capacity b) ivs s0 sm sf hvm.2.1]
    sep_entail

end CaseStudies.AlloyRlp.Proofs
