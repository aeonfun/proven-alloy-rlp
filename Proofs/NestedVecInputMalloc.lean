module

public import CaseStudies.AlloyRlp.Proofs.NestedVecInputCopy
public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorCalls
public import CaseStudies.AlloyRlp.Proofs.HeapVecU8AllocatorGrow

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Real child malloc, actual readonly-source memcpy, and all three descriptor
stores. The allocation token and exact bytes are retained, all accounting and
no-orphan information survives, and the exact stock OOM alternative is kept. -/
theorem nestedInput_child_malloc_store [RlpTierCHeapPlaced] {J : MallocngIface}
    (hAlloc : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl → AllocatorContract J (tierCAllocatorPlacement mpl)) (γ : GhostName)
    (s0 : State) (values : List UInt8) (input record cursor tp brkStart : BitVec 64)
    (remaining : Nat) (b : MallocngBudget) (ivs : List (BitVec 64 × Nat))
    (hb : values.length < 2^64) (hmax : values.length ≤ MallocngMaxAllocSize)
    (hpos : 0 < remaining) (hrem : remaining < 2^64)
    (hpc : s0.pc = nestedMpl.base 22) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hx0 : s0.readReg64 .x0 = BitVec.ofNat 64 values.length)
    (hx23 : s0.readReg64 .x23 = BitVec.ofNat 64 values.length)
    (hx25 : s0.readReg64 .x25 = input)
    (hx26 : s0.readReg64 .x26 = BitVec.ofNat 64 remaining)
    (hx27 : s0.readReg64 .x27 = record + 16#64)
    (hx28 : s0.readReg64 .x28 = cursor)
    (hlr : s0.readReg64 .lr = nestedPl9.base + 164#64)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem) :
    let A := mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
    SepWP (nestedPC9.rebase nestedPl9.base (fun _ => none))
      (nestedPl9.base + (if remaining = 1 then 232#64 else 136#64)) s0
      ((MallocngEnv J γ A tp brkStart b ivs s0 ∗ stackFrameAt s0.sp mallocngStackBytes) ∗
        inputBytes input values ∗ memRegion record 24)
      (fun sf Q => sf.readReg64 .x26 = BitVec.ofNat 64 (remaining - 1) ∧
        sf.readReg64 .x27 = record + 40#64 ∧ sf.readReg64 .x28 = cursor + 16#64 ∧
        nestedInputLoopStable s0 sf ∧
        ∃ data : BitVec 64, data ≠ 0#64 ∧ 16 ∣ data.toNat ∧ data.toNat + values.length < 2^64 ∧
          MallocngCallAccounting 16 (MallocngStepBound values.length b.peakCount) s0 sf ∧
          (Q ⊢ J.Block γ data values.length ∗ pointsToBytes data (values.map UInt8.toBitVec) ∗
            inputBytes input values ∗ (record ↦₆₄ BitVec.ofNat 64 values.length) ∗
            ((record + 8#64) ↦₆₄ data) ∗ ((record + 16#64) ↦₆₄ BitVec.ofNat 64 values.length) ∗
            MallocngPostEnv J γ A tp brkStart (mallocngAllocBudget true values.length b) ivs s0 sf ∗
            stackFrameAt s0.sp mallocngStackBytes))
      (fun sf => ⌜MallocngOomCond Syscall.standard values.length b.peakCount s0 sf⌝) := by
  dsimp only
  have hreq : (BitVec.ofNat 64 values.length).toNat = values.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb]
  have hcall := tierCAllocator_malloc_call
    (nestedPC9.rebase nestedPl9.base (fun _ => none))
    (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _) rfl
    hAlloc γ (BitVec.ofNat 64 values.length) tp brkStart b ivs s0
    (by simpa only [hreq] using hmax) hpc hrun hsp hx0 hcl
  dsimp only at hcall
  rw [hreq, hlr] at hcall
  apply MultiPlacedLib.seq_codeLoaded (mid := nestedPl9.base + 164#64) hcl
  refine heapVecU8_seq_frame hcall ?_
  intro sm Q hpcm hrunm hm
  rcases hm with ⟨hspm, hcsm, _, hQ⟩
  apply SepWP.weaken_pre (sepConj_mono_left hQ)
  simp only [sepConj_assoc]
  apply SepWP.pure_elim
  rintro ⟨hdata, halign, hwrap, haccount⟩
  apply SepWP.done hpcm hrunm
  intro hclm
  have h23m : sm.readReg64 .x23 = BitVec.ofNat 64 values.length := by
    unfold CalleeSavedPreserved at hcsm; simp_all
  have h25m : sm.readReg64 .x25 = input := by
    unfold CalleeSavedPreserved at hcsm; simp_all
  have h26m : sm.readReg64 .x26 = BitVec.ofNat 64 remaining := by
    unfold CalleeSavedPreserved at hcsm; simp_all
  have h27m : sm.readReg64 .x27 = record + 16#64 := by
    unfold CalleeSavedPreserved at hcsm; simp_all
  have h28m : sm.readReg64 .x28 = cursor := by
    unfold CalleeSavedPreserved at hcsm; simp_all
  have htail := nestedInput_copy_store sm values input (sm.readReg64 .x0) record cursor remaining
    hb hdata hpos hrem hpcm hrunm (by simpa only [State.spAligned, hspm] using hsp)
    rfl h23m h25m h26m h27m h28m hclm
  refine SepWP.mono (SepWP.weaken_pre (by sep_entail) (SepWP.frame_sepPost htail
    (F := J.Block γ (sm.readReg64 .x0) values.length ∗
      MallocngPostEnv J γ (mallocngAddrsOfPlacement
        (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))) tp brkStart
        (mallocngAllocBudget true values.length b) ivs s0 sm ∗
      stackFrameAt s0.sp mallocngStackBytes))) ?_ (by wp_close_oom_default)
  intro sf R hpcf hrunf hf
  rcases hf with ⟨⟨hvm, h26f, h27f, h28f, hstablef⟩, hR⟩
  have hprocf : MallocngProcPreserved sm sf := hstablef.2.2.2.2.2.2.2
  have hstable : nestedInputLoopStable s0 sf := by
    unfold nestedInputLoopStable CalleeSavedPreserved MallocngProcPreserved at *
    have hprocm := haccount.1
    simp_all
  refine ⟨h26f, h27f, h28f, hstable, sm.readReg64 .x0, hdata, halign, hwrap,
    heapVecU8_callAccounting_resume haccount hprocf hvm.2.1, Entails.trans hR ?_⟩
  have henv := heapVecU8_postEnv_resume J γ
    (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl)))
    tp brkStart (mallocngAllocBudget true values.length b) ivs s0 sm sf
    hprocf hvm.2.2.1 hvm.2.1
  apply Entails.trans (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left henv)))
  sep_entail

end CaseStudies.AlloyRlp.Proofs
