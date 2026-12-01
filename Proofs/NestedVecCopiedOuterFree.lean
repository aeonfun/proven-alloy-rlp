module

public import CaseStudies.AlloyRlp.Proofs.NestedVecCopiedFreeBudget
public import CaseStudies.AlloyRlp.Proofs.NestedVecLengthOuterFree

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj Arm64.CType ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

def nestedLengthSavedTail (sp : BitVec 64) (entry : State) : SepProp :=
  ((sp + 32#64) ↦₆₄ entry.readReg64 .fp) ∗ ((sp + 40#64) ↦₆₄ entry.readReg64 .lr) ∗
    ((sp + 48#64) ↦₆₄ entry.readReg64 .x22) ∗ ((sp + 56#64) ↦₆₄ entry.readReg64 .x21) ∗
    ((sp + 64#64) ↦₆₄ entry.readReg64 .x20) ∗ ((sp + 72#64) ↦₆₄ entry.readReg64 .x19)

/-- Actual wrapper frame after the owned-copy helper has initialized its
24-byte RawVec result. All six ABI save slots remain separate and intact. -/
def nestedLengthCopiedSaved (sp : BitVec 64) (entry : State)
    (data : BitVec 64) (length : Nat) : SepProp :=
  memRegion sp 8 ∗ ((sp + 8#64) ↦₆₄ BitVec.ofNat 64 length) ∗
    ((sp + 16#64) ↦₆₄ data) ∗ ((sp + 24#64) ↦₆₄ BitVec.ofNat 64 length) ∗
    nestedLengthSavedTail sp entry

theorem nestedLengthCopiedSaved_forget (sp : BitVec 64) (entry : State)
    (data : BitVec 64) (length : Nat) :
    nestedLengthCopiedSaved sp entry data length ⊢ nestedLengthSaved sp entry := by
  unfold nestedLengthCopiedSaved nestedLengthSaved nestedLengthSavedTail
  rw [memRegion_split sp 8 24 (by decide)]
  have ha : sp + 8#64 + 8#64 = sp + 16#64 := by bv_arith
  have hb : sp + 8#64 + 16#64 = sp + 24#64 := by bv_arith
  have hh := nestedCopied_record_forget (sp + 8#64) data length
  rw [ha, hb] at hh
  apply Entails.trans (Q := memRegion sp 8 ∗
      (((sp + 8#64) ↦₆₄ BitVec.ofNat 64 length) ∗ ((sp + 16#64) ↦₆₄ data) ∗
        ((sp + 24#64) ↦₆₄ BitVec.ofNat 64 length)) ∗ nestedLengthSavedTail sp entry)
    (by unfold nestedLengthSavedTail; sep_entail)
  apply Entails.trans (Q := memRegion sp 8 ∗ memRegion (sp + 8#64) 24 ∗ nestedLengthSavedTail sp entry)
    (sepConj_mono_right (sepConj_mono_left hh))
  unfold nestedLengthSavedTail
  sep_entail

/-- Actual final outer-free request, real stock free, enclosing list length,
80-byte wrapper frame and ABI restoration, through RET. Every child block has
already been consumed; the outer block is consumed here with its exact size. -/
theorem nestedVec_length_copied_outer_return [RlpTierCHeapPlaced] {J : MallocngIface}
    (hAlloc : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl → AllocatorContract J (tierCAllocatorPlacement mpl)) (γ : GhostName)
    (entry s0 : State) (data tp brkStart : BitVec 64) (length payload : Nat)
    (b : MallocngBudget) (ivs : List (BitVec 64 × Nat))
    (hpos : 0 < length) (hlen : length < 2^64) (hb : payload < 2^64)
    (hwf : (MallocngFreeableBlock J γ).pureWf data (24 * length)) (hdata : data ≠ 0#64)
    (hpc : s0.pc = nestedPl18.base + 208#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hx19 : s0.readReg64 .x19 = data)
    (hx20 : s0.readReg64 .x20 = BitVec.ofNat 64 payload)
    (hstable : nestedLengthHighStable entry s0)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem) :
    let A := mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
    SepWP (nestedPC18.rebase nestedPl18.base (fun _ => none)) (entry.readReg64 .lr) s0
      (nestedLengthCopiedSaved s0.sp entry data length ∗
        J.Block γ data (24 * length) ∗ memRegion data (24 * length) ∗
        MallocngEnv J γ A tp brkStart b ivs s0 ∗ stackFrameAt s0.sp mallocngStackBytes)
      (fun sf Q => sf.readReg64 .x0 = BitVec.ofNat 64 (headerLength ⟨true, payload⟩ + payload) ∧
        sf.sp = s0.sp + 80#64 ∧ CalleeSavedPreserved entry sf ∧ MallocngProcPreserved s0 sf ∧
        (Q ⊢ memRegion s0.sp 80 ∗
          MallocngPostEnv J γ A tp brkStart (mallocngFreeBudget false (24 * length) b) ivs s0 sf ∗
          stackFrameAt s0.sp mallocngStackBytes)) := by
  dsimp only
  have hpref := SepWP.lift_noSyscalls
    (prog := nestedPC18.rebase nestedPl18.base (fun _ => none))
    (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _)
    (pure_nestedVec_length_outer_free_request s0 data length hpos hlen hpc hrun hsp hx19)
  have hpref' : SepWP _ _ _ _
      (sepPost (fun sm => ProofLib.NonSyscallPreserved s0 sm ∧
        sm.readReg64 .x0 = data ∧ sm.readReg64 .lr = nestedPl18.base + 224#64 ∧
        nestedLengthCleanupStable s0 sm)
        ((s0.sp + 8#64) ↦₆₄ BitVec.ofNat 64 length)) :=
    SepWP.mono hpref (fun _ _ _ _ hp => ⟨⟨hp.1, hp.2.1⟩, hp.2.2⟩)
  apply MultiPlacedLib.seq_codeLoaded (mid := nestedMpl.base 21) hcl
  refine SepWP.bind_sepPost hpref'
    (F := memRegion s0.sp 8 ∗ ((s0.sp + 16#64) ↦₆₄ data) ∗
      ((s0.sp + 24#64) ↦₆₄ BitVec.ofNat 64 length) ∗ nestedLengthSavedTail s0.sp entry ∗
      J.Block γ data (24 * length) ∗ memRegion data (24 * length) ∗
      MallocngEnv J γ (mallocngAddrsOfPlacement
        (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))) tp brkStart b ivs s0 ∗
      stackFrameAt s0.sp mallocngStackBytes) (by unfold nestedLengthCopiedSaved; sep_entail) ?_
  intro sm hpcm hrunm hm
  rcases hm with ⟨hvm, h0m, hlrm, hstablem⟩
  apply SepWP.done hpcm hrunm
  intro hclm
  have hprocm : MallocngProcPreserved s0 sm := hstablem.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hentrym : nestedLengthHighStable entry sm := by
    unfold nestedLengthCleanupStable nestedLengthHighStable MallocngProcPreserved at *
    simp_all
  have htail := nestedVec_length_outer_free_return hAlloc γ entry sm data tp brkStart
    (24 * length) payload b ivs hb hpcm hrunm
    (by simpa only [State.spAligned, hstablem.1] using hsp) h0m
    (hstablem.2.2.2.1.trans hx20) hlrm hentrym hclm
  dsimp only at htail
  have hn : (data == 0#64) = false := by simpa using hdata
  rw [hn] at htail
  refine SepWP.mono (SepWP.weaken_pre ?_ htail) ?_
  · rw [← heapVecU8_env_prefix J γ _ tp brkStart b ivs s0 sm hprocm hvm.2.2.1, hstablem.1]
    simp only [MallocngFreeableBlock, hdata, ↓reduceIte] at hwf ⊢
    apply Entails.trans (Entails.pure_right hwf (Entails.refl _))
    apply Entails.trans (Q :=
      (⌜16 ∣ data.toNat ∧ data.toNat + 24 * length < 2^64⌝ ∗
        (J.Block γ data (24 * length) ∗ memRegion data (24 * length)) ∗
        MallocngEnv J γ (mallocngAddrsOfPlacement
          (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))) tp brkStart b ivs s0 ∗
        stackFrameAt s0.sp mallocngStackBytes) ∗ nestedLengthCopiedSaved s0.sp entry data length)
      (by unfold nestedLengthCopiedSaved; sep_entail)
    exact sepConj_mono_right (nestedLengthCopiedSaved_forget s0.sp entry data length)
  · intro sf Q hpcf hrunf hf
    rcases hf with ⟨h0f, hspf, hcsf, hprocf, _, hQ⟩
    have hproc : MallocngProcPreserved s0 sf := by
      unfold MallocngProcPreserved at *
      simp_all
    refine ⟨h0f, by simpa only [hstablem.1] using hspf, hcsf, hproc, ?_⟩
    rw [heapVecU8_postEnv_prefix J γ _ tp brkStart
      (mallocngFreeBudget false (24 * length) b) ivs s0 sm sf hvm.2.1, hstablem.1] at hQ
    exact hQ

end CaseStudies.AlloyRlp.Proofs
