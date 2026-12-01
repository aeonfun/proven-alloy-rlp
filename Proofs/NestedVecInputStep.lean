module

public import CaseStudies.AlloyRlp.Proofs.NestedVecInputChild

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

def nestedInputBorrowedChild (record input : BitVec 64) (values : List UInt8) : SepProp :=
  pointsTo64RO record input ∗ pointsTo64RO (record + 8#64) (BitVec.ofNat 64 values.length) ∗
    inputBytes input values

def nestedInputCopiedChild (J : MallocngIface) (γ : GhostName)
    (record data : BitVec 64) (values : List UInt8) : SepProp :=
  (record ↦₆₄ BitVec.ofNat 64 values.length) ∗ ((record + 8#64) ↦₆₄ data) ∗
    ((record + 16#64) ↦₆₄ BitVec.ofNat 64 values.length) ∗
    if values = [] then ⌜data = 1#64⌝ else
      ⌜data ≠ 0#64 ∧ 16 ∣ data.toNat ∧ data.toNat + values.length < 2^64⌝ ∗
        J.Block γ data values.length ∗ pointsToBytes data (values.map UInt8.toBitVec)

def nestedInputNextBudget (values : List UInt8) (b : MallocngBudget) : MallocngBudget :=
  if values = [] then b else mallocngAllocBudget true values.length b

theorem nestedInputLoopStable_trans {s0 sm sf : State}
    (hm : nestedInputLoopStable s0 sm) (hf : nestedInputLoopStable sm sf) :
    nestedInputLoopStable s0 sf := by
  unfold nestedInputLoopStable MallocngProcPreserved at *
  simp_all

/-- Uniform complete iteration for empty or nonempty children. Empty children
allocate nothing; every nonempty child uses actual stock malloc and memcpy.
The exact heap environment and copy layout are suitable for the next child. -/
theorem nestedInput_step [RlpTierCHeapPlaced] {J : MallocngIface}
    (hAlloc : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl → AllocatorContract J (tierCAllocatorPlacement mpl)) (γ : GhostName)
    (s0 : State) (values : List UInt8) (input borrowed record tp brkStart : BitVec 64)
    (remaining : Nat) (b : MallocngBudget) (ivs : List (BitVec 64 × Nat))
    (hb : values.length < 2^63) (hmax : values.length ≤ MallocngMaxAllocSize)
    (hpos : 0 < remaining) (hrem : remaining < 2^64)
    (hpc : s0.pc = nestedPl9.base + 136#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hx26 : s0.readReg64 .x26 = BitVec.ofNat 64 remaining)
    (hx27 : s0.readReg64 .x27 = record + 16#64)
    (hx28 : s0.readReg64 .x28 = borrowed + 8#64)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem) :
    let A := mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
    SepWP (nestedPC9.rebase nestedPl9.base (fun _ => none))
      (nestedPl9.base + (if remaining = 1 then 232#64 else 136#64)) s0
      (nestedInputBorrowedChild borrowed input values ∗ memRegion record 24 ∗
        MallocngEnv J γ A tp brkStart b ivs s0 ∗ stackFrameAt s0.sp mallocngStackBytes)
      (fun sf Q => sf.readReg64 .x26 = BitVec.ofNat 64 (remaining - 1) ∧
        sf.readReg64 .x27 = record + 40#64 ∧ sf.readReg64 .x28 = borrowed + 24#64 ∧
        nestedInputLoopStable s0 sf ∧
        ∃ data : BitVec 64,
          (Q ⊢ nestedInputBorrowedChild borrowed input values ∗
            nestedInputCopiedChild J γ record data values ∗
            MallocngPostEnv J γ A tp brkStart (nestedInputNextBudget values b) ivs s0 sf ∗
            stackFrameAt s0.sp mallocngStackBytes))
      (fun sf => ⌜NestedInputMallocOom values.length b.peakCount s0 sf⌝) := by
  dsimp only
  by_cases he : values = []
  · subst values
    have hpure := SepWP.lift_noSyscalls
      (prog := nestedPC9.rebase nestedPl9.base (fun _ => none))
      (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _)
      (pure_nestedInput_child_empty s0 record borrowed remaining hpos hrem hpc hrun hx26 hx27 hx28)
    refine SepWP.mono (SepWP.weaken_pre ?_ (heapVecU8_frame hpure
      (F := pointsTo64RO borrowed input ∗
        MallocngEnv J γ (mallocngAddrsOfPlacement
          (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))) tp brkStart b ivs s0 ∗
        stackFrameAt s0.sp mallocngStackBytes))) ?_ (by wp_close_oom_default)
    · simp only [nestedInputBorrowedChild, List.length_nil, inputBytes, List.map_nil,
        pointsToBytesRO_nil, sepConj_emp]
      sep_entail
    · intro sf Q hpcf hrunf hf
      rcases hf with ⟨Q', ⟨hvm, ⟨h26f, h27f, h28f, hstablef⟩, hQ'⟩, hQ⟩
      refine ⟨h26f, h27f, h28f, hstablef, 1#64, Entails.trans hQ ?_⟩
      apply Entails.trans (sepConj_mono_left hQ')
      simp only [nestedInputBorrowedChild, nestedInputCopiedChild, nestedInputNextBudget,
        List.length_nil, List.map_nil, inputBytes, pointsToBytesRO_nil, sepConj_emp, ↓reduceIte]
      have henv : MallocngEnv J γ
          (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl)))
          tp brkStart b ivs s0 ⊢ MallocngPostEnv J γ
          (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl)))
          tp brkStart b ivs s0 sf := by
        unfold MallocngPostEnv
        apply Entails.sepExists_right ivs
        apply Entails.pure_right (heap_noOrphan_of_perm ivs hvm.2.1)
        rw [← heapVecU8_env_prefix J γ _ tp brkStart b ivs s0 sf hstablef.2.2.2.2.2.2.2 hvm.2.2.1]
        exact Entails.refl _
      apply Entails.trans (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left henv)))
      apply Entails.trans (Entails.pure_right (show 1#64 = 1#64 from rfl) (Entails.refl _))
      sep_entail
  · have ht := nestedInput_child hAlloc γ s0 values input borrowed record tp brkStart
      remaining b ivs he hb hmax hpos hrem hpc hrun hsp hx26 hx27 hx28 hcl
    dsimp only at ht
    refine SepWP.mono (SepWP.weaken_pre (by unfold nestedInputBorrowedChild; sep_entail) ht) ?_
    intro sf Q hpcf hrunf hf
    rcases hf with ⟨h26f, h27f, h28f, hstablef, data, hdata, halign, hwrap, _, hQ⟩
    refine ⟨h26f, h27f, h28f, hstablef, data, Entails.trans hQ ?_⟩
    simp only [nestedInputBorrowedChild, nestedInputCopiedChild, nestedInputNextBudget, he, ↓reduceIte]
    apply Entails.trans (Entails.pure_right (show data ≠ 0#64 ∧ 16 ∣ data.toNat ∧ data.toNat + values.length < 2^64 from ⟨hdata, halign, hwrap⟩) (Entails.refl _))
    sep_entail

end CaseStudies.AlloyRlp.Proofs
