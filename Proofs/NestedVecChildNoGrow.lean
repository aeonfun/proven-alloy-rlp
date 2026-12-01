module

public import CaseStudies.AlloyRlp.Proofs.NestedVecChildSuccessCall
public import CaseStudies.AlloyRlp.Proofs.NestedVecLoopLocals

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- One complete actual successful outer iteration when a descriptor fits.
The child executes all real allocation/growth instructions; its exact result
is inserted as a Rust row and all its grown storage remains owned. -/
theorem nestedVec_child_nogrow [RlpTierCHeapPlaced] {J : MallocngIface}
    (hAlloc : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl → AllocatorContract J (tierCAllocatorPlacement mpl)) (γ : GhostName)
    (n : Nat) (hn : n < 2^59) (hmax : heapMaxRequest n ≤ MallocngMaxAllocSize)
    (s0 : State) (bytes values : List UInt8) (consumed : Nat)
    (ho : decodeVecU8 bytes = .ok (values, consumed))
    (children : List (List UInt8 × TierCAllocation)) (p data tp brkStart : BitVec 64)
    (capacity : Nat) (b : MallocngBudget) (ivs : List (BitVec 64 × Nat))
    (hroom : children.length < capacity) (hcap : 24 * capacity < 2^64)
    (hcount : bytes.length ≤ n) (hb : bytes.length < 2^64)
    (hpc : s0.pc = nestedPl13.base + 396#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hfp : s0.readReg64 .fp = s0.sp + 80#64)
    (hx20 : s0.readReg64 .x20 = 24#64)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem) :
    let A := mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
    SepWP (nestedPC13.rebase nestedPl13.base (fun _ => none))
      (nestedPl13.base + (if bytes.length - consumed = 0 then 528#64 else 396#64)) s0
      (nestedVecLoopLocals s0.sp p data capacity children.length bytes.length ∗
        memRegion (s0.sp + 48#64) 32 ∗ inputBytes p bytes ∗
        nestedDecodedChildren J γ data children ∗ nestedDecodedOuter J γ data capacity children.length ∗
        memRegion (s0.sp - 224#64) 224 ∗ stackFrameAt (s0.sp - 224#64) mallocngStackBytes ∗
        MallocngEnv J γ A tp brkStart b ivs s0)
      (fun sf Q => sf.readReg64 .x24 = BitVec.ofNat 64 (children.length + 1) ∧
        nestedVecLoopStable s0 sf ∧ ∃ childData : BitVec 64,
          let a : TierCAllocation := ⟨childData, tierCVecCapacity 8 0 values.length⟩
          (Q ⊢ nestedVecLoopLocals s0.sp (p + BitVec.ofNat 64 consumed) data capacity
              (children.length + 1) (bytes.length - consumed) ∗
            memRegion (s0.sp + 48#64) 32 ∗ inputBytes p bytes ∗
            nestedDecodedChildren J γ data (children ++ [(values, a)]) ∗
            nestedDecodedOuter J γ data capacity (children.length + 1) ∗
            memRegion (s0.sp - 224#64) 224 ∗ stackFrameAt (s0.sp - 224#64) mallocngStackBytes ∗
            MallocngPostEnv J γ A tp brkStart (nestedChildRunBudget 0 [] values b) ivs s0 sf))
      (fun sf => ⌜NestedChildLoopOom n s0 sf⌝) := by
  dsimp only
  have hc := nestedVec_child_success_call hAlloc γ n hn hmax s0 bytes values consumed ho p tp brkStart
    b ivs hcount hb hpc hrun hsp hfp hcl
  dsimp only at hc
  apply MultiPlacedLib.seq_codeLoaded (mid := nestedPl13.base + 408#64) hcl
  refine SepWP.weaken_pre (by unfold nestedVecLoopLocals; sep_entail)
    (heapVecU8_seq_frame (F :=
      ((s0.sp + 8#64) ↦₆₄ BitVec.ofNat 64 capacity) ∗ ((s0.sp + 16#64) ↦₆₄ data) ∗
      ((s0.sp + 24#64) ↦₆₄ BitVec.ofNat 64 children.length) ∗
      nestedDecodedChildren J γ data children ∗ nestedDecodedOuter J γ data capacity children.length) hc ?_)
  intro sm Q hpcm hrunm hm
  rcases hm with ⟨hspm, hcsm, hprocm, childData, _hzero, hQ⟩
  apply SepWP.weaken_pre (sepConj_mono_left hQ)
  have hfpm : sm.readReg64 .fp = sm.sp + 80#64 := by unfold CalleeSavedPreserved at hcsm; simp_all
  have h20m : sm.readReg64 .x20 = 24#64 := by unfold CalleeSavedPreserved at hcsm; simp_all
  have hp := SepWP.lift_noSyscalls
    (prog := nestedPC13.rebase nestedPl13.base (fun _ => none))
    (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _)
    (pure_nestedVec_child_push sm (p + BitVec.ofNat 64 consumed) data childData capacity children.length
      (bytes.length - consumed) (tierCVecCapacity 8 0 values.length) values.length hroom (by omega)
      (by omega) hpcm hrunm (by simpa only [State.spAligned, hspm] using hsp) hfpm h20m)
  have hp' : SepWP _ _ _ _
      (sepPost (fun sf => ProofLib.NonSyscallPreserved sm sf ∧
        sf.readReg64 .x24 = BitVec.ofNat 64 (children.length + 1) ∧ nestedVecLoopStable sm sf)
        (nestedVecLoopLocals sm.sp (p + BitVec.ofNat 64 consumed) data capacity
          (children.length + 1) (bytes.length - consumed) ∗
          nestedChildOk (sm.sp + 48#64) childData (tierCVecCapacity 8 0 values.length) values.length ∗
          ((data + BitVec.ofNat 64 (24 * children.length)) ↦₆₄ BitVec.ofNat 64 (tierCVecCapacity 8 0 values.length)) ∗
          ((data + BitVec.ofNat 64 (24 * children.length) + 8#64) ↦₆₄ childData) ∗
          ((data + BitVec.ofNat 64 (24 * children.length) + 16#64) ↦₆₄ BitVec.ofNat 64 values.length))) :=
    SepWP.mono hp (fun _ _ _ _ ht => ⟨⟨ht.1, ht.2.1⟩, ht.2.2⟩)
  apply SepWP.done hpcm hrunm
  intro _
  have hpos : capacity ≠ 0 := by omega
  have hsize : 24 * (capacity - children.length) = 24 + 24 * (capacity - (children.length + 1)) := by omega
  let row := data + BitVec.ofNat 64 (24 * children.length)
  refine SepWP.mono (SepWP.weaken_pre ?_ (SepWP.frame_sepPost hp'
    (F := inputBytes p bytes ∗ nestedDecodedChildren J γ data children ∗
      (⌜data ≠ 0#64 ∧ 16 ∣ data.toNat ∧ data.toNat + 24 * capacity < 2^64⌝ ∗
        J.Block γ data (24 * capacity) ∗ memRegion (row + 24#64) (24 * (capacity - (children.length + 1)))) ∗
      nestedChildGrowOld J γ childData (tierCVecCapacity 8 0 values.length) (values.map UInt8.toBitVec) ∗
      memRegion (s0.sp - 224#64) 224 ∗ stackFrameAt (s0.sp - 224#64) mallocngStackBytes ∗
      MallocngPostEnv J γ (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement
        (tierCAllocatorPlacement nestedMpl))) tp brkStart (nestedChildRunBudget 0 [] values b) ivs s0 sm))) ?_
    (by wp_close_oom_default)
  · rw [hspm]
    unfold nestedDecodedOuter
    simp only [hpos, ↓reduceIte]
    rw [hsize, memRegion_split row 24 (24 * (capacity - (children.length + 1))) (by omega)]
    unfold nestedVecLoopLocals row
    sep_entail
  · intro sf R hpcf hrunf hf
    rcases hf with ⟨⟨hvmf, h24f, hstablef⟩, hR⟩
    have hprocf : MallocngProcPreserved sm sf := hstablef.2.2.2.2.2.2.2.2.2
    have hstable : nestedVecLoopStable s0 sf := by
      unfold nestedVecLoopStable CalleeSavedPreserved MallocngProcPreserved at *
      simp_all
    refine ⟨h24f, hstable, childData, Entails.trans hR ?_⟩
    rw [hspm]
    have hrow : row + 24#64 = data + BitVec.ofNat 64 (24 * (children.length + 1)) := by dsimp [row]; bv_arith
    have he := heapVecU8_postEnv_resume J γ
      (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl)))
      tp brkStart (nestedChildRunBudget 0 [] values b) ivs s0 sm sf hprocf hvmf.2.2.1 hvmf.2.1
    refine Entails.trans (Q :=
      (nestedVecLoopLocals s0.sp (p + BitVec.ofNat 64 consumed) data capacity
        (children.length + 1) (bytes.length - consumed) ∗
        memRegion (s0.sp + 48#64) 32 ∗ inputBytes p bytes ∗
        nestedDecodedChildren J γ data children ∗
        nestedDecodedChild J γ row values ⟨childData, tierCVecCapacity 8 0 values.length⟩ ∗
        (⌜data ≠ 0#64 ∧ 16 ∣ data.toNat ∧ data.toNat + 24 * capacity < 2^64⌝ ∗
          J.Block γ data (24 * capacity) ∗ memRegion (row + 24#64) (24 * (capacity - (children.length + 1)))) ∗
        memRegion (s0.sp - 224#64) 224 ∗ stackFrameAt (s0.sp - 224#64) mallocngStackBytes) ∗
        MallocngPostEnv J γ (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement
          (tierCAllocatorPlacement nestedMpl))) tp brkStart (nestedChildRunBudget 0 [] values b) ivs s0 sm) ?_ ?_
    · apply Entails.trans (Q :=
        (nestedVecLoopLocals s0.sp (p + BitVec.ofNat 64 consumed) data capacity
          (children.length + 1) (bytes.length - consumed) ∗
          nestedChildOk (s0.sp + 48#64) childData (tierCVecCapacity 8 0 values.length) values.length ∗
          inputBytes p bytes ∗ nestedDecodedChildren J γ data children ∗
          nestedDecodedChild J γ row values ⟨childData, tierCVecCapacity 8 0 values.length⟩ ∗
          (⌜data ≠ 0#64 ∧ 16 ∣ data.toNat ∧ data.toNat + 24 * capacity < 2^64⌝ ∗
            J.Block γ data (24 * capacity) ∗ memRegion (row + 24#64) (24 * (capacity - (children.length + 1)))) ∗
          memRegion (s0.sp - 224#64) 224 ∗ stackFrameAt (s0.sp - 224#64) mallocngStackBytes) ∗
          MallocngPostEnv J γ (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement
            (tierCAllocatorPlacement nestedMpl))) tp brkStart (nestedChildRunBudget 0 [] values b) ivs s0 sm)
        (by unfold nestedDecodedChild row; sep_entail)
        (sepConj_mono_left (sepConj_mono_right (sepConj_mono_left (nestedChildOk_forget _ _ _ _))))
    · apply Entails.trans (sepConj_mono_right he)
      rw [nestedDecodedChildren_append, nestedDecodedChildren, nestedDecodedChildren, sepConj_emp]
      simp only [nestedDecodedOuter, hpos, ↓reduceIte]
      rw [← hrow]
      unfold row
      sep_entail

end CaseStudies.AlloyRlp.Proofs
