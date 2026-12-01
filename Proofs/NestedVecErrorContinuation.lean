module

public import CaseStudies.AlloyRlp.Proofs.NestedVecErrorDispatch

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- The exact stack returned by the failed child to the actual outer BL.
The bounded cursor bytes are owned scratch on failure. -/
def nestedDecodeChildErrorSaved (sp : BitVec 64) (entry : State)
    (data : BitVec 64) (capacity count index : Nat) : SepProp :=
  memRegion sp 8 ∗ ((sp + 8#64) ↦₆₄ BitVec.ofNat 64 capacity) ∗
    ((sp + 16#64) ↦₆₄ data) ∗ ((sp + 24#64) ↦₆₄ BitVec.ofNat 64 count) ∗
    memRegion (sp + 32#64) 16 ∗ nestedChildErr (sp + 48#64) (BitVec.ofNat 64 index) ∗
    nestedVecSaved sp entry

theorem nestedDecodeChildErrorSaved_forget (sp : BitVec 64) (entry : State)
    (data : BitVec 64) (capacity count index : Nat) :
    nestedDecodeChildErrorSaved sp entry data capacity count index ⊢
      nestedDecodeErrorSaved sp entry capacity := by
  unfold nestedDecodeChildErrorSaved nestedDecodeErrorSaved nestedChildErr
  rw [memRegion_split (sp + 16#64) 8 56 (by decide),
    show sp + 16#64 + 8#64 = sp + 24#64 by bv_arith,
    memRegion_split (sp + 24#64) 8 48 (by decide),
    show sp + 24#64 + 8#64 = sp + 32#64 by bv_arith,
    memRegion_split (sp + 32#64) 16 32 (by decide),
    show sp + 32#64 + 16#64 = sp + 48#64 by bv_arith,
    memRegion_split (sp + 48#64) 8 24 (by decide),
    memRegion_split (sp + 48#64 + 8#64) 8 16 (by decide),
    show sp + 48#64 + 8#64 + 8#64 = sp + 48#64 + 16#64 by bv_arith]
  simp only [sepConj_assoc]
  exact sepConj_mono_right (sepConj_mono_right
    (sepConj_mono (pointsTo64_entails_memRegion _ _)
      (sepConj_mono (pointsTo64_entails_memRegion _ _)
        (sepConj_mono_right (sepConj_mono (pointsTo64_entails_memRegion _ _)
          (sepConj_mono_left (pointsTo64_entails_memRegion _ _)))))))

/-- The real child error return is read by the actual outer caller, then
all accepted children and the outer buffer are freed through the full ABI RET.
No allocation outcome is assumed and this free-only continuation has no OOM. -/
theorem nestedVec_child_error_cleanup_return [RlpTierCHeapPlaced] {J : MallocngIface}
    (hAlloc : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl → AllocatorContract J (tierCAllocatorPlacement mpl)) (γ : GhostName)
    (entry s0 : State) (children : List (List UInt8 × TierCAllocation))
    (data out tp brkStart : BitVec 64) (capacity index : Nat) (b : MallocngBudget)
    (ivs : List (BitVec 64 × Nat))
    (hchildren : ∀ child ∈ children, child.2.capacity < 2^64)
    (hfit : children.length ≤ capacity) (hcap : 24 * capacity < 2^64) (hi : index < 10)
    (hpc : s0.pc = nestedPl13.base + 408#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hfp : s0.readReg64 .fp = s0.sp + 80#64)
    (hx19 : s0.readReg64 .x19 = out)
    (hx27 : s0.readReg64 .x27 = entry.readReg64 .x27)
    (hx28 : s0.readReg64 .x28 = entry.readReg64 .x28)
    (hv : calleeSavedVRegs s0 = calleeSavedVRegs entry)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem) :
    let A := mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
    SepWP (nestedPC13.rebase nestedPl13.base (fun _ => none)) (entry.readReg64 .lr) s0
      (nestedDecodeChildErrorSaved s0.sp entry data capacity children.length index ∗
        nestedDecodedChildren J γ data children ∗ nestedDecodedOuter J γ data capacity children.length ∗
        memRegion out 40 ∗ pointsToBytesRO (nestedMpl.ρ nestedErrorTableSym) alloyRlpTierCHeapPlacedData5 ∗
        MallocngEnv J γ A tp brkStart b ivs s0 ∗ stackFrameAt s0.sp mallocngStackBytes)
      (fun sf Q => sf.readReg64 .x0 = BitVec.ofNat 64 (nestedDecodeErrorCode index) ∧
        sf.sp = s0.sp + 160#64 ∧ CalleeSavedPreserved entry sf ∧ MallocngProcPreserved s0 sf ∧
        MallocngCallAccounting 0 0 s0 sf ∧
        (Q ⊢ memRegion s0.sp 160 ∗ pointsToBytes out
          ((heapRecord 0 0 { error := nestedDecodeErrorCode index }).map UInt8.toBitVec) ∗
          pointsToBytesRO (nestedMpl.ρ nestedErrorTableSym) alloyRlpTierCHeapPlacedData5 ∗
          MallocngPostEnv J γ A tp brkStart (nestedDecodedErrorBudget capacity children b) ivs s0 sf ∗
          stackFrameAt s0.sp mallocngStackBytes)) := by
  dsimp only
  have hp := SepWP.lift_noSyscalls
    (prog := nestedPC13.rebase nestedPl13.base (fun _ => none))
    (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _)
    (pure_nestedVec_child_error_resume s0 data children.length index hi (by omega)
      hpc hrun hsp hfp)
  have hp' : SepWP _ _ _ _
      (sepPost (fun sm => ProofLib.NonSyscallPreserved s0 sm ∧
        sm.readReg64 .x20 = data ∧ sm.readReg64 .x24 = BitVec.ofNat 64 children.length ∧
        sm.readReg64 .x23 = BitVec.ofNat 64 index ∧
        (children.length ≠ 0 → sm.readReg64 .x21 = data + 8#64) ∧
        sm.sp = s0.sp ∧ sm.readReg64 .fp = s0.readReg64 .fp ∧
        sm.readReg64 .lr = s0.readReg64 .lr ∧ sm.readReg64 .x19 = s0.readReg64 .x19 ∧
        sm.readReg64 .x22 = s0.readReg64 .x22 ∧ sm.readReg64 .x25 = s0.readReg64 .x25 ∧
        sm.readReg64 .x26 = s0.readReg64 .x26 ∧ sm.readReg64 .x27 = s0.readReg64 .x27 ∧
        sm.readReg64 .x28 = s0.readReg64 .x28 ∧ calleeSavedVRegs sm = calleeSavedVRegs s0 ∧
        MallocngProcPreserved s0 sm)
        (nestedChildErr (s0.sp + 48#64) (BitVec.ofNat 64 index) ∗
          ((s0.sp + 16#64) ↦₆₄ data) ∗ ((s0.sp + 24#64) ↦₆₄ BitVec.ofNat 64 children.length))) :=
    SepWP.mono hp (fun _ _ _ _ ht => ⟨⟨ht.1, ht.2.1⟩, ht.2.2⟩)
  apply MultiPlacedLib.seq_codeLoaded
    (mid := nestedPl13.base + (if children.length = 0 then 276#64 else 508#64)) hcl
  refine SepWP.bind_sepPost hp'
    (F := memRegion s0.sp 8 ∗ ((s0.sp + 8#64) ↦₆₄ BitVec.ofNat 64 capacity) ∗
      memRegion (s0.sp + 32#64) 16 ∗ nestedVecSaved s0.sp entry ∗
      nestedDecodedChildren J γ data children ∗ nestedDecodedOuter J γ data capacity children.length ∗
      memRegion out 40 ∗ pointsToBytesRO (nestedMpl.ρ nestedErrorTableSym) alloyRlpTierCHeapPlacedData5 ∗
      MallocngEnv J γ (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement
        (tierCAllocatorPlacement nestedMpl))) tp brkStart b ivs s0 ∗ stackFrameAt s0.sp mallocngStackBytes)
    (by unfold nestedDecodeChildErrorSaved; sep_entail) ?_
  intro sm hpcm hrunm hm
  rcases hm with ⟨hvm, h20m, h24m, h23m, h21m, hspm, hfpm, hlrm, h19m,
    h22m, h25m, h26m, h27m, h28m, hvecm, hprocm⟩
  apply SepWP.done hpcm hrunm
  intro hclm
  have hd := nestedVec_error_cleanup_dispatch hAlloc γ entry sm children data out tp brkStart
    capacity index b ivs hchildren hfit hcap hi
    (by simpa only [List.length_eq_zero_iff] using hpcm) hrunm
    (by simpa only [State.spAligned, hspm] using hsp)
    h20m h24m (fun hn => h21m ((by intro hz; exact hn (List.length_eq_zero_iff.mp hz))))
    (h19m.trans hx19) h23m (h27m.trans hx27) (h28m.trans hx28) (hvecm.trans hv) hclm
  dsimp only at hd
  refine SepWP.mono (SepWP.weaken_pre ?_ hd) ?_
  · rw [← heapVecU8_env_prefix J γ _ tp brkStart b ivs s0 sm hprocm hvm.2.2.1, hspm]
    apply Entails.trans (Q := nestedDecodeChildErrorSaved s0.sp entry data capacity children.length index ∗
      nestedDecodedChildren J γ data children ∗ nestedDecodedOuter J γ data capacity children.length ∗
      memRegion out 40 ∗ pointsToBytesRO (nestedMpl.ρ nestedErrorTableSym) alloyRlpTierCHeapPlacedData5 ∗
      MallocngEnv J γ (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement
        (tierCAllocatorPlacement nestedMpl))) tp brkStart b ivs s0 ∗ stackFrameAt s0.sp mallocngStackBytes)
      (by unfold nestedDecodeChildErrorSaved; sep_entail)
    apply Entails.trans (sepConj_mono_left (nestedDecodeChildErrorSaved_forget _ _ _ _ _ _))
    sep_entail
  · intro sf Q hpcf hrunf hf
    rcases hf with ⟨h0f, hspf, hcsf, hprocf, haccount, hQ⟩
    have hproc : MallocngProcPreserved s0 sf := by unfold MallocngProcPreserved at *; simp_all
    refine ⟨h0f, by simpa only [hspm] using hspf, hcsf, hproc,
      heapVecU8_callAccounting_prefix hprocm hvm.2.1 haccount, Entails.trans hQ ?_⟩
    rw [hspm, heapVecU8_postEnv_prefix J γ _ tp brkStart
      (nestedDecodedErrorBudget capacity children b) ivs s0 sm sf hvm.2.1]
    exact Entails.refl _

end CaseStudies.AlloyRlp.Proofs
