module

public import CaseStudies.AlloyRlp.Proofs.NestedVecChildResume
public import CaseStudies.AlloyRlp.Proofs.NestedVecFundedPendingInsert

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- From the actual child success return, read its Rust parts and insert the
owned child by the fitting or actual malloc/realloc path. Exact next capacity,
spare rows, all child allocations and the whole pending Result scratch return. -/
theorem nestedVec_child_success_insert_funded [RlpTierCHeapPlaced] (γ : GhostName)
    (h : HeapContext) (n : Nat) (sInit s0 : State)
    (children : List (List UInt8 × TierCAllocation)) (values : List UInt8) (a : TierCAllocation)
    (p oldData tp brkStart : BitVec 64) (capacity remaining : Nat)
    (b : MallocngBudget) (ivs : List (BitVec 64 × Nat))
    (hfit : TierCNestedDecodeResourcesFit h n sInit) (hcount : children.length ≤ n)
    (hroom : children.length ≤ capacity) (hcap : 24 * capacity < 2^64) (hb : remaining < 2^64)
    (hpc : s0.pc = nestedPl13.base + 408#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hfp : s0.readReg64 .fp = s0.sp + 80#64)
    (hx20 : s0.readReg64 .x20 = 24#64)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem)
    (hcost : b.peakCost ≤ tierCPeakCost h n) (hcountB : b.peakCount ≤ tierCPeakCount h n)
    (hconserve : physPlusRw s0 = physPlusRw sInit)
    (hcover : HeapRwCover sInit.mem s0.mem ivs)
    (hmapped : ∀ a, (s0.mem.perm a).mapped = true → MallocngInIntervals (h.staticIvs ++ ivs) a) :
    let A := mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
    let newCapacity := nestedVecNextCapacity capacity children.length
    let budget := nestedVecNextBudget capacity children b
    SepWP (nestedPC13.rebase nestedPl13.base (fun _ => none))
      (nestedPl13.base + (if remaining = 0 then 528#64 else 396#64)) s0
      (nestedVecLoopLocals s0.sp p oldData capacity children.length remaining ∗
        nestedChildOk (s0.sp + 48#64) a.data a.capacity values.length ∗
        nestedDecodedChildren mallocngIface γ oldData children ∗ nestedDecodedOuterTight γ oldData capacity children.length ∗
        nestedChildGrowOld mallocngIface γ a.data a.capacity (values.map UInt8.toBitVec) ∗
        memRegion (s0.sp - 64#64) 64 ∗ memRegion (s0.sp - 112#64) 48 ∗
        MallocngEnv mallocngIface γ A tp brkStart b ivs s0 ∗ stackFrameAt (s0.sp - 112#64) mallocngStackBytes)
      (fun sf Q => sf.readReg64 .x24 = BitVec.ofNat 64 (children.length + 1) ∧
        nestedVecLoopStable s0 sf ∧ physPlusRw sf = physPlusRw sInit ∧
        ∃ roots : List (BitVec 64 × Nat), HeapRwCover sInit.mem sf.mem roots ∧
          (∀ a, (sf.mem.perm a).mapped = true → MallocngInIntervals (h.staticIvs ++ roots) a) ∧
          MallocngNoOrphanMappings ivs roots s0.mem sf.mem ∧ ∃ data : BitVec 64,
          (Q ⊢ nestedVecLoopLocals s0.sp p data newCapacity (children.length + 1) remaining ∗
            memRegion (s0.sp + 48#64) 32 ∗
            nestedDecodedChildren mallocngIface γ data (children ++ [(values, a)]) ∗
            nestedDecodedOuterTight γ data newCapacity (children.length + 1) ∗
            memRegion (s0.sp - 64#64) 64 ∗ memRegion (s0.sp - 112#64) 48 ∗
            MallocngEnv mallocngIface γ A tp brkStart budget roots sf ∗
            stackFrameAt (s0.sp - 112#64) mallocngStackBytes))
      := by
  dsimp only
  have hp := SepWP.lift_noSyscalls
    (prog := nestedPC13.rebase nestedPl13.base (fun _ => none))
    (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _)
    (pure_nestedVec_child_resume s0 a.data a.capacity values.length children.length capacity
      (by omega) (by omega) hpc hrun hsp hfp)
  have hp' : SepWP _ _ _ _
      (sepPost (fun sm => Steps (nestedPC13.rebase nestedPl13.base (fun _ => none)) s0 sm ∧
        ProofLib.NonSyscallPreserved s0 sm ∧
        sm.readReg64 .x23 = BitVec.ofNat 64 a.capacity ∧ sm.readReg64 .x24 = BitVec.ofNat 64 children.length ∧
        sm.readReg64 .x25 = BitVec.ofNat 64 values.length ∧ sm.readReg64 .x26 = a.data ∧ nestedVecLoopStable s0 sm)
        (nestedChildOk (s0.sp + 48#64) a.data a.capacity values.length ∗
          ((s0.sp + 8#64) ↦₆₄ BitVec.ofNat 64 capacity) ∗
          ((s0.sp + 24#64) ↦₆₄ BitVec.ofNat 64 children.length))) :=
    SepWP.mono (heapVecU8_with_steps hp)
      (fun _ _ _ _ ht => ⟨⟨ht.1, ht.2.1, ht.2.2.1⟩, ht.2.2.2⟩)
  apply MultiPlacedLib.seq_codeLoaded
    (mid := nestedPl13.base + (if children.length = capacity then 440#64 else 364#64)) hcl
  refine SepWP.bind_sepPost (SepWP.mono hp' (fun _ _ _ _ ht => ht))
    (F := ((s0.sp + 16#64) ↦₆₄ oldData) ∗ ((s0.sp + 32#64) ↦₆₄ p) ∗
      ((s0.sp + 40#64) ↦₆₄ BitVec.ofNat 64 remaining) ∗
      nestedDecodedChildren mallocngIface γ oldData children ∗ nestedDecodedOuterTight γ oldData capacity children.length ∗
      nestedChildGrowOld mallocngIface γ a.data a.capacity (values.map UInt8.toBitVec) ∗
      memRegion (s0.sp - 64#64) 64 ∗ memRegion (s0.sp - 112#64) 48 ∗
      MallocngEnv mallocngIface γ (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement
        (tierCAllocatorPlacement nestedMpl))) tp brkStart b ivs s0 ∗
      stackFrameAt (s0.sp - 112#64) mallocngStackBytes) (by unfold nestedVecLoopLocals; sep_entail) ?_
  intro sm hpcm hrunm hm
  rcases hm with ⟨hsteps, hvm, h23m, h24m, h25m, h26m, hstablem⟩
  apply SepWP.done hpcm hrunm
  intro hclm
  have hprocm : MallocngProcPreserved s0 sm := hstablem.2.2.2.2.2.2.2.2.2
  have hg := nestedVec_pending_insert_funded γ h n sInit sm children values a p oldData tp brkStart
    capacity remaining b ivs hfit hcount hroom hcap hb hpcm hrunm
    (by simpa only [State.spAligned, hstablem.1] using hsp)
    (hstablem.2.2.2.1.trans hx20) h23m h24m h25m h26m hclm hcost hcountB
    (by unfold physPlusRw; rw [hvm.2.2.2.2.1, rwBytes_congr (congrFun hvm.2.1)]; exact hconserve)
    (heapRwCover_of_perm _ _ _ ivs hcover (congrFun hvm.2.1))
    (by simpa only [hvm.2.1] using hmapped)
  dsimp only at hg
  refine SepWP.mono (SepWP.weaken_pre ?_ (heapVecU8_frame hg
    (F := nestedChildOk (s0.sp + 48#64) a.data a.capacity values.length))) ?_
  · rw [← heapVecU8_env_prefix mallocngIface γ _ tp brkStart b ivs s0 sm hprocm hvm.2.2.1, hstablem.1]
    unfold nestedVecLoopLocals
    sep_entail
  · intro sf R hpcf hrunf hf
    rcases hf with ⟨_, ⟨h24f, hstablef, hconf, roots, hcovf, hmapf, hnof, data, hR⟩, hframe⟩
    have hstable : nestedVecLoopStable s0 sf := by
      unfold nestedVecLoopStable MallocngProcPreserved at *
      simp_all
    refine ⟨h24f, hstable, hconf, roots, hcovf, hmapf,
      tierCAllocator_noOrphan_trans
        (VerifiedLibraries.Mallocng.Proofs.LibcFreeH.noOrphanMappings_refl_of_perm_eq hvm.2.1) hnof,
      data, Entails.trans hframe ?_⟩
    apply Entails.trans (sepConj_mono_left hR)
    rw [hstablem.1]
    apply Entails.trans (sepConj_mono_right (nestedChildOk_forget _ _ _ _))
    sep_entail

end CaseStudies.AlloyRlp.Proofs
