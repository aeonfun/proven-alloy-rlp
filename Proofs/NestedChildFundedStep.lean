module

public import CaseStudies.AlloyRlp.Proofs.NestedChildFundedGrowItem
public import CaseStudies.AlloyRlp.Proofs.NestedChildStep
public import CaseStudies.AlloyRlp.Proofs.HeapVecU8AllocatedStep

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

def nestedChildLoopMemoryTight (γ : GhostName) (sp p data : BitVec 64)
    (capacity : Nat) (bs : List (BitVec 8)) (bytes : List UInt8) : SepProp :=
  heapU8LoopLocals sp p data capacity bs.length bytes.length ∗
    pointsToBytesRO p (bytes.map UInt8.toBitVec) ∗
    memRegion (sp - 64#64) 64 ∗ memRegion (sp - 96#64) 32 ∗
    (if capacity = 0 then emp else (MallocngTightInitBlock γ 16).interp data (capacity, bs)) ∗
    stackFrameAt (sp - 96#64) mallocngStackBytes

/-- One actual child-loop iteration at any capacity, including zero. Growth
and the ordinary path return exactly the same ownership/cursor invariant.
The numeric guards are internal bounds for this continuation, not restrictions
on the final decoder theorem. -/
theorem nestedChild_step_funded [RlpTierCHeapPlaced]
    (h : HeapContext) (n : Nat) (sInit : State) (γ : GhostName)
    (s0 : State) (value : UInt8) (rest : List UInt8) (p data tp brkStart : BitVec 64)
    (capacity : Nat) (bs : List (BitVec 8)) (b : MallocngBudget)
    (ivs : List (BitVec 64 × Nat))
    (hroom : bs.length ≤ capacity) (hcap : capacity < 2^62)
    (hused : bs.length ≤ n)
    (hwf : capacity ≠ 0 → (MallocngTightInitBlock γ 16).pureWf data (capacity, bs))
    (hb : (heapU8Wire value ++ rest).length < 2^64)
    (hpc : s0.pc = nestedChildPl10.base + 400#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hx8 : s0.readReg64 .x8 = BitVec.ofNat 64 (heapU8Wire value ++ rest).length)
    (hx22 : s0.readReg64 .x22 = BitVec.ofNat 64 bs.length)
    (hx0 : s0.readReg64 .x0 = s0.readReg64 .x21)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem)
    (hfit : TierCNestedDecodeResourcesFit h n sInit)
    (hcost : b.peakCost ≤ tierCPeakCost h n) (hcount : b.peakCount ≤ tierCPeakCount h n)
    (hconserve : physPlusRw s0 = physPlusRw sInit)
    (hcover : HeapRwCover sInit.mem s0.mem ivs)
    (hmapped : ∀ a, (s0.mem.perm a).mapped = true → MallocngInIntervals (h.staticIvs ++ ivs) a) :
    let A := mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
    let cap' := nestedChildNextCapacity capacity bs.length
    let b' := nestedChildNextBudget capacity bs b
    SepWP (nestedChildPC10.rebase nestedChildPl10.base (fun _ => none))
      (nestedChildPl10.base + (if rest.length = 0 then 596#64 else 400#64)) s0
      (nestedChildLoopMemoryTight γ s0.sp p data capacity bs (heapU8Wire value ++ rest) ∗
        MallocngEnv mallocngIface γ A tp brkStart b ivs s0)
      (fun sf Q => sf.readReg64 .x8 = BitVec.ofNat 64 rest.length ∧
        sf.readReg64 .x22 = BitVec.ofNat 64 (bs.length + 1) ∧
        sf.readReg64 .x0 = s0.readReg64 .x21 ∧ nestedChildLoopStable s0 sf ∧
        physPlusRw sf = physPlusRw sInit ∧
        ∃ roots : List (BitVec 64 × Nat), HeapRwCover sInit.mem sf.mem roots ∧
          (∀ a, (sf.mem.perm a).mapped = true → MallocngInIntervals (h.staticIvs ++ roots) a) ∧
          MallocngNoOrphanMappings ivs roots s0.mem sf.mem ∧
        ∃ data' : BitVec 64, (MallocngTightInitBlock γ 16).pureWf data' (cap', bs ++ [value.toBitVec]) ∧
          (Q ⊢ nestedChildLoopMemoryTight γ s0.sp
            (p + BitVec.ofNat 64 (heapU8Wire value).length) data' cap' (bs ++ [value.toBitVec]) rest ∗
            pointsToBytesRO p ((heapU8Wire value).map UInt8.toBitVec) ∗
            MallocngEnv mallocngIface γ A tp brkStart b' roots sf))
      := by
  dsimp only
  by_cases he : bs.length = capacity
  · have hn : ¬ bs.length < capacity := by omega
    simp only [nestedChildNextCapacity, nestedChildNextBudget, hn, ↓reduceIte]
    have hg := nestedChild_item_grow_push_funded h n sInit γ s0 value p data tp brkStart capacity bs rest b ivs
      (by omega) he hwf hb hpc hrun hsp (by simpa only [he] using hx22) hx8 hcl hfit hcost hcount hconserve hcover hmapped
    refine SepWP.mono (SepWP.weaken_pre (by unfold nestedChildLoopMemoryTight; rw [he]; sep_entail) hg) ?_
    intro sf Q hpcf hrunf hf
    rcases hf with ⟨h8f, h22f, h0f, hstablef, hconf, hresf, roots, hcovf, hmapf, hno, data', hwf', hQ⟩
    have hpos : 0 < max (2 * capacity) 8 := by omega
    refine ⟨h8f, by simpa only [he] using h22f, h0f, hstablef, hconf, roots, hcovf, hmapf, hno, data', hwf', ?_⟩
    apply Entails.trans hQ
    unfold nestedChildLoopMemoryTight
    simp only [Nat.ne_of_gt hpos, ↓reduceIte, List.length_append, List.length_singleton]
    rw [List.map_append, pointsToBytesRO_append]
    simp only [List.length_map, he]
    try dsimp only [MallocngTightInitBlock]
    sep_entail
  · have hr : bs.length < capacity := by omega
    have hpos : capacity ≠ 0 := by omega
    simp only [nestedChildNextCapacity, nestedChildNextBudget, hr, ↓reduceIte]
    have hi := SepWP.lift_noSyscalls
      (prog := nestedChildPC10.rebase nestedChildPl10.base (fun _ => none))
      (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _)
      (pure_nestedChild_item value rest p data capacity bs.length s0 hr (by omega)
        hb hpc hrun hsp hx8 hx22)
    have hi' : SepWP _ _ _ _
        (sepPost (fun sf => ProofLib.NonSyscallPreserved s0 sf ∧
          sf.readReg64 .x8 = BitVec.ofNat 64 rest.length ∧
          sf.readReg64 .x22 = BitVec.ofNat 64 (bs.length + 1) ∧ nestedChildItemStable s0 sf)
          (heapU8LoopLocals s0.sp (p + BitVec.ofNat 64 (heapU8Wire value).length)
            data capacity (bs.length + 1) rest.length ∗
            pointsToBytesRO p ((heapU8Wire value ++ rest).map UInt8.toBitVec) ∗
            pointsToBytes (data + BitVec.ofNat 64 bs.length) [value.toBitVec])) :=
      SepWP.mono hi (fun _ _ _ _ hi => ⟨⟨hi.1, hi.2.1⟩, hi.2.2⟩)
    have hsplit : capacity - bs.length = 1 + (capacity - (bs.length + 1)) := by omega
    have haddr : data + BitVec.ofNat 64 bs.length + 1#64 =
        data + BitVec.ofNat 64 (bs.length + 1) := by bv_arith
    refine SepWP.mono (SepWP.weaken_pre ?_ (SepWP.frame_sepPost hi'
      (F := memRegion (s0.sp - 64#64) 64 ∗ memRegion (s0.sp - 96#64) 32 ∗
        MallocngTightBlock γ data capacity 16 ∗ pointsToBytes data bs ∗
        memRegion (data + BitVec.ofNat 64 (bs.length + 1)) (capacity - (bs.length + 1)) ∗
        stackFrameAt (s0.sp - 96#64) mallocngStackBytes ∗
        MallocngEnv mallocngIface γ (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement
          (tierCAllocatorPlacement nestedMpl))) tp brkStart b ivs s0))) ?_
    · unfold nestedChildLoopMemoryTight
      simp only [hpos, ↓reduceIte]
      try dsimp only [MallocngTightInitBlock]
      rw [hsplit, memRegion_split (data + BitVec.ofNat 64 bs.length) 1
        (capacity - (bs.length + 1)) (by omega), haddr]
      sep_entail
    · intro sf Q hpcf hrunf hf
      rcases hf with ⟨⟨hvm, h8f, h22f, hstablef⟩, hQ⟩
      have hloop := nestedChildLoopStable_of_item hstablef
      have hproc : MallocngProcPreserved s0 sf := hloop.2.2.2.2.2.2.2.2.2.2.2
      have hwf' : (MallocngTightInitBlock γ 16).pureWf data (capacity, bs ++ [value.toBitVec]) :=
        ⟨(hwf hpos).1, (hwf hpos).2.1, (hwf hpos).2.2.1,
          by simp only [List.length_append, List.length_singleton]; omega⟩
      refine ⟨h8f, h22f, hstablef.2.1.trans hx0, hloop,
        (by unfold physPlusRw; rw [hvm.2.2.2.2.1, rwBytes_congr (congrFun hvm.2.1)]; exact hconserve),
        ivs, heapRwCover_of_perm _ _ _ ivs hcover (congrFun hvm.2.1),
        (by simpa only [hvm.2.1] using hmapped),
        VerifiedLibraries.Mallocng.Proofs.LibcFreeH.noOrphanMappings_refl_of_perm_eq hvm.2.1,
        data, hwf', ?_⟩
      apply Entails.trans hQ
      have he : MallocngEnv mallocngIface γ
          (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl)))
          tp brkStart b ivs s0 = MallocngEnv mallocngIface γ
          (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl)))
          tp brkStart b ivs sf := by
        unfold MallocngEnv
        rw [hvm.2.2.1, hproc.2.2.1, hproc.2.2.2.1]
      unfold nestedChildLoopMemoryTight
      simp only [hpos, ↓reduceIte]
      try dsimp only [MallocngTightInitBlock]
      rw [pointsToBytes_append, List.map_append, pointsToBytesRO_append]
      simp only [List.length_map, List.length_append, List.length_singleton]
      have hframe := sepConj_mono_right
        (P := heapU8LoopLocals s0.sp (p + BitVec.ofNat 64 (heapU8Wire value).length)
            data capacity (bs.length + 1) rest.length ∗
          pointsToBytesRO p ((heapU8Wire value).map UInt8.toBitVec) ∗
          pointsToBytesRO (p + BitVec.ofNat 64 (heapU8Wire value).length) (rest.map UInt8.toBitVec) ∗
          MallocngTightBlock γ data capacity 16 ∗ pointsToBytes data bs ∗
          pointsToBytes (data + BitVec.ofNat 64 bs.length) [value.toBitVec] ∗
          memRegion (data + BitVec.ofNat 64 (bs.length + 1)) (capacity - (bs.length + 1)) ∗
          memRegion (s0.sp - 64#64) 64 ∗ memRegion (s0.sp - 96#64) 32 ∗
          stackFrameAt (s0.sp - 96#64) mallocngStackBytes) (Entails.of_eq he)
      exact Entails.trans (by sep_entail) (Entails.trans hframe (by sep_entail))

end CaseStudies.AlloyRlp.Proofs
