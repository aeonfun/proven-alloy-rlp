module

public import CaseStudies.AlloyRlp.Proofs.NestedChildGrowItem
public import CaseStudies.AlloyRlp.Proofs.HeapVecU8AllocatedStep

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

def nestedChildNextCapacity (capacity used : Nat) : Nat :=
  if used < capacity then capacity else max (2 * capacity) 8

def nestedChildNextBudget (capacity : Nat) (bs : List (BitVec 8)) (b : MallocngBudget) : MallocngBudget :=
  if bs.length < capacity then b else nestedChildGrowBudget capacity bs b

def nestedChildLoopMemory (J : MallocngIface) (γ : GhostName) (sp p data : BitVec 64)
    (capacity : Nat) (bs : List (BitVec 8)) (bytes : List UInt8) : SepProp :=
  heapU8LoopLocals sp p data capacity bs.length bytes.length ∗
    pointsToBytesRO p (bytes.map UInt8.toBitVec) ∗
    memRegion (sp - 64#64) 64 ∗ memRegion (sp - 96#64) 32 ∗
    nestedChildGrowOld J γ data capacity bs ∗
    stackFrameAt (sp - 96#64) mallocngStackBytes

/-- One actual child-loop iteration at any capacity, including zero. Growth
and the ordinary path return exactly the same ownership/cursor invariant.
The numeric guards are internal bounds for this continuation, not restrictions
on the final decoder theorem. -/
theorem nestedChild_step [RlpTierCHeapPlaced] {J : MallocngIface}
    (hAlloc : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl → AllocatorContract J (tierCAllocatorPlacement mpl)) (γ : GhostName)
    (s0 : State) (value : UInt8) (rest : List UInt8) (p data tp brkStart : BitVec 64)
    (capacity : Nat) (bs : List (BitVec 8)) (b : MallocngBudget)
    (ivs : List (BitVec 64 × Nat))
    (hroom : bs.length ≤ capacity) (hcap : capacity < 2^62)
    (hreq : max (2 * capacity) 8 ≤ MallocngMaxAllocSize)
    (hwf : capacity ≠ 0 → (MallocngInitBlock J γ).pureWf data (capacity, bs))
    (hb : (heapU8Wire value ++ rest).length < 2^64)
    (hpc : s0.pc = nestedChildPl10.base + 400#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hx8 : s0.readReg64 .x8 = BitVec.ofNat 64 (heapU8Wire value ++ rest).length)
    (hx22 : s0.readReg64 .x22 = BitVec.ofNat 64 bs.length)
    (hx0 : s0.readReg64 .x0 = s0.readReg64 .x21)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem) :
    let A := mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
    let cap' := nestedChildNextCapacity capacity bs.length
    let b' := nestedChildNextBudget capacity bs b
    SepWP (nestedChildPC10.rebase nestedChildPl10.base (fun _ => none))
      (nestedChildPl10.base + (if rest.length = 0 then 596#64 else 400#64)) s0
      (nestedChildLoopMemory J γ s0.sp p data capacity bs (heapU8Wire value ++ rest) ∗
        MallocngEnv J γ A tp brkStart b ivs s0)
      (fun sf Q => sf.readReg64 .x8 = BitVec.ofNat 64 rest.length ∧
        sf.readReg64 .x22 = BitVec.ofNat 64 (bs.length + 1) ∧
        sf.readReg64 .x0 = s0.readReg64 .x21 ∧ nestedChildLoopStable s0 sf ∧
        ∃ data' : BitVec 64, (MallocngInitBlock J γ).pureWf data' (cap', bs ++ [value.toBitVec]) ∧
          (Q ⊢ nestedChildLoopMemory J γ s0.sp
            (p + BitVec.ofNat 64 (heapU8Wire value).length) data' cap' (bs ++ [value.toBitVec]) rest ∗
            pointsToBytesRO p ((heapU8Wire value).map UInt8.toBitVec) ∗
            MallocngPostEnv J γ A tp brkStart b' ivs s0 sf))
      (fun sf => ⌜NestedOuterGrowthOom (nestedChildGrowRequest capacity) b.peakCount s0 sf⌝) := by
  dsimp only
  by_cases he : bs.length = capacity
  · have hn : ¬ bs.length < capacity := by omega
    simp only [nestedChildNextCapacity, nestedChildNextBudget, hn, ↓reduceIte]
    have hg := nestedChild_item_grow_push hAlloc γ s0 value p data tp brkStart capacity bs rest b ivs
      hcap he hreq hb hpc hrun hsp (by simpa only [he] using hx22) hx8 hcl
    refine SepWP.mono (SepWP.weaken_pre (by unfold nestedChildLoopMemory; rw [he]; sep_entail) hg) ?_
    intro sf Q hpcf hrunf hf
    rcases hf with ⟨h8f, h22f, h0f, hstablef, data', hne, halign, hwrap, hacc, hQ⟩
    have hpos : 0 < max (2 * capacity) 8 := by omega
    have hwf' : (MallocngInitBlock J γ).pureWf data'
        (max (2 * capacity) 8, bs ++ [value.toBitVec]) :=
      ⟨hne, halign, hwrap, by simp only [List.length_append, List.length_singleton]; omega⟩
    refine ⟨h8f, by simpa only [he] using h22f, h0f, hstablef, data', hwf', ?_⟩
    apply Entails.trans hQ
    unfold nestedChildLoopMemory nestedChildGrowOld
    simp only [Nat.ne_of_gt hpos, ↓reduceIte, List.length_append, List.length_singleton]
    apply Entails.trans (Entails.pure_right hwf' (Entails.refl _))
    rw [List.map_append, pointsToBytesRO_append]
    simp only [List.length_map, he]
    try dsimp only [MallocngInitBlock]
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
        J.Block γ data capacity ∗ pointsToBytes data bs ∗
        memRegion (data + BitVec.ofNat 64 (bs.length + 1)) (capacity - (bs.length + 1)) ∗
        stackFrameAt (s0.sp - 96#64) mallocngStackBytes ∗
        MallocngEnv J γ (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement
          (tierCAllocatorPlacement nestedMpl))) tp brkStart b ivs s0))) ?_
    · unfold nestedChildLoopMemory nestedChildGrowOld
      simp only [hpos, ↓reduceIte]
      try dsimp only [MallocngInitBlock]
      rw [hsplit, memRegion_split (data + BitVec.ofNat 64 bs.length) 1
        (capacity - (bs.length + 1)) (by omega), haddr]
      rw [pure_sepConj_of_true (hwf hpos)]
      sep_entail
    · intro sf Q hpcf hrunf hf
      rcases hf with ⟨⟨hvm, h8f, h22f, hstablef⟩, hQ⟩
      have hloop := nestedChildLoopStable_of_item hstablef
      have hproc : MallocngProcPreserved s0 sf := hloop.2.2.2.2.2.2.2.2.2.2.2
      have hwf' : (MallocngInitBlock J γ).pureWf data (capacity, bs ++ [value.toBitVec]) :=
        ⟨(hwf hpos).1, (hwf hpos).2.1, (hwf hpos).2.2.1,
          by simp only [List.length_append, List.length_singleton]; omega⟩
      refine ⟨h8f, h22f, hstablef.2.1.trans hx0, hloop, data, hwf', ?_⟩
      apply Entails.trans hQ
      have he := heapVecU8_env_to_post J γ
        (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl)))
        tp brkStart b ivs s0 sf hproc hvm.2.2.1 hvm.2.1
      unfold nestedChildLoopMemory nestedChildGrowOld
      simp only [hpos, ↓reduceIte]
      apply Entails.trans (Entails.pure_right hwf' (Entails.refl _))
      try dsimp only [MallocngInitBlock]
      rw [pointsToBytes_append, List.map_append, pointsToBytesRO_append]
      simp only [List.length_map, List.length_append, List.length_singleton]
      have hframe := sepConj_mono_right
        (P := ⌜(MallocngInitBlock J γ).pureWf data (capacity, bs ++ [value.toBitVec])⌝ ∗
          heapU8LoopLocals s0.sp (p + BitVec.ofNat 64 (heapU8Wire value).length)
            data capacity (bs.length + 1) rest.length ∗
          pointsToBytesRO p ((heapU8Wire value).map UInt8.toBitVec) ∗
          pointsToBytesRO (p + BitVec.ofNat 64 (heapU8Wire value).length) (rest.map UInt8.toBitVec) ∗
          J.Block γ data capacity ∗ pointsToBytes data bs ∗
          pointsToBytes (data + BitVec.ofNat 64 bs.length) [value.toBitVec] ∗
          memRegion (data + BitVec.ofNat 64 (bs.length + 1)) (capacity - (bs.length + 1)) ∗
          memRegion (s0.sp - 64#64) 64 ∗ memRegion (s0.sp - 96#64) 32 ∗
          stackFrameAt (s0.sp - 96#64) mallocngStackBytes) he
      exact Entails.trans (by sep_entail) (Entails.trans hframe (by sep_entail))

end CaseStudies.AlloyRlp.Proofs
