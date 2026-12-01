module

public import CaseStudies.AlloyRlp.Proofs.NestedChildPendingPush

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

def nestedChildGrowOld (J : MallocngIface) (γ : GhostName)
    (data : BitVec 64) (capacity : Nat) (bs : List (BitVec 8)) : SepProp :=
  if capacity = 0 then emp else
    ⌜(MallocngInitBlock J γ).pureWf data (capacity, bs)⌝ ∗
      (MallocngInitBlock J γ).interp data (capacity, bs)

def nestedChildGrowBudget (capacity : Nat) (bs : List (BitVec 8)) (b : MallocngBudget) : MallocngBudget :=
  if capacity = 0 then mallocngAllocBudget true 8 b else
    mallocngReallocBudget true (some (capacity, bs)) (max (2 * capacity) 8) b

def nestedChildGrowRequest (capacity : Nat) : Nat :=
  if capacity = 0 then 8 else max (2 * capacity) 8 + MaxAlignedAllocAlign

/-- Unified actual byte-vector growth, including the empty RawVec. The
initialized prefix is returned unchanged, with exact malloc/realloc accounting
and a real reachable stock OOM witness. This theorem assumes no successful
allocation and uses only the universal allocator bundle. -/
theorem nestedChild_growCall_all [RlpTierCHeapPlaced] {J : MallocngIface}
    (hAlloc : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl → AllocatorContract J (tierCAllocatorPlacement mpl)) (γ : GhostName)
    (s0 : State) (cursor oldData p tp brkStart : BitVec 64)
    (capacity length remaining : Nat) (bs : List (BitVec 8)) (rest : List UInt8)
    (b : MallocngBudget) (ivs : List (BitVec 64 × Nat))
    (hcap : capacity < 2^62) (hlen : bs.length ≤ capacity)
    (hreq : max (2 * capacity) 8 ≤ MallocngMaxAllocSize)
    (hpc : s0.pc = nestedChildPl10.base + 364#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem) :
    let A := mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
    let newCapacity := max (2 * capacity) 8
    SepWP (nestedChildPC10.rebase nestedChildPl10.base (fun _ => none))
      (nestedChildPl10.base + 372#64) s0
      (heapU8LoopLocals s0.sp cursor oldData capacity length remaining ∗
        pointsToBytesRO p (rest.map UInt8.toBitVec) ∗
        memRegion (s0.sp - 64#64) 64 ∗ memRegion (s0.sp - 96#64) 32 ∗
        nestedChildGrowOld J γ oldData capacity bs ∗
        MallocngEnv J γ A tp brkStart b ivs s0 ∗
        stackFrameAt (s0.sp - 96#64) mallocngStackBytes)
      (fun sf Q => sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧
        sf.readReg64 .lr = nestedChildPl10.base + 372#64 ∧ MallocngProcPreserved s0 sf ∧
        ∃ data : BitVec 64, data ≠ 0#64 ∧ 16 ∣ data.toNat ∧ data.toNat + newCapacity < 2^64 ∧
          MallocngCallAccounting 16 (MallocngStepBound (nestedChildGrowRequest capacity) b.peakCount) s0 sf ∧
          (Q ⊢ heapU8LoopLocals s0.sp cursor data newCapacity length remaining ∗
            pointsToBytesRO p (rest.map UInt8.toBitVec) ∗
            memRegion (s0.sp - 64#64) 64 ∗ memRegion (s0.sp - 96#64) 32 ∗
            (MallocngInitBlock J γ).interp data (newCapacity, bs) ∗
            MallocngPostEnv J γ A tp brkStart (nestedChildGrowBudget capacity bs b) ivs s0 sf ∗
            stackFrameAt (s0.sp - 96#64) mallocngStackBytes))
      (fun sf => ⌜NestedOuterGrowthOom (nestedChildGrowRequest capacity) b.peakCount s0 sf⌝) := by
  dsimp only
  by_cases hz : capacity = 0
  · subst capacity
    have hbs : bs = [] := List.length_eq_zero_iff.mp (by omega)
    subst bs
    simp only [nestedChildGrowOld, nestedChildGrowBudget, nestedChildGrowRequest, ↓reduceIte,
      Nat.mul_zero, Nat.zero_max, emp_sepConj]
    have hg := nestedChild_growCall_malloc hAlloc γ s0 cursor oldData p tp brkStart length remaining
      rest b ivs hpc hrun hsp hcl
    simpa only [MallocngInitBlock, List.length_nil, pointsToBytes_nil, emp_sepConj,
      BitVec.add_zero, Nat.sub_zero] using hg
  · have hp : 0 < capacity := by omega
    have hkeep : bs.take (max (2 * capacity) 8) = bs :=
      List.take_of_length_le (Nat.le_trans hlen (by omega))
    simp only [nestedChildGrowOld, nestedChildGrowBudget, nestedChildGrowRequest, hz, ↓reduceIte]
    have hg := nestedChild_growCall_realloc hAlloc γ s0 cursor oldData p tp brkStart
      capacity length remaining bs rest b ivs hp hcap hreq hpc hrun hsp hcl
    dsimp only at hg
    rw [hkeep] at hg
    refine SepWP.mono (SepWP.weaken_pre (by sep_entail) hg) ?_
    intro sf Q hpcf hrunf hf
    rcases hf with ⟨hspf, hcsf, hlrf, hprocf, data, hne, halign, hwrap, _, hacc, hQ⟩
    exact ⟨hspf, hcsf, hlrf, hprocf, data, hne, halign, hwrap, hacc, hQ⟩

end CaseStudies.AlloyRlp.Proofs
