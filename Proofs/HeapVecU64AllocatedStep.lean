module

public import CaseStudies.AlloyRlp.Proofs.HeapVecU64GrowItem
public import CaseStudies.AlloyRlp.Proofs.HeapVecU8AllocatedStep

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

def heapU64LoopMemory (h : HeapContext) (sp p data : BitVec 64)
    (capacity length : Nat) (bs : List (BitVec 8)) (bytes : List UInt8) : SepProp :=
  heapU64LoopLocals sp p data capacity length bytes.length ∗ inputBytes p bytes ∗
    memRegion (sp - 64#64) 64 ∗ memRegion (sp - 112#64) 48 ∗
    (MallocngInitBlock h.iface h.γ).interp data (8 * capacity, bs) ∗
    stackFrameAt (sp - 112#64) mallocngStackBytes

/-- Split an accepted scalar from the original borrowed input, retaining
its exact bytes separately from the next item's borrowed suffix. -/
theorem heapU64_input_split (bytes : List UInt8) (p : BitVec 64) (consumed : Nat)
    (hc : consumed ≤ bytes.length) :
    inputBytes p bytes = inputBytes p (bytes.take consumed) ∗
      inputBytes (p + BitVec.ofNat 64 consumed) (bytes.drop consumed) := by
  calc
    inputBytes p bytes = inputBytes p (bytes.take consumed ++ bytes.drop consumed) := by
      rw [List.take_append_drop]
    _ = _ := by
      simp only [inputBytes, List.map_append, pointsToBytesRO_append,
        List.length_map, List.length_take, Nat.min_eq_left hc]

/-- One arbitrary accepted scalar, with either the ordinary store or real
reallocation. The existing reviewed budget envelope follows from vector
length/capacity invariants; it is not an extra allocator premise. -/
theorem heapVecU64_allocated_step [RlpHeapPlaced] (h : HeapContext)
    (hAlloc : AllocatorContract h.iface heapMpl) (n : Nat) (hn : n < 2^59)
    (hmax : heapMaxRequest n ≤ MallocngMaxAllocSize)
    (s0 : State) (first : UInt8) (tail : List UInt8) (value consumed : Nat)
    (p data : BitVec 64) (capacity length : Nat) (bs : List (BitVec 8))
    (b : MallocngBudget) (ivs : List (BitVec 64 × Nat))
    (ho : decodeUInt 8 (first :: tail) = .ok (value, consumed))
    (hpos : 0 < capacity) (hroom : length ≤ capacity)
    (hshape : capacity ≤ 2 * length + 4) (hitem : length < n)
    (hbytes : bs.length = 8 * length)
    (hbudget : HeapBudgetPost h n (8 * capacity) b)
    (hwf : (MallocngInitBlock h.iface h.γ).pureWf data (8 * capacity, bs))
    (hb : (first :: tail).length < 2^64)
    (hpc : s0.pc = heapPl11.base + 420#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hx8 : s0.readReg64 .x8 = BitVec.ofNat 64 (first :: tail).length)
    (hx22 : s0.readReg64 .x22 = BitVec.ofNat 64 length)
    (hx24 : s0.readReg64 .x24 = data)
    (hx1 : s0.readReg64 .x1 = s0.readReg64 .x23)
    (hcl : alloyRlpHeapMultiLib.CodeLoaded heapMpl s0.mem) :
    let A := mallocngAddrsOfPlacement (heapAllocatorSparsePlacement heapMpl)
    let remaining := ((first :: tail).drop consumed).length
    SepWP (heapPC11.rebase heapPl11.base (fun _ => none))
      (heapPl11.base + (if remaining = 0 then 692#64 else 420#64)) s0
      (heapU64LoopMemory h s0.sp p data capacity length bs (first :: tail) ∗
        MallocngEnv h.iface h.γ A h.tp h.brkStart b ivs s0)
      (fun sf Q =>
        sf.readReg64 .x8 = BitVec.ofNat 64 remaining ∧
        sf.readReg64 .x22 = BitVec.ofNat 64 (length + 1) ∧
        sf.readReg64 .x1 = s0.readReg64 .x1 ∧ heapU64LoopStable s0 sf ∧
        ∃ (data' : BitVec 64) (capacity' : Nat) (b' : MallocngBudget),
          sf.readReg64 .x24 = data' ∧
          capacity' = (if length = capacity then max (2 * capacity) 4 else capacity) ∧ 0 < capacity' ∧ length + 1 ≤ capacity' ∧
          capacity' ≤ 2 * (length + 1) + 4 ∧ 8 * capacity' ≤ heapMaxRequest n ∧
          HeapBudgetPost h n (8 * capacity') b' ∧
          (MallocngInitBlock h.iface h.γ).pureWf data'
            (8 * capacity', bs ++ unpack64 (BitVec.ofNat 64 value)) ∧
          (Q ⊢ heapU64LoopMemory h s0.sp (p + BitVec.ofNat 64 consumed)
              data' capacity' (length + 1) (bs ++ unpack64 (BitVec.ofNat 64 value))
              ((first :: tail).drop consumed) ∗
            inputBytes p ((first :: tail).take consumed) ∗
            MallocngPostEnv h.iface h.γ A h.tp h.brkStart b' ivs s0 sf))
      (fun sf => ⌜HeapAllocatorTerminalOom heapMpl h n s0 sf ivs⌝) := by
  dsimp only
  have hc : capacity < 2^62 := by omega
  have hcapbytes : 8 * capacity < 2^64 := by omega
  have hcurrent : 8 * capacity ≤ heapMaxRequest n := by unfold heapMaxRequest; omega
  have hp := heap_uint_progress 8 (first :: tail) value consumed ho
  have hinput := heapU64_input_split (first :: tail) p consumed hp.2.1
  by_cases heq : length = capacity
  · have hreq : 8 * max (2 * capacity) 4 ≤ heapMaxRequest n := by
      unfold heapMaxRequest
      have hm := Nat.max_le (a := 2 * capacity) (b := 4) (c := 2 * n + 16)
      omega
    have hg := heapVecU64_full_item hAlloc h.γ s0 first tail value consumed p data h.tp h.brkStart
      capacity bs b ivs ho hc (Nat.le_trans hreq hmax) (by omega) hb hpc hrun hsp hx8
      (by simpa only [heq] using hx22) hcl
    refine SepWP.mono (SepWP.weaken_pre ?_ hg) ?_ ?_
    · unfold heapU64LoopMemory heapU64GrowOld
      rw [ite_eq_right (show capacity ≠ 0 by omega)]
      apply Entails.trans (Entails.pure_right hwf (Entails.refl _))
      dsimp only [MallocngInitBlock]
      rw [heq]
      sep_entail
    · intro sf Q hpcf hrunf hf
      rcases hf with ⟨h8f, h22f, h1f, hstable, data', h24f, hne, halign, hwrap, haccount, hQ⟩
      have hnew : length + 1 ≤ max (2 * capacity) 4 ∧
          max (2 * capacity) 4 ≤ 2 * (length + 1) + 4 := by omega
      refine ⟨h8f, by simpa only [heq] using h22f, h1f.trans hx1.symm, hstable,
        data', max (2 * capacity) 4, heapU64GrowBudget capacity bs b,
        h24f, by simp only [ite_eq_left heq], by omega, hnew.1, hnew.2, hreq, ?_, ?_, ?_⟩
      · simp only [heapU64GrowBudget, ite_eq_right (show capacity ≠ 0 by omega)]
        exact heapBudgetPost_realloc h n (8 * capacity) (8 * max (2 * capacity) 4)
          bs b (by omega) (by omega) hcurrent hreq hbudget
      · exact ⟨hne, halign, hwrap, by simp only [List.length_append, unpack64_length]; omega⟩
      · apply Entails.trans hQ
        unfold heapU64LoopMemory
        rw [hinput, heq]
        sep_entail
    · intro sf R hs hoom
      simp only [satisfies_pure_sepConj] at hoom ⊢
      exact ⟨heapU8GrowthOom_export_realloc hreq hbudget.2.2.2.1 hbudget.2.2.2.2.2 (by
        simpa only [HeapU64GrowthOom, ite_eq_right (show capacity ≠ 0 by omega)] using hoom.1), hoom.2⟩
  · have hroom' : length < capacity := by omega
    have hi := SepWP.lift_noSyscalls
      (prog := heapPC11.rebase heapPl11.base (fun _ => none))
      (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _)
      (heapVecU64_pure_item_of_decode s0 first tail value consumed p data capacity length
        ho hroom' (by omega) hb hpc hrun hsp hx8 hx22 hx24)
    have hi' : SepWP _ _ _ _
        (sepPost (fun sf => ProofLib.NonSyscallPreserved s0 sf ∧
          sf.readReg64 .x8 = BitVec.ofNat 64 ((first :: tail).drop consumed).length ∧
          sf.readReg64 .x22 = BitVec.ofNat 64 (length + 1) ∧ heapU64ItemStable s0 sf)
          (heapU64LoopLocals s0.sp (p + BitVec.ofNat 64 consumed) data capacity (length + 1)
            ((first :: tail).drop consumed).length ∗ inputBytes p (first :: tail) ∗
            ((data + BitVec.ofNat 64 (8 * length)) ↦₆₄ BitVec.ofNat 64 value))) :=
      SepWP.mono hi (fun _ _ _ _ hp => ⟨⟨hp.1, hp.2.1⟩, hp.2.2⟩)
    have hsplit : 8 * capacity - bs.length = 8 + (8 * capacity - (bs.length + 8)) := by omega
    have haddr : data + BitVec.ofNat 64 bs.length + 8#64 =
        data + BitVec.ofNat 64 (bs.length + 8) := by bv_arith
    refine SepWP.mono (SepWP.weaken_pre ?_ (SepWP.frame_sepPost hi'
      (F := h.iface.Block h.γ data (8 * capacity) ∗ pointsToBytes data bs ∗
        memRegion (data + BitVec.ofNat 64 (bs.length + 8)) (8 * capacity - (bs.length + 8)) ∗
        memRegion (s0.sp - 64#64) 64 ∗ memRegion (s0.sp - 112#64) 48 ∗
        stackFrameAt (s0.sp - 112#64) mallocngStackBytes ∗
        MallocngEnv h.iface h.γ
          (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement heapMpl))
          h.tp h.brkStart b ivs s0))) ?_
    · unfold heapU64LoopMemory
      dsimp only [MallocngInitBlock]
      rw [hsplit, memRegion_split (data + BitVec.ofNat 64 bs.length) 8
        (8 * capacity - (bs.length + 8)) (by omega), haddr, hbytes]
      sep_entail
    · intro sf Q hpcf hrunf hf
      rcases hf with ⟨⟨hvm, h8f, h22f, hstable⟩, hQ⟩
      have hstable' := heapU64LoopStable_of_item hstable
      have hproc : MallocngProcPreserved s0 sf := by
        rcases hstable' with ⟨_, _, _, _, _, _, _, _, _, _, hp⟩
        exact hp
      have h1f : sf.readReg64 .x1 = s0.readReg64 .x1 := hstable.2.2.1
      have h24f : sf.readReg64 .x24 = data := hstable.2.2.2.2.2.2.2.2.1.trans hx24
      refine ⟨h8f, h22f, h1f, hstable', data, capacity, b,
        h24f, by simp only [ite_eq_right heq], hpos, by omega, by omega, hcurrent, hbudget,
        ⟨hwf.1, hwf.2.1, hwf.2.2.1, by simp only [List.length_append, unpack64_length]; omega⟩, ?_⟩
      apply Entails.trans hQ
      have he := heapVecU8_env_to_post h.iface h.γ
        (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement heapMpl))
        h.tp h.brkStart b ivs s0 sf hproc hvm.2.2.1 hvm.2.1
      refine Entails.trans ?_ (sepConj_mono_right
        (P := heapU64LoopMemory h s0.sp (p + BitVec.ofNat 64 consumed) data capacity
          (length + 1) (bs ++ unpack64 (BitVec.ofNat 64 value)) ((first :: tail).drop consumed))
        (sepConj_mono_right (P := inputBytes p ((first :: tail).take consumed)) he))
      unfold heapU64LoopMemory
      dsimp only [MallocngInitBlock]
      rw [pointsToBytes_append, ← pointsTo64_eq_pointsToBytes, hinput]
      simp only [List.length_append, unpack64_length]
      rw [hbytes]
      sep_entail

end CaseStudies.AlloyRlp.Proofs
