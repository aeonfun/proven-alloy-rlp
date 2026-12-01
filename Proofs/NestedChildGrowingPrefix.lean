module

public import CaseStudies.AlloyRlp.Proofs.NestedChildLoopModel
public import CaseStudies.AlloyRlp.Proofs.HeapVecU8GrowingLoop

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- A nonempty canonical prefix followed by arbitrary remaining bytes. Runs
every accepted item and actual first/repeated allocator growth, then stops
before inspecting the suffix. Exact capacity, allocation history, borrowed
input and the no-orphan mapping witness are retained. -/
theorem nestedChild_growing_prefix [RlpTierCHeapPlaced] {J : MallocngIface}
    (hAlloc : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl → AllocatorContract J (tierCAllocatorPlacement mpl)) (γ : GhostName)
    (n : Nat) (hn : n < 2^59) (hmax : heapMaxRequest n ≤ MallocngMaxAllocSize)
    (values suffix : List UInt8) (s0 : State) (p data tp brkStart : BitVec 64)
    (capacity : Nat) (bs : List (BitVec 8)) (b : MallocngBudget)
    (ivs : List (BitVec 64 × Nat))
    (hne : values ≠ []) (hroom : bs.length ≤ capacity)
    (hshape : capacity ≤ 2 * bs.length + 8) (htotal : bs.length + values.length ≤ n)
    (hwf : capacity ≠ 0 → (MallocngInitBlock J γ).pureWf data (capacity, bs))
    (hb : (heapU8WireList values ++ suffix).length < 2^64)
    (hpc : s0.pc = nestedChildPl10.base + 400#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hx8 : s0.readReg64 .x8 = BitVec.ofNat 64 (heapU8WireList values ++ suffix).length)
    (hx22 : s0.readReg64 .x22 = BitVec.ofNat 64 bs.length)
    (hx0 : s0.readReg64 .x0 = s0.readReg64 .x21)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem) :
    let A := mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
    let cap' := nestedChildRunCapacity capacity bs.length values.length
    let b' := nestedChildRunBudget capacity bs values b
    SepWP (nestedChildPC10.rebase nestedChildPl10.base (fun _ => none))
      (nestedChildPl10.base + (if suffix.length = 0 then 596#64 else 400#64)) s0
      (nestedChildLoopMemory J γ s0.sp p data capacity bs (heapU8WireList values ++ suffix) ∗
        MallocngEnv J γ A tp brkStart b ivs s0)
      (fun sf Q => sf.readReg64 .x8 = BitVec.ofNat 64 suffix.length ∧
        sf.readReg64 .x22 = BitVec.ofNat 64 (bs.length + values.length) ∧
        sf.readReg64 .x0 = s0.readReg64 .x21 ∧ nestedChildLoopStable s0 sf ∧
        ∃ data' : BitVec 64, (MallocngInitBlock J γ).pureWf data' (cap', bs ++ values.map UInt8.toBitVec) ∧
          (Q ⊢ nestedChildLoopMemory J γ s0.sp
            (p + BitVec.ofNat 64 (heapU8WireList values).length) data' cap' (bs ++ values.map UInt8.toBitVec) suffix ∗
            pointsToBytesRO p ((heapU8WireList values).map UInt8.toBitVec) ∗
            MallocngPostEnv J γ A tp brkStart b' ivs s0 sf))
      (fun sf => ⌜NestedChildLoopOom n s0 sf⌝) := by
  dsimp only
  induction values generalizing s0 p data capacity bs b ivs with
  | nil => exact False.elim (hne rfl)
  | cons value values ih =>
    have hused : bs.length < n := by simp only [List.length_cons] at htotal; omega
    have hcap : capacity < 2^62 := by omega
    have hreq : max (2 * capacity) 8 ≤ heapMaxRequest n := by unfold heapMaxRequest; omega
    have hbound : nestedChildGrowRequest capacity ≤ heapMaxRequest n + MaxAlignedAllocAlign := by
      unfold nestedChildGrowRequest
      split <;> omega
    have hnewroom : bs.length + 1 ≤ nestedChildNextCapacity capacity bs.length := by
      unfold nestedChildNextCapacity; split <;> omega
    have hnewshape : nestedChildNextCapacity capacity bs.length ≤ 2 * (bs.length + 1) + 8 := by
      unfold nestedChildNextCapacity; split <;> omega
    have hstep := nestedChild_step hAlloc γ s0 value (heapU8WireList values ++ suffix) p data tp brkStart
      capacity bs b ivs hroom hcap (Nat.le_trans hreq hmax) hwf
      (by simpa only [heapU8WireList_cons, List.append_assoc] using hb) hpc hrun hsp
      (by simpa only [heapU8WireList_cons, List.append_assoc] using hx8) hx22 hx0 hcl
    have hstep' := SepWP.mono (heapVecU8_with_steps hstep) (fun _ _ _ _ hp => hp)
      (oom' := fun sf => ⌜NestedChildLoopOom n s0 sf⌝)
      (fun sf R hs ho => by
        simp only [satisfies_pure_sepConj] at ho ⊢
        exact ⟨⟨nestedChildGrowRequest capacity, b.peakCount, hbound, ho.1⟩, ho.2⟩)
    apply MultiPlacedLib.seq_codeLoaded
      (mid := nestedChildPl10.base + (if (heapU8WireList values ++ suffix).length = 0 then 596#64 else 400#64)) hcl
    refine SepWP.weaken_pre (by rw [sepConj_emp]; simp only [heapU8WireList_cons, List.append_assoc]; exact Entails.refl _)
      (heapVecU8_seq_frame (F := emp) hstep' ?_)
    intro sm Q hpcm hrunm hm
    rcases hm with ⟨hsteps, h8m, h22m, h0m, hstablem, data', hwf', hQ⟩
    have hspm := hstablem.1
    apply SepWP.done hpcm hrunm
    intro hclm
    by_cases ht : values = []
    · subst values
      simp only [heapU8WireList_nil, List.nil_append] at hpcm
      refine SepWP.done hpcm hrunm ⟨h8m, by simpa using h22m, h0m, hstablem, data', ?_, ?_⟩
      · simpa only [List.map_cons, List.map_nil, List.length_cons, List.length_nil,
          nestedChildRunCapacity, nestedChildRunBudget] using hwf'
      · apply Entails.trans (by rw [sepConj_emp]; exact hQ)
        simp only [heapU8WireList_cons, heapU8WireList_nil, List.append_nil,
          List.map_cons, List.map_nil, List.length_cons, List.length_nil,
          nestedChildRunCapacity, nestedChildRunBudget]
        sep_entail
    · have hnonzero : (heapU8WireList values ++ suffix).length ≠ 0 := by
        have hv := (heapU8WireList_length values).1
        simp only [List.length_append]
        have hp := List.length_pos_iff.mpr ht
        omega
      simp only [hnonzero, ↓reduceIte] at hpcm
      have hbt : (heapU8WireList values ++ suffix).length < 2^64 := by
        simp only [heapU8WireList_cons, List.length_append] at hb ⊢; omega
      have hpre : Q ∗ emp ⊢ ∃∗ ivsm : List (BitVec 64 × Nat),
          ⌜MallocngNoOrphanMappings ivs ivsm s0.mem sm.mem⌝ ∗
          ((nestedChildLoopMemory J γ sm.sp (p + BitVec.ofNat 64 (heapU8Wire value).length)
            data' (nestedChildNextCapacity capacity bs.length) (bs ++ [value.toBitVec]) (heapU8WireList values ++ suffix) ∗
            MallocngEnv J γ (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement
              (tierCAllocatorPlacement nestedMpl))) tp brkStart (nestedChildNextBudget capacity bs b) ivsm sm) ∗
            pointsToBytesRO p ((heapU8Wire value).map UInt8.toBitVec)) := by
        rw [sepConj_emp]
        apply Entails.trans hQ
        unfold MallocngPostEnv
        simp only [sepExists_sepConj_right]
        apply Entails.sepExists_mono
        intro ivsm
        rw [hspm]
        sep_entail
      apply SepWP.weaken_pre hpre
      apply SepWP.exists_elim
      intro ivsm
      apply SepWP.pure_elim
      intro hno
      have h0next : sm.readReg64 .x0 = sm.readReg64 .x21 := h0m.trans hstablem.2.2.2.1.symm
      have hloop := ih sm (p + BitVec.ofNat 64 (heapU8Wire value).length) data'
        (nestedChildNextCapacity capacity bs.length) (bs ++ [value.toBitVec])
        (nestedChildNextBudget capacity bs b) ivsm ht
        (by simpa only [List.length_append, List.length_singleton] using hnewroom)
        (by simpa only [List.length_append, List.length_singleton] using hnewshape)
        (by simp only [List.length_append, List.length_singleton]
            simp only [List.length_cons] at htotal
            omega)
        (fun _ => hwf') hbt hpcm hrunm (by simpa only [State.spAligned, hspm] using hsp)
        h8m (by simpa only [List.length_append, List.length_singleton] using h22m) h0next hclm
      refine SepWP.mono (SepWP.weaken_pre ?_ (heapVecU8_frame
        (F := pointsToBytesRO p ((heapU8Wire value).map UInt8.toBitVec)) hloop)) ?_ ?_
      · sep_entail
      · intro sf R hpcf hrunf hf
        rcases hf with ⟨R', hloopf, hR⟩
        rcases hloopf with ⟨h8f, h22f, h0f, hstablef, data'', hwf'', hR'⟩
        have hbs : (bs ++ [value.toBitVec]) ++ values.map UInt8.toBitVec =
            bs ++ (value :: values).map UInt8.toBitVec := by simp
        have hlength : (bs ++ [value.toBitVec]).length + values.length =
            bs.length + (value :: values).length := by simp; omega
        have hcursor : (p + BitVec.ofNat 64 (heapU8Wire value).length) +
            BitVec.ofNat 64 (heapU8WireList values).length =
            p + BitVec.ofNat 64 (heapU8WireList (value :: values)).length := by
          simp only [heapU8WireList_cons, List.length_append]; bv_arith
        have hcapEq : nestedChildRunCapacity (nestedChildNextCapacity capacity bs.length)
            (bs ++ [value.toBitVec]).length values.length =
            nestedChildRunCapacity capacity bs.length (value :: values).length := by
          simp only [List.length_append, List.length_cons, List.length_nil, nestedChildRunCapacity]
        refine ⟨h8f, by simpa only [hlength] using h22f, h0f.trans hstablem.2.2.2.1,
          nestedChildLoopStable_trans hstablem hstablef, data'', ?_, ?_⟩
        · simpa only [hbs, hcapEq] using hwf''
        · apply Entails.trans hR
          apply Entails.trans (sepConj_mono_left hR')
          have he := heapVecU8_postEnv_trans J γ
            (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl)))
            tp brkStart (nestedChildRunBudget capacity bs (value :: values) b) ivs ivsm s0 sm sf hno
          rw [hbs, hcursor, hcapEq, hspm]
          change _ ⊢ _
          refine Entails.trans ?_ (Entails.trans (sepConj_mono_right
            (P := nestedChildLoopMemory J γ s0.sp
              (p + BitVec.ofNat 64 (heapU8WireList (value :: values)).length) data''
              (nestedChildRunCapacity capacity bs.length (value :: values).length)
              (bs ++ (value :: values).map UInt8.toBitVec) suffix ∗
              pointsToBytesRO p ((heapU8WireList (value :: values)).map UInt8.toBitVec)) he) ?_)
          all_goals
            simp only [nestedChildRunBudget, heapU8WireList_cons, List.map_append,
              pointsToBytesRO_append, List.length_map]
            sep_entail
      · intro sf R hs ho
        simp only [satisfies_pure_sepConj] at ho ⊢
        exact ⟨nestedChildLoopOom_prefix
          (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _) rfl hsteps ho.1, ho.2⟩

end CaseStudies.AlloyRlp.Proofs
