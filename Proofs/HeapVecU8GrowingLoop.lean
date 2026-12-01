module

public import CaseStudies.AlloyRlp.Proofs.HeapVecU8AllocatedStep
public import CaseStudies.AlloyRlp.Proofs.HeapVecU8Loop

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj Arm64.CType ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Keep a spatial frame across an existential machine postcondition. -/
theorem heapVecU8_frame {P : Program} {target : BitVec 64} {s0 : State}
    {pre F : SepProp} {post : State → SepProp → Prop} {oom : State → SepProp}
    (h : SepWP P target s0 pre post oom) :
    SepWP P target s0 (pre ∗ F)
      (fun sf R => ∃ Q, post sf Q ∧ (R ⊢ Q ∗ F)) oom := by
  apply heapVecU8_seq_frame h
  intro sf Q hpc hr hp
  exact SepWP.done hpc hr ⟨Q, hp, Entails.refl _⟩

/-- The complete canonical item loop with an existing allocation. Capacity
may grow any number of times. Every iteration runs the actual decoder and,
when full, actual grow_one/finish_grow/realloc; ownership, original input,
peak budgets and the no-orphan witness survive the whole execution. -/
theorem heapVecU8_growing_loop [RlpHeapPlaced] (h : HeapContext)
    (hAlloc : AllocatorContract h.iface heapMpl) (n : Nat) (hn : n < 2^59)
    (hmax : heapMaxRequest n ≤ MallocngMaxAllocSize)
    (values : List UInt8) (s0 : State) (p data : BitVec 64)
    (capacity : Nat) (bs : List (BitVec 8)) (b : MallocngBudget)
    (ivs : List (BitVec 64 × Nat))
    (hne : values ≠ []) (hpos : 0 < capacity) (hroom : bs.length ≤ capacity)
    (hshape : capacity ≤ 2 * bs.length + 8) (htotal : bs.length + values.length ≤ n)
    (hbudget : HeapBudgetPost h n capacity b)
    (hwf : (MallocngInitBlock h.iface h.γ).pureWf data (capacity, bs))
    (hb : (heapU8WireList values).length < 2^64)
    (hpc : s0.pc = heapPl12.base + 380#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hx8 : s0.readReg64 .x8 = BitVec.ofNat 64 (heapU8WireList values).length)
    (hx21 : s0.readReg64 .x21 = BitVec.ofNat 64 bs.length)
    (hx1 : s0.readReg64 .x1 = s0.readReg64 .x23)
    (hx2 : s0.readReg64 .x2 = s0.readReg64 .x22)
    (hcl : alloyRlpHeapMultiLib.CodeLoaded heapMpl s0.mem) :
    let A := mallocngAddrsOfPlacement (heapAllocatorSparsePlacement heapMpl)
    SepWP (heapPC12.rebase heapPl12.base (fun _ => none)) (heapPl12.base + 576#64) s0
      (heapU8LoopMemory h s0.sp p data capacity bs (heapU8WireList values) ∗
        MallocngEnv h.iface h.γ A h.tp h.brkStart b ivs s0)
      (fun sf Q =>
        sf.readReg64 .x21 = BitVec.ofNat 64 (bs.length + values.length) ∧
        heapU8LoopStable s0 sf ∧ HeapU8LoopRegs s0 sf ∧
        ∃ (data' : BitVec 64) (capacity' : Nat) (b' : MallocngBudget),
          0 < capacity' ∧ bs.length + values.length ≤ capacity' ∧
          capacity' ≤ 2 * (bs.length + values.length) + 8 ∧ capacity' ≤ heapMaxRequest n ∧
          HeapBudgetPost h n capacity' b' ∧
          (MallocngInitBlock h.iface h.γ).pureWf data'
            (capacity', bs ++ values.map UInt8.toBitVec) ∧
          (Q ⊢ heapU8LoopMemory h s0.sp
            (p + BitVec.ofNat 64 (heapU8WireList values).length) data' capacity'
            (bs ++ values.map UInt8.toBitVec) [] ∗
            pointsToBytesRO p ((heapU8WireList values).map UInt8.toBitVec) ∗
            MallocngPostEnv h.iface h.γ A h.tp h.brkStart b' ivs s0 sf))
      (fun sf => ⌜HeapAllocatorTerminalOom heapMpl h n s0 sf ivs⌝) := by
  dsimp only
  induction values generalizing s0 p data capacity bs b ivs with
  | nil => exact False.elim (hne rfl)
  | cons value values ih =>
    have hitem : bs.length < n := by simp only [List.length_cons] at htotal; omega
    have hstep := heapVecU8_allocated_step h hAlloc n hn hmax s0 value
      (heapU8WireList values) p data capacity bs b ivs hpos hroom hshape hitem hbudget hwf
      (by simpa only [heapU8WireList_cons] using hb) hpc hrun hsp
      (by simpa only [heapU8WireList_cons] using hx8) hx21 hx1 hx2 hcl
    apply MultiPlacedLib.seq_codeLoaded
      (mid := heapPl12.base + (if (heapU8WireList values).length = 0 then 576#64 else 380#64)) hcl
    refine SepWP.weaken_pre (by rw [sepConj_emp]; exact Entails.refl _)
      (heapVecU8_seq_frame (F := emp) (heapVecU8_with_steps hstep) ?_)
    intro sm Q hpcm hrunm hm
    rcases hm with ⟨hsteps, h8m, h21m, hstablem, hregsm, data', cap', b',
      hpos', hroom', hshape', hreq', hbudget', hwf', hQ⟩
    apply SepWP.done hpcm hrunm
    intro hclm
    have hspm := hstablem.2.2.2.1
    by_cases ht : values = []
    · subst values
      simp only [heapU8WireList_nil, List.length_nil, ↓reduceIte] at hpcm
      apply SepWP.done hpcm hrunm
      refine ⟨by simpa only [List.length_cons, List.length_nil] using h21m,
        hstablem, hregsm, data', cap', b', hpos', by simpa using hroom', by simpa using hshape',
        hreq', hbudget', by simpa using hwf', ?_⟩
      apply Entails.trans (by rw [sepConj_emp]; exact hQ)
      simp only [heapU8WireList_cons, heapU8WireList_nil, List.append_nil,
        List.map_cons, List.map_nil]
      sep_entail
    · have hnebytes : (heapU8WireList values).length ≠ 0 := by
        have hv := (heapU8WireList_length values).1
        have hp := List.length_pos_iff.mpr ht
        omega
      simp only [hnebytes, ↓reduceIte] at hpcm
      have hbt : (heapU8WireList values).length < 2^64 := by
        simp only [heapU8WireList_cons, List.length_append] at hb
        omega
      have hpre : Q ∗ emp ⊢ ∃∗ ivsm : List (BitVec 64 × Nat),
          ⌜MallocngNoOrphanMappings ivs ivsm s0.mem sm.mem⌝ ∗
          ((heapU8LoopMemory h sm.sp (p + BitVec.ofNat 64 (heapU8Wire value).length)
            data' cap' (bs ++ [value.toBitVec]) (heapU8WireList values) ∗
            MallocngEnv h.iface h.γ
              (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement heapMpl))
              h.tp h.brkStart b' ivsm sm) ∗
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
      have hloop := ih sm (p + BitVec.ofNat 64 (heapU8Wire value).length) data' cap'
        (bs ++ [value.toBitVec]) b' ivsm ht hpos'
        (by simpa only [List.length_append, List.length_singleton] using hroom')
        (by simpa only [List.length_append, List.length_singleton] using hshape')
        (by simp only [List.length_append, List.length_cons, List.length_nil] at *; omega)
        hbudget' hwf' hbt hpcm hrunm
        (by simpa only [State.spAligned, hspm] using hsp) h8m
        (by simpa only [List.length_append, List.length_singleton] using h21m)
        (hregsm.arg1.trans (hx1.trans hstablem.2.1.symm))
        (hregsm.arg2.trans (hx2.trans hstablem.2.2.2.2.1.symm)) hclm
      refine SepWP.mono (SepWP.weaken_pre ?_ (heapVecU8_frame
        (F := pointsToBytesRO p ((heapU8Wire value).map UInt8.toBitVec)) hloop)) ?_ ?_
      · sep_entail
      · intro sf R hpcf hrunf hf
        rcases hf with ⟨R', hloop, hR⟩
        rcases hloop with ⟨h21f, hstablef, hregsf, data'', cap'', b'', hp'', hr'', hs'', hreq'',
          hbudget'', hwf'', hR'⟩
        have hbs : (bs ++ [value.toBitVec]) ++ values.map UInt8.toBitVec =
            bs ++ (value :: values).map UInt8.toBitVec := by simp
        have hlength : (bs ++ [value.toBitVec]).length + values.length =
            bs.length + (value :: values).length := by simp; omega
        have hcursor : (p + BitVec.ofNat 64 (heapU8Wire value).length) +
            BitVec.ofNat 64 (heapU8WireList values).length =
            p + BitVec.ofNat 64 (heapU8WireList (value :: values)).length := by
          simp only [heapU8WireList_cons, List.length_append]
          bv_arith
        refine ⟨by simpa only [hlength] using h21f,
          heapU8LoopStable_trans hstablem hstablef, heapU8LoopRegs_trans hregsm hregsf,
          data'', cap'', b'', hp'', by simpa only [hlength] using hr'',
          by simpa only [hlength] using hs'', hreq'', hbudget'',
          by simpa only [hbs] using hwf'', ?_⟩
        apply Entails.trans hR
        apply Entails.trans (sepConj_mono_left hR')
        have he := heapVecU8_postEnv_trans h.iface h.γ
          (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement heapMpl)) h.tp h.brkStart
          b'' ivs ivsm s0 sm sf hno
        rw [hbs, hcursor, hspm]
        refine Entails.trans ?_ (Entails.trans
          (sepConj_mono_right
            (P := heapU8LoopMemory h s0.sp
              (p + BitVec.ofNat 64 (heapU8WireList (value :: values)).length)
              data'' cap'' (bs ++ (value :: values).map UInt8.toBitVec) [] ∗
              pointsToBytesRO p ((heapU8WireList (value :: values)).map UInt8.toBitVec)) he) ?_)
        all_goals
          simp only [heapU8WireList_cons, List.map_append, pointsToBytesRO_append, List.length_map]
          sep_entail
      · intro sf R hs ho
        simp only [satisfies_pure_sepConj] at ho ⊢
        exact ⟨heapAllocatorTerminalOom_prefix heapMpl h n
          (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _)
          rfl hsteps hno ho.1, ho.2⟩

end CaseStudies.AlloyRlp.Proofs
