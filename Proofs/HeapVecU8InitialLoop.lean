module

public import CaseStudies.AlloyRlp.Proofs.HeapVecU8GrowingPrefix

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj Arm64.CType ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Start with the actual empty Vec, perform the initial malloc and pending
store, then run any number of real growth iterations. Arbitrary trailing
bytes remain for the next child or the return; no allocation success is assumed. -/
theorem heapVecU8_initial_growing_prefix [RlpHeapPlaced] (h : HeapContext)
    (hAlloc : AllocatorContract h.iface heapMpl) (n : Nat) (hn : n < 2^59)
    (hmax : heapMaxRequest n ≤ MallocngMaxAllocSize)
    (values suffix : List UInt8) (s0 : State) (p oldData : BitVec 64)
    (hne : values ≠ []) (htotal : values.length ≤ n)
    (hb : (heapU8WireList values ++ suffix).length < 2^64)
    (hpc : s0.pc = heapPl12.base + 380#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hx8 : s0.readReg64 .x8 = BitVec.ofNat 64 (heapU8WireList values ++ suffix).length)
    (hx21 : s0.readReg64 .x21 = 0#64)
    (hcl : alloyRlpHeapMultiLib.CodeLoaded heapMpl s0.mem) :
    let A := mallocngAddrsOfPlacement (heapAllocatorSparsePlacement heapMpl)
    SepWP (heapPC12.rebase heapPl12.base (fun _ => none))
      (heapPl12.base + (if suffix.length = 0 then 576#64 else 380#64)) s0
      (heapU8LoopLocals s0.sp p oldData 0 0 (heapU8WireList values ++ suffix).length ∗
        pointsToBytesRO p ((heapU8WireList values ++ suffix).map UInt8.toBitVec) ∗
        memRegion (s0.sp - 64#64) 64 ∗ memRegion (s0.sp - 96#64) 32 ∗
        MallocngEnv h.iface h.γ A h.tp h.brkStart h.budget h.dynamicIvs s0 ∗
        stackFrameAt (s0.sp - 96#64) mallocngStackBytes)
      (fun sf Q =>
        sf.readReg64 .x8 = BitVec.ofNat 64 suffix.length ∧
        sf.readReg64 .x21 = BitVec.ofNat 64 values.length ∧ heapU8LoopStable s0 sf ∧ HeapU8PushRegs s0 sf ∧
        ∃ (data' : BitVec 64) (capacity' : Nat) (b' : MallocngBudget),
          0 < capacity' ∧ values.length ≤ capacity' ∧
          capacity' ≤ 2 * values.length + 8 ∧ capacity' ≤ heapMaxRequest n ∧
          HeapBudgetPost h n capacity' b' ∧
          (MallocngInitBlock h.iface h.γ).pureWf data'
            (capacity', values.map UInt8.toBitVec) ∧
          (Q ⊢ heapU8LoopMemory h s0.sp
            (p + BitVec.ofNat 64 (heapU8WireList values).length) data' capacity'
            (values.map UInt8.toBitVec) suffix ∗
            pointsToBytesRO p ((heapU8WireList values).map UInt8.toBitVec) ∗
            MallocngPostEnv h.iface h.γ A h.tp h.brkStart b' h.dynamicIvs s0 sf))
      (fun sf => ⌜HeapAllocatorTerminalOom heapMpl h n s0 sf⌝) := by
  dsimp only
  cases values with
  | nil => exact False.elim (hne rfl)
  | cons value values =>
    have hreq8 : 8 ≤ heapMaxRequest n := by unfold heapMaxRequest; omega
    have hstep := heapVecU8_item_malloc_push hAlloc h.γ s0 value p oldData h.tp h.brkStart
      (heapU8WireList values ++ suffix) h.budget h.dynamicIvs
      (by simpa only [List.length_nil, Nat.zero_add, List.nil_append, heapU8WireList_cons, List.append_assoc] using hb) hpc hrun hsp hx21
      (by simpa only [List.length_nil, Nat.zero_add, List.nil_append, heapU8WireList_cons, List.append_assoc] using hx8) hcl
    dsimp only at hstep
    apply MultiPlacedLib.seq_codeLoaded
      (mid := heapPl12.base + (if (heapU8WireList values ++ suffix).length = 0 then 576#64 else 380#64)) hcl
    refine SepWP.weaken_pre (by
      rw [sepConj_emp]
      simp only [heapU8WireList_cons, List.append_assoc]
      exact Entails.refl _)
      (heapVecU8_seq_frame (F := emp)
        (SepWP.mono (heapVecU8_with_steps hstep) (fun _ _ _ _ hp => hp) ?_) ?_)
    · intro sf R hs ho
      simp only [satisfies_pure_sepConj] at ho ⊢
      exact ⟨heapU8GrowthOom_export_exact hreq8 (Nat.le_max_left _ _) (Nat.le_max_left _ _) ho.1, ho.2⟩
    · intro sm Q hpcm hrunm hm
      rcases hm with ⟨hsteps, h8m, h21m, h19m, h23m, hfpm, hcleanupm, hpushregsm, data',
        hne', halign', hwrap', haccount, hQ⟩
      let cap' : Nat := 8
      let b' := mallocngAllocBudget true 8 h.budget
      have hstablem : heapU8LoopStable s0 sm := ⟨h19m, h23m, hfpm, hcleanupm⟩
      have hpos' : 0 < cap' := by decide
      have hroom' : 0 + 1 ≤ cap' := by decide
      have hshape' : cap' ≤ 2 * (0 + 1) + 8 := by decide
      have hreq' : cap' ≤ heapMaxRequest n := hreq8
      have hbudget' : HeapBudgetPost h n cap' b' := heapBudgetPost_alloc h n 8 (by decide) hreq8
      have hwf' : (MallocngInitBlock h.iface h.γ).pureWf data' (cap', [value.toBitVec]) :=
        ⟨hne', halign', hwrap', by simp [cap']⟩
      have hQ' : Q ⊢ heapU8LoopMemory h s0.sp
          (p + BitVec.ofNat 64 (heapU8Wire value).length) data' cap' [value.toBitVec]
          (heapU8WireList values ++ suffix) ∗
          pointsToBytesRO p ((heapU8Wire value).map UInt8.toBitVec) ∗
          MallocngPostEnv h.iface h.γ
            (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement heapMpl))
            h.tp h.brkStart b' h.dynamicIvs s0 sm := by
        apply Entails.trans hQ
        unfold heapU8LoopMemory
        rw [List.map_append, pointsToBytesRO_append]
        simp only [List.length_map, List.length_singleton]
        sep_entail
      clear hQ
      have hQ := hQ'
      apply SepWP.done hpcm hrunm
      intro hclm
      have hspm := hstablem.2.2.2.1
      by_cases ht : values = []
      · subst values
        simp only [heapU8WireList_nil, List.nil_append] at hpcm
        apply SepWP.done hpcm hrunm
        refine ⟨h8m, by simpa only [List.length_nil, Nat.zero_add, List.nil_append, List.length_cons, List.length_nil] using h21m,
          hstablem, hpushregsm, data', cap', b', hpos', by simpa using hroom', by simpa using hshape',
          hreq', hbudget', by simpa using hwf', ?_⟩
        apply Entails.trans (by rw [sepConj_emp]; exact hQ)
        simp only [heapU8WireList_cons, heapU8WireList_nil, List.append_nil,
          List.map_cons, List.map_nil]
        sep_entail
      · have hnebytes : (heapU8WireList values ++ suffix).length ≠ 0 := by
          have hv := (heapU8WireList_length values).1
          simp only [List.length_append]
          have hp := List.length_pos_iff.mpr ht
          omega
        simp only [hnebytes, ↓reduceIte] at hpcm
        have hbt : (heapU8WireList values ++ suffix).length < 2^64 := by
          simp only [heapU8WireList_cons, List.length_append] at hb ⊢
          omega
        have hpre : Q ∗ emp ⊢ ∃∗ ivsm : List (BitVec 64 × Nat),
            ⌜MallocngNoOrphanMappings h.dynamicIvs ivsm s0.mem sm.mem⌝ ∗
            ((heapU8LoopMemory h sm.sp (p + BitVec.ofNat 64 (heapU8Wire value).length)
              data' cap' (([] : List (BitVec 8)) ++ [value.toBitVec]) (heapU8WireList values ++ suffix) ∗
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
        have hloop := heapVecU8_growing_prefix h hAlloc n hn hmax values suffix sm (p + BitVec.ofNat 64 (heapU8Wire value).length) data' cap'
          (([] : List (BitVec 8)) ++ [value.toBitVec]) b' ivsm ht hpos'
          (by simpa only [List.length_nil, Nat.zero_add, List.nil_append, List.length_append, List.length_singleton] using hroom')
          (by simpa only [List.length_nil, Nat.zero_add, List.nil_append, List.length_append, List.length_singleton] using hshape')
          (by simp only [List.length_append, List.length_cons, List.length_nil] at *; omega)
          hbudget' hwf' hbt hpcm hrunm
          (by simpa only [List.length_nil, Nat.zero_add, List.nil_append, State.spAligned, hspm] using hsp) h8m
          (by simpa only [List.length_nil, Nat.zero_add, List.nil_append, List.length_append, List.length_singleton] using h21m)
          (hpushregsm.arg1.trans hstablem.2.1.symm)
          (hpushregsm.arg2.trans hstablem.2.2.2.2.1.symm) hclm
        refine SepWP.mono (SepWP.weaken_pre ?_ (heapVecU8_frame
          (F := pointsToBytesRO p ((heapU8Wire value).map UInt8.toBitVec)) hloop)) ?_ ?_
        · sep_entail
        · intro sf R hpcf hrunf hf
          rcases hf with ⟨R', hloop, hR⟩
          rcases hloop with ⟨h8f, h21f, hstablef, hregsf, data'', cap'', b'', hp'', hr'', hs'', hreq'',
            hbudget'', hwf'', hR'⟩
          have hbs : (([] : List (BitVec 8)) ++ [value.toBitVec]) ++ values.map UInt8.toBitVec =
              ([] : List (BitVec 8)) ++ (value :: values).map UInt8.toBitVec := by simp
          have hlength : (([] : List (BitVec 8)) ++ [value.toBitVec]).length + values.length =
              ([] : List (BitVec 8)).length + (value :: values).length := by simp; omega
          have hcursor : (p + BitVec.ofNat 64 (heapU8Wire value).length) +
              BitVec.ofNat 64 (heapU8WireList values).length =
              p + BitVec.ofNat 64 (heapU8WireList (value :: values)).length := by
            simp only [heapU8WireList_cons, List.length_append]
            bv_arith
          refine ⟨h8f, by simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using h21f,
            heapU8LoopStable_trans hstablem hstablef, heapU8PushRegs_resume hpushregsm hregsf,
            data'', cap'', b'', hp'', by simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hr'',
            by simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hs'', hreq'', hbudget'',
            by simpa using hwf'', ?_⟩
          apply Entails.trans hR
          apply Entails.trans (sepConj_mono_left hR')
          have he := heapVecU8_postEnv_trans h.iface h.γ
            (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement heapMpl)) h.tp h.brkStart
            b'' h.dynamicIvs ivsm s0 sm sf hno
          rw [hbs, hcursor, hspm]
          refine Entails.trans ?_ (Entails.trans
            (sepConj_mono_right
              (P := heapU8LoopMemory h s0.sp
                (p + BitVec.ofNat 64 (heapU8WireList (value :: values)).length)
                data'' cap'' (([] : List (BitVec 8)) ++ (value :: values).map UInt8.toBitVec) suffix ∗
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
