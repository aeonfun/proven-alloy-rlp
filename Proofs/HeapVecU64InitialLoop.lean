module

public import CaseStudies.AlloyRlp.Proofs.HeapVecU64InitialStep

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Starting with the actual empty RawVec, arbitrary accepted payloads run
first malloc and every real growth cycle, with exact initialized words,
reviewed capacities, budget bounds and no-orphan mapping composition. -/
theorem heapVecU64_initial_growing_loop [RlpHeapPlaced] (h : HeapContext)
    (hAlloc : AllocatorContract h.iface heapMpl) (n : Nat) (hn : n < 2^59)
    (hmax : heapMaxRequest n ≤ MallocngMaxAllocSize)
    (values : List Nat) (bytes : List UInt8) (s0 : State) (p oldData : BitVec 64)
    (ho : decodeUIntItems 8 bytes.length bytes = .ok values)
    (hne : values ≠ []) (htotal : values.length ≤ n)
    (hb : bytes.length < 2^64)
    (hpc : s0.pc = heapPl11.base + 420#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hx8 : s0.readReg64 .x8 = BitVec.ofNat 64 bytes.length)
    (hx22 : s0.readReg64 .x22 = 0#64)
    (hx1 : s0.readReg64 .x1 = s0.readReg64 .x23)
    (hcl : alloyRlpHeapMultiLib.CodeLoaded heapMpl s0.mem) :
    let A := mallocngAddrsOfPlacement (heapAllocatorSparsePlacement heapMpl)
    SepWP (heapPC11.rebase heapPl11.base (fun _ => none)) (heapPl11.base + 692#64) s0
      (heapU64LoopLocals s0.sp p oldData 0 0 bytes.length ∗ inputBytes p bytes ∗
        memRegion (s0.sp - 64#64) 64 ∗ memRegion (s0.sp - 112#64) 48 ∗
        MallocngEnv h.iface h.γ A h.tp h.brkStart h.budget h.dynamicIvs s0 ∗
        stackFrameAt (s0.sp - 112#64) mallocngStackBytes)
      (fun sf Q =>
        sf.readReg64 .x22 = BitVec.ofNat 64 (values.length) ∧
        sf.readReg64 .x1 = s0.readReg64 .x1 ∧ heapU64LoopStable s0 sf ∧
        ∃ (data' : BitVec 64) (capacity' : Nat) (b' : MallocngBudget),
          sf.readReg64 .x24 = data' ∧
          capacity' = tierCVecCapacity 4 0 (values.length) ∧ 0 < capacity' ∧ values.length ≤ capacity' ∧
          capacity' ≤ 2 * (values.length) + 4 ∧ 8 * capacity' ≤ heapMaxRequest n ∧
          HeapBudgetPost h n (8 * capacity') b' ∧
          (MallocngInitBlock h.iface h.γ).pureWf data'
            (8 * capacity', heapU64ValueBytes values) ∧
          (Q ⊢ heapU64LoopMemory h s0.sp (p + BitVec.ofNat 64 bytes.length) data' capacity'
              (values.length) (heapU64ValueBytes values) [] ∗
            inputBytes p bytes ∗
            MallocngPostEnv h.iface h.γ A h.tp h.brkStart b' h.dynamicIvs s0 sf))
      (fun sf => ⌜HeapAllocatorTerminalOom heapMpl h n s0 sf⌝) := by
  dsimp only
  let length : Nat := 0
  let bs : List (BitVec 8) := []
  let ivs := h.dynamicIvs
  cases values with
  | nil => exact False.elim (hne rfl)
  | cons value values =>
    cases bytes with
    | nil => simp [decodeUIntItems] at ho
    | cons first tail =>
      rw [heap_items_cons] at ho
      cases hd : decodeUInt 8 (first :: tail) with
      | error e => simp [hd, Except.bind, Bind.bind] at ho
      | ok pair =>
        rcases pair with ⟨v, consumed⟩
        simp only [hd, Except.bind, Bind.bind] at ho
        cases ht : decodeUIntItems 8 ((first :: tail).drop consumed).length
            ((first :: tail).drop consumed) with
        | error e => simp only [ht, Except.bind, Bind.bind] at ho; cases ho
        | ok vs =>
          simp only [ht, Except.bind, Bind.bind, Except.ok.injEq, List.cons.injEq] at ho
          rcases ho with ⟨hv, hvs⟩
          subst v
          subst vs
          have hp := heap_uint_progress 8 (first :: tail) value consumed hd
          have hstep := heapVecU64_initial_step h hAlloc n s0 first tail value consumed
            p oldData hd hb hpc hrun hsp hx8 hx22 hx1 hcl
          apply MultiPlacedLib.seq_codeLoaded
            (mid := heapPl11.base + (if ((first :: tail).drop consumed).length = 0
              then 692#64 else 420#64)) hcl
          refine SepWP.weaken_pre (by rw [sepConj_emp]; exact Entails.refl _)
            (heapVecU8_seq_frame (F := emp) (heapVecU8_with_steps hstep) ?_)
          intro sm Q hpcm hrunm hm
          rcases hm with ⟨hsteps, h8m, h22m, h1m, hstablem, data', h24m, hwf', hQ⟩
          apply SepWP.done hpcm hrunm
          intro hclm
          let cap' : Nat := 4
          let b' := mallocngAllocBudget true 32 h.budget
          have hpos' : 0 < cap' := by decide
          have hroom' : length + 1 ≤ cap' := by decide
          have hshape' : cap' ≤ 2 * (length + 1) + 4 := by decide
          have hreq' : 8 * cap' ≤ heapMaxRequest n := by unfold heapMaxRequest cap'; omega
          have hbudget' : HeapBudgetPost h n (8 * cap') b' :=
            heapBudgetPost_alloc h n 32 (by decide) hreq'
          have hspm := hstablem.1
          have hcapacity' : cap' = tierCVecCapacity 4 0 (length + 1) := rfl
          by_cases hvalues : values = []
          · subst values
            have hrest := heap_items_empty_success 8 ((first :: tail).drop consumed) ht
            have hconsumed : consumed = (first :: tail).length := by
              have he := congrArg List.length hrest
              simp only [List.length_drop, List.length_nil] at he
              omega
            simp only [hrest, List.length_nil, ↓reduceIte] at hpcm
            apply SepWP.done hpcm hrunm
            refine ⟨by simpa [length, bs, cap'] using h22m, h1m, hstablem, data', cap', b', h24m,
              by simpa [length, bs, cap'] using hcapacity', hpos', by simpa [length, bs, cap'] using hroom', by simpa [length, bs, cap'] using hshape', hreq', hbudget',
              by simpa [length, bs, cap'] using hwf', ?_⟩
            apply Entails.trans (by rw [sepConj_emp]; exact hQ)
            simp only [hconsumed, List.take_length, List.drop_length]
            simp only [heapU64ValueBytes_cons, heapU64ValueBytes_nil, List.append_nil,
              List.length_cons, List.length_nil]
            simp only [length, bs, List.nil_append, Nat.zero_add]
            sep_entail
          · have hrestnz : ((first :: tail).drop consumed).length ≠ 0 := by
              intro he
              have hnil := List.eq_nil_of_length_eq_zero he
              rw [hnil] at ht
              simp only [decodeUIntItems, Except.ok.injEq] at ht
              exact hvalues ht.symm
            simp only [hrestnz, ↓reduceIte] at hpcm
            have hbt : ((first :: tail).drop consumed).length < 2^64 := by
              simp only [List.length_drop, List.length_cons] at *; omega
            have hpre : Q ∗ emp ⊢ ∃∗ ivsm : List (BitVec 64 × Nat),
                ⌜MallocngNoOrphanMappings ivs ivsm s0.mem sm.mem⌝ ∗
                ((heapU64LoopMemory h sm.sp (p + BitVec.ofNat 64 consumed) data' cap'
                  (length + 1) (bs ++ unpack64 (BitVec.ofNat 64 value))
                  ((first :: tail).drop consumed) ∗
                  MallocngEnv h.iface h.γ
                    (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement heapMpl))
                    h.tp h.brkStart b' ivsm sm) ∗
                  inputBytes p ((first :: tail).take consumed)) := by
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
            have hloop := heapVecU64_growing_loop h hAlloc n hn hmax values
              ((first :: tail).drop consumed) sm
              (p + BitVec.ofNat 64 consumed) data' cap' (length + 1)
              (bs ++ unpack64 (BitVec.ofNat 64 value)) b' ivsm ht hvalues hpos' hroom' hshape' hcapacity'
              (by simp only [List.length_cons] at htotal; omega)
              (by simp only [bs, List.length_nil, List.length_append, unpack64_length]; omega) hbudget' hwf' hbt
              hpcm hrunm (by simpa only [State.spAligned, hspm] using hsp) h8m h22m h24m
              (h1m.trans (hx1.trans hstablem.2.2.2.2.1.symm)) hclm
            refine SepWP.mono (SepWP.weaken_pre ?_ (heapVecU8_frame
              (F := inputBytes p ((first :: tail).take consumed)) hloop)) ?_ ?_
            · sep_entail
            · intro sf R hpcf hrunf hf
              rcases hf with ⟨R', hloop, hR⟩
              rcases hloop with ⟨h22f, h1f, hstablef, data'', cap'', b'', h24f,
                hc'', hp'', hr'', hs'', hreq'', hbudget'', hwf'', hR'⟩
              have hbs : (bs ++ unpack64 (BitVec.ofNat 64 value)) ++ heapU64ValueBytes values =
                  bs ++ heapU64ValueBytes (value :: values) := by simp
              have hlength : (length + 1) + values.length = length + (value :: values).length := by
                simp only [List.length_cons]; omega
              have hcursor : (p + BitVec.ofNat 64 consumed) +
                  BitVec.ofNat 64 ((first :: tail).drop consumed).length =
                  p + BitVec.ofNat 64 (first :: tail).length := by
                simp only [List.length_drop]
                bv_arith
              refine ⟨by simpa only [hlength, length, Nat.zero_add] using h22f, h1f.trans h1m,
                heapU64LoopStable_trans hstablem hstablef,
                data'', cap'', b'', h24f, by simpa only [hlength, length, Nat.zero_add] using hc'', hp'', by simpa only [hlength, length, Nat.zero_add] using hr'',
                by simpa only [hlength, length, Nat.zero_add] using hs'', hreq'', hbudget'',
                by simpa only [hbs, bs, List.nil_append, heapU64ValueBytes_cons] using hwf'', ?_⟩
              apply Entails.trans hR
              apply Entails.trans (sepConj_mono_left hR')
              have he := heapVecU8_postEnv_trans h.iface h.γ
                (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement heapMpl)) h.tp h.brkStart
                b'' ivs ivsm s0 sm sf hno
              rw [hbs, hcursor, hspm, hlength]
              refine Entails.trans ?_ (Entails.trans
                (sepConj_mono_right
                  (P := heapU64LoopMemory h s0.sp (p + BitVec.ofNat 64 (first :: tail).length)
                    data'' cap'' (length + (value :: values).length)
                    (bs ++ heapU64ValueBytes (value :: values)) [] ∗ inputBytes p (first :: tail)) he) ?_)
              all_goals
                rw [heapU64_input_split (first :: tail) p consumed hp.2.1]
                simp only [length, bs, List.nil_append, Nat.zero_add]
                sep_entail
            · intro sf R hs hoom
              simp only [satisfies_pure_sepConj] at hoom ⊢
              exact ⟨heapAllocatorTerminalOom_prefix heapMpl h n
                (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _)
                rfl hsteps hno hoom.1, hoom.2⟩

end CaseStudies.AlloyRlp.Proofs
