module

public import CaseStudies.AlloyRlp.Proofs.HeapVecU64AllocatedStep
public import CaseStudies.AlloyRlp.Proofs.HeapVecU8GrowingLoop
public import CaseStudies.AlloyRlp.Proofs.VecHeapCapacity

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

def heapU64ValueBytes (values : List Nat) : List (BitVec 8) :=
  values.flatMap fun v => unpack64 (BitVec.ofNat 64 v)

@[simp] theorem heapU64ValueBytes_nil : heapU64ValueBytes [] = [] := rfl
@[simp] theorem heapU64ValueBytes_cons (v : Nat) (vs : List Nat) :
    heapU64ValueBytes (v :: vs) = unpack64 (BitVec.ofNat 64 v) ++ heapU64ValueBytes vs := rfl

theorem heapU64ValueBytes_length (vs : List Nat) : (heapU64ValueBytes vs).length = 8 * vs.length := by
  induction vs with
  | nil => rfl
  | cons v vs ih => simp only [heapU64ValueBytes_cons, List.length_append, unpack64_length,
      List.length_cons, ih]; omega

/-- Arbitrary successful payloads execute the actual u64 loop through any
number of real reallocations. Initialized bytes, the borrowed input, capacity
and budget invariants, and the exact no-orphan mapping witness compose. -/
theorem heapVecU64_growing_loop [RlpHeapPlaced] (h : HeapContext)
    (hAlloc : AllocatorContract h.iface heapMpl) (n : Nat) (hn : n < 2^59)
    (hmax : heapMaxRequest n ≤ MallocngMaxAllocSize)
    (values : List Nat) (bytes : List UInt8) (s0 : State) (p data : BitVec 64)
    (capacity length : Nat) (bs : List (BitVec 8)) (b : MallocngBudget)
    (ivs : List (BitVec 64 × Nat))
    (ho : decodeUIntItems 8 bytes.length bytes = .ok values)
    (hne : values ≠ []) (hpos : 0 < capacity) (hroom : length ≤ capacity)
    (hshape : capacity ≤ 2 * length + 4)
    (hcapacity : capacity = tierCVecCapacity 4 0 length) (htotal : length + values.length ≤ n)
    (hbytes : bs.length = 8 * length)
    (hbudget : HeapBudgetPost h n (8 * capacity) b)
    (hwf : (MallocngInitBlock h.iface h.γ).pureWf data (8 * capacity, bs))
    (hb : bytes.length < 2^64)
    (hpc : s0.pc = heapPl11.base + 420#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hx8 : s0.readReg64 .x8 = BitVec.ofNat 64 bytes.length)
    (hx22 : s0.readReg64 .x22 = BitVec.ofNat 64 length)
    (hx24 : s0.readReg64 .x24 = data)
    (hx1 : s0.readReg64 .x1 = s0.readReg64 .x23)
    (hcl : alloyRlpHeapMultiLib.CodeLoaded heapMpl s0.mem) :
    let A := mallocngAddrsOfPlacement (heapAllocatorSparsePlacement heapMpl)
    SepWP (heapPC11.rebase heapPl11.base (fun _ => none)) (heapPl11.base + 692#64) s0
      (heapU64LoopMemory h s0.sp p data capacity length bs bytes ∗
        MallocngEnv h.iface h.γ A h.tp h.brkStart b ivs s0)
      (fun sf Q =>
        sf.readReg64 .x22 = BitVec.ofNat 64 (length + values.length) ∧
        sf.readReg64 .x1 = s0.readReg64 .x1 ∧ heapU64LoopStable s0 sf ∧
        ∃ (data' : BitVec 64) (capacity' : Nat) (b' : MallocngBudget),
          sf.readReg64 .x24 = data' ∧
          capacity' = tierCVecCapacity 4 0 (length + values.length) ∧ 0 < capacity' ∧ length + values.length ≤ capacity' ∧
          capacity' ≤ 2 * (length + values.length) + 4 ∧ 8 * capacity' ≤ heapMaxRequest n ∧
          HeapBudgetPost h n (8 * capacity') b' ∧
          (MallocngInitBlock h.iface h.γ).pureWf data'
            (8 * capacity', bs ++ heapU64ValueBytes values) ∧
          (Q ⊢ heapU64LoopMemory h s0.sp (p + BitVec.ofNat 64 bytes.length) data' capacity'
              (length + values.length) (bs ++ heapU64ValueBytes values) [] ∗
            inputBytes p bytes ∗
            MallocngPostEnv h.iface h.γ A h.tp h.brkStart b' ivs s0 sf))
      (fun sf => ⌜HeapAllocatorTerminalOom heapMpl h n s0 sf ivs⌝) := by
  dsimp only
  induction values generalizing bytes s0 p data capacity length bs b ivs with
  | nil => exact False.elim (hne rfl)
  | cons value values ih =>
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
          have hitem : length < n := by simp only [List.length_cons] at htotal; omega
          have hstep := heapVecU64_allocated_step h hAlloc n hn hmax s0 first tail value consumed
            p data capacity length bs b ivs hd hpos hroom hshape hitem hbytes hbudget hwf
            hb hpc hrun hsp hx8 hx22 hx24 hx1 hcl
          apply MultiPlacedLib.seq_codeLoaded
            (mid := heapPl11.base + (if ((first :: tail).drop consumed).length = 0
              then 692#64 else 420#64)) hcl
          refine SepWP.weaken_pre (by rw [sepConj_emp]; exact Entails.refl _)
            (heapVecU8_seq_frame (F := emp) (heapVecU8_with_steps hstep) ?_)
          intro sm Q hpcm hrunm hm
          rcases hm with ⟨hsteps, h8m, h22m, h1m, hstablem, data', cap', b', h24m,
            hcapEq, hpos', hroom', hshape', hreq', hbudget', hwf', hQ⟩
          apply SepWP.done hpcm hrunm
          intro hclm
          have hspm := hstablem.1
          have hcapacity' : cap' = tierCVecCapacity 4 0 (length + 1) := by
            rw [tierCVecCapacity_fresh_step, ← hcapacity]
            simpa only [Nat.max_comm] using hcapEq
          by_cases hvalues : values = []
          · subst values
            have hrest := heap_items_empty_success 8 ((first :: tail).drop consumed) ht
            have hconsumed : consumed = (first :: tail).length := by
              have he := congrArg List.length hrest
              simp only [List.length_drop, List.length_nil] at he
              omega
            simp only [hrest, List.length_nil, ↓reduceIte] at hpcm
            apply SepWP.done hpcm hrunm
            refine ⟨by simpa using h22m, h1m, hstablem, data', cap', b', h24m,
              by simpa using hcapacity', hpos', by simpa using hroom', by simpa using hshape', hreq', hbudget',
              by simpa using hwf', ?_⟩
            apply Entails.trans (by rw [sepConj_emp]; exact hQ)
            simp only [hconsumed, List.take_length, List.drop_length]
            simp only [heapU64ValueBytes_cons, heapU64ValueBytes_nil, List.append_nil,
              List.length_cons, List.length_nil]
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
            have hloop := ih ((first :: tail).drop consumed) sm
              (p + BitVec.ofNat 64 consumed) data' cap' (length + 1)
              (bs ++ unpack64 (BitVec.ofNat 64 value)) b' ivsm ht hvalues hpos' hroom' hshape' hcapacity'
              (by simp only [List.length_cons] at htotal; omega)
              (by simp only [List.length_append, unpack64_length]; omega) hbudget' hwf' hbt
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
              refine ⟨by simpa only [hlength] using h22f, h1f.trans h1m,
                heapU64LoopStable_trans hstablem hstablef,
                data'', cap'', b'', h24f, by simpa only [hlength] using hc'', hp'', by simpa only [hlength] using hr'',
                by simpa only [hlength] using hs'', hreq'', hbudget'',
                by simpa only [hbs] using hwf'', ?_⟩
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
                sep_entail
            · intro sf R hs hoom
              simp only [satisfies_pure_sepConj] at hoom ⊢
              exact ⟨heapAllocatorTerminalOom_prefix heapMpl h n
                (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _)
                rfl hsteps hno hoom.1, hoom.2⟩

end CaseStudies.AlloyRlp.Proofs
