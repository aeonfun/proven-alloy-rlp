module

public import CaseStudies.AlloyRlp.Proofs.TierCVecU64AppendResourceOom

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Arbitrarily many successful iterations of actual Tier C decode_append.
The induction is over the reviewed parser, not a chosen wire representation.
Every initial malloc/repeated realloc and all scalar widths execute, preserving
original input, complete initialized/spare ownership, scratch, exact push
capacity, interleaved budget and transitive no-orphan heap environment. -/
theorem tierCVecU64_append_growing_loop_resources [RlpTierCHeapPlaced] {J : MallocngIface}
    (hAlloc : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl → AllocatorContract J (tierCAllocatorPlacement mpl)) (γ : GhostName)
    (h : HeapContext) (n : Nat) (sInit : State)
    (fuel : Nat) (bytes : List UInt8) (values : List Nat)
    (ho : decodeUIntItems 8 fuel bytes = .ok values)
    (s0 : State) (used : Nat) (bs : List (BitVec 8))
    (vec p oldData tp brkStart : BitVec 64) (b : MallocngBudget) (ivs : List (BitVec 64 × Nat))
    (hfit : TierCFundingResourcesFit h (tierCU64DecodeFundingProfile n) sInit) (hne : bytes ≠ [])
    (hlen : bs.length = 8 * used) (htotal : used + bytes.length ≤ n) (hb : bytes.length < 2^64)
    (hwf : tierCVecCapacity 4 0 used ≠ 0 →
      (MallocngInitBlock J γ).pureWf oldData (8 * tierCVecCapacity 4 0 used, bs))
    (hpc : s0.pc = nestedPl0.base + 340#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx2 : s0.readReg64 .x2 = vec)
    (hx21 : s0.readReg64 .x21 = vec)
    (hx8 : s0.readReg64 .x8 = BitVec.ofNat 64 bytes.length)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem) :
    let A := mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
    let capacity := tierCVecCapacity 4 0 used
    let newCapacity := tierCVecCapacity 4 0 (used + values.length)
    let stored := bs ++ tierCU64AppendValueBytes values
    SepWP (nestedPC0.rebase nestedPl0.base (fun _ => none)) (nestedPl0.base + 708#64) s0
      (tierCU64AppendLocals s0.sp vec p oldData capacity used bytes.length ∗ inputBytes p bytes ∗
        memRegion (s0.sp - 64#64) 64 ∗ memRegion (s0.sp - 112#64) 48 ∗
        tierCU64GrowOld J γ oldData capacity bs ∗ MallocngEnv J γ A tp brkStart b ivs s0 ∗
        stackFrameAt (s0.sp - 112#64) mallocngStackBytes)
      (fun sf Q => tierCU64AppendStable s0 sf ∧ ∃ data : BitVec 64,
        (MallocngInitBlock J γ).pureWf data (8 * newCapacity, stored) ∧
        (Q ⊢ tierCU64AppendLocals s0.sp vec (p + BitVec.ofNat 64 bytes.length) data
            newCapacity (used + values.length) 0 ∗ inputBytes p bytes ∗
          memRegion (s0.sp - 64#64) 64 ∗ memRegion (s0.sp - 112#64) 48 ∗
          (MallocngInitBlock J γ).interp data (8 * newCapacity, stored) ∗
          MallocngPostEnv J γ A tp brkStart (tierCU64AppendRunBudget used bs values b) ivs s0 sf ∗
          stackFrameAt (s0.sp - 112#64) mallocngStackBytes))
      (fun sf => ⌜TierCU64AppendResourceOom J γ tp brkStart used bs values b s0 sf⌝) := by
  dsimp only
  induction fuel generalizing bytes values s0 used bs p oldData b ivs with
  | zero =>
    cases bytes with
    | nil => exact False.elim (hne rfl)
    | cons first tail => simp [decodeUIntItems] at ho
  | succ fuel ih =>
    obtain ⟨value, consumed, rest, hc, ht, rfl⟩ := tierCU64Append_items_cons fuel bytes values hne ho
    have hp := heap_uint_progress 8 bytes value consumed hc
    have hcapbounds := tierCVecCapacity_fresh_bounds 4 (by decide) used
    have hcap : 8 * tierCVecCapacity 4 0 used < 2^64 := by
      have hm := hfit.1
      change 16 * n + 32 ≤ 0x7fffffffffffeffe at hm
      omega
    have hs : SepWP (nestedPC0.rebase nestedPl0.base (fun _ => none))
        (nestedPl0.base + (if (bytes.drop consumed).length = 0 then 708#64 else 340#64)) s0
        (tierCU64AppendLocals s0.sp vec p oldData (tierCVecCapacity 4 0 used) used bytes.length ∗
          inputBytes p bytes ∗ memRegion (s0.sp - 64#64) 64 ∗ memRegion (s0.sp - 112#64) 48 ∗
          tierCU64GrowOld J γ oldData (tierCVecCapacity 4 0 used) bs ∗
          MallocngEnv J γ (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl)))
            tp brkStart b ivs s0 ∗ stackFrameAt (s0.sp - 112#64) mallocngStackBytes)
        (fun sf Q => sf.readReg64 .x8 = BitVec.ofNat 64 (bytes.drop consumed).length ∧
          sf.readReg64 .x22 = BitVec.ofNat 64 used ∧ tierCU64AppendStable s0 sf ∧
          ∃ data : BitVec 64, (MallocngInitBlock J γ).pureWf data
              (8 * tierCU64AppendNextCapacity (tierCVecCapacity 4 0 used) used,
                bs ++ unpack64 (BitVec.ofNat 64 value)) ∧
            (Q ⊢ tierCU64AppendLocals s0.sp vec (p + BitVec.ofNat 64 consumed) data
                (tierCU64AppendNextCapacity (tierCVecCapacity 4 0 used) used) (used + 1)
                (bytes.drop consumed).length ∗ inputBytes p bytes ∗
              memRegion (s0.sp - 64#64) 64 ∗ memRegion (s0.sp - 112#64) 48 ∗
              (MallocngInitBlock J γ).interp data
                (8 * tierCU64AppendNextCapacity (tierCVecCapacity 4 0 used) used,
                  bs ++ unpack64 (BitVec.ofNat 64 value)) ∗
              MallocngPostEnv J γ (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement
                (tierCAllocatorPlacement nestedMpl))) tp brkStart
                (tierCU64AppendNextBudget (tierCVecCapacity 4 0 used) used bs b) ivs s0 sf ∗
              stackFrameAt (s0.sp - 112#64) mallocngStackBytes))
        (fun sf => ⌜TierCAllocatorResourceOom J γ tp brkStart b ivs
          (if tierCVecCapacity 4 0 used = 0 then none else
            some (oldData, 8 * tierCVecCapacity 4 0 used, bs))
          (tierCU64GrowRequest (tierCVecCapacity 4 0 used)) s0 sf⌝) := by
      cases bytes with
      | nil => exact False.elim (hne rfl)
      | cons first tail =>
        exact tierCVecU64_append_step_resources hAlloc γ h n sInit s0 first tail value consumed
          vec p oldData tp brkStart (tierCVecCapacity 4 0 used) used bs b ivs hc hfit
          (by omega) hlen hcapbounds.1 hcap hwf hb hpc hrun hsp hx2 hx21 hx8 hcl
    rw [tierCU64AppendNextCapacity_reviewed] at hs
    have hs' := SepWP.mono (heapVecU8_with_steps hs) (fun _ _ _ _ hp => hp)
      (oom' := fun sf => ⌜TierCU64AppendResourceOom J γ tp brkStart used bs (value :: rest) b s0 sf⌝)
      (fun sf R _ he => by
        simp only [satisfies_pure_sepConj] at he ⊢
        exact ⟨tierCU64AppendResourceOom_first (by simp) he.1, he.2⟩)
    apply MultiPlacedLib.seq_codeLoaded
      (mid := nestedPl0.base + (if (bytes.drop consumed).length = 0 then 708#64 else 340#64)) hcl
    refine SepWP.weaken_pre (by rw [sepConj_emp]; exact Entails.refl _)
      (heapVecU8_seq_frame (F := emp) hs' ?_)
    intro sm Q hpcm hrunm hm
    rcases hm with ⟨hsteps, h8m, _, hstablem, data, hwfm, hQ⟩
    have hspm := hstablem.1
    apply SepWP.done hpcm hrunm
    intro hclm
    by_cases hz : (bytes.drop consumed).length = 0
    · have hdrop : bytes.drop consumed = [] := List.length_eq_zero_iff.mp hz
      have hrest : rest = [] := by simpa only [hdrop, decodeUIntItems, Except.ok.injEq] using ht.symm
      subst rest
      have hused : consumed = bytes.length := by simp only [List.length_drop] at hz; omega
      simp only [hz, ↓reduceIte] at hpcm
      refine SepWP.done hpcm hrunm ⟨hstablem, data, ?_, ?_⟩
      · simpa only [List.length_cons, List.length_nil, Nat.add_zero,
          tierCU64AppendValueBytes_cons, tierCU64AppendValueBytes_nil, List.append_nil] using hwfm
      · apply Entails.trans (by rw [sepConj_emp]; exact hQ)
        simp only [List.length_cons, List.length_nil, Nat.add_zero, tierCU64AppendRunBudget,
          tierCU64AppendValueBytes_cons, tierCU64AppendValueBytes_nil, List.append_nil, hused, hz, List.drop_length, Nat.reduceAdd, List.length_nil]
        exact Entails.refl _
    · have htail : bytes.drop consumed ≠ [] := by
        intro he
        have hh := congrArg List.length he
        simp only [List.length_nil] at hh
        exact hz hh
      simp only [hz, ↓reduceIte] at hpcm
      have hnextpos : tierCVecCapacity 4 0 (used + 1) ≠ 0 := by
        have hn := (tierCVecCapacity_fresh_bounds 4 (by decide) (used + 1)).1
        omega
      have hpre : Q ∗ emp ⊢ ∃∗ ivsm : List (BitVec 64 × Nat),
          ⌜MallocngNoOrphanMappings ivs ivsm s0.mem sm.mem⌝ ∗
          ((tierCU64AppendLocals sm.sp vec (p + BitVec.ofNat 64 consumed) data
              (tierCVecCapacity 4 0 (used + 1)) (used + 1) (bytes.drop consumed).length ∗
            inputBytes (p + BitVec.ofNat 64 consumed) (bytes.drop consumed) ∗
            memRegion (sm.sp - 64#64) 64 ∗ memRegion (sm.sp - 112#64) 48 ∗
            tierCU64GrowOld J γ data (tierCVecCapacity 4 0 (used + 1))
              (bs ++ unpack64 (BitVec.ofNat 64 value)) ∗
            MallocngEnv J γ (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement
              (tierCAllocatorPlacement nestedMpl))) tp brkStart
              (tierCU64AppendNextBudget (tierCVecCapacity 4 0 used) used bs b) ivsm sm ∗
            stackFrameAt (sm.sp - 112#64) mallocngStackBytes) ∗ inputBytes p (bytes.take consumed)) := by
        rw [sepConj_emp]
        apply Entails.trans hQ
        unfold MallocngPostEnv
        simp only [sepExists_sepConj_right, sepExists_sepConj_left]
        apply Entails.sepExists_mono
        intro ivsm
        rw [nestedVec_input_split p bytes consumed hp.2.1, hspm]
        simp only [tierCU64GrowOld, hnextpos, ↓reduceIte]
        rw [pure_sepConj_of_true hwfm]
        try dsimp only [MallocngInitBlock]
        sep_entail
      apply SepWP.weaken_pre hpre
      apply SepWP.exists_elim
      intro ivsm
      apply SepWP.pure_elim
      intro hno
      have h2m : sm.readReg64 .x2 = vec := hstablem.2.2.1.trans hx2
      have h21m : sm.readReg64 .x21 = vec := hstablem.2.2.2.2.1.trans hx21
      have hl := ih (bytes.drop consumed) rest ht sm (used + 1)
        (bs ++ unpack64 (BitVec.ofNat 64 value)) (p + BitVec.ofNat 64 consumed) data
        (tierCU64AppendNextBudget (tierCVecCapacity 4 0 used) used bs b) ivsm htail
        (by simp only [List.length_append, unpack64_length]; omega)
        (by simp only [List.length_drop]; omega) (by simp only [List.length_drop]; omega)
        (fun _ => hwfm) hpcm hrunm (by simpa only [State.spAligned, hspm] using hsp)
        h2m h21m h8m hclm
      refine SepWP.mono (SepWP.weaken_pre (by sep_entail)
        (heapVecU8_frame (F := inputBytes p (bytes.take consumed)) hl)) ?_ ?_
      · intro sf R hpcf hrunf hf
        rcases hf with ⟨R', ⟨hstablef, data', hwff, hR'⟩, hR⟩
        have hlength : used + 1 + rest.length = used + (value :: rest).length := by simp; omega
        have hcursor : p + BitVec.ofNat 64 consumed + BitVec.ofNat 64 (bytes.drop consumed).length =
            p + BitVec.ofNat 64 bytes.length := by simp only [List.length_drop]; bv_arith
        refine ⟨tierCU64AppendStable_trans hstablem hstablef, data', ?_, ?_⟩
        · simpa only [hlength, tierCU64AppendValueBytes_cons, List.append_assoc] using hwff
        · apply Entails.trans hR
          apply Entails.trans (sepConj_mono_left hR')
          have he := heapVecU8_postEnv_trans J γ
            (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl)))
            tp brkStart (tierCU64AppendRunBudget used bs (value :: rest) b) ivs ivsm s0 sm sf hno
          rw [hcursor, hlength, hspm]
          simp only [List.append_assoc]
          refine Entails.trans ?_ (Entails.trans (sepConj_mono_right
            (P := tierCU64AppendLocals s0.sp vec (p + BitVec.ofNat 64 bytes.length) data'
              (tierCVecCapacity 4 0 (used + (value :: rest).length)) (used + (value :: rest).length) 0 ∗
              inputBytes p bytes ∗ memRegion (s0.sp - 64#64) 64 ∗ memRegion (s0.sp - 112#64) 48 ∗
              (MallocngInitBlock J γ).interp data'
                (8 * tierCVecCapacity 4 0 (used + (value :: rest).length),
                  bs ++ tierCU64AppendValueBytes (value :: rest)) ∗
              stackFrameAt (s0.sp - 112#64) mallocngStackBytes) he) ?_)
          all_goals
            rw [nestedVec_input_split p bytes consumed hp.2.1]
            simp only [tierCU64AppendRunBudget, tierCU64AppendValueBytes_cons, List.append_assoc]
            try dsimp only [MallocngInitBlock]
            sep_entail
      · intro sf R _ he
        simp only [satisfies_pure_sepConj] at he ⊢
        exact ⟨tierCU64AppendResourceOom_prefix
          (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _) rfl hsteps (tierCU64AppendResourceOom_cons he.1), he.2⟩

/-- Existing loop outcome, obtained from the exact accepted-prefix resource history. -/
theorem tierCVecU64_append_growing_loop [RlpTierCHeapPlaced] {J : MallocngIface}
    (hAlloc : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl → AllocatorContract J (tierCAllocatorPlacement mpl)) (γ : GhostName)
    (h : HeapContext) (n : Nat) (sInit : State)
    (fuel : Nat) (bytes : List UInt8) (values : List Nat)
    (ho : decodeUIntItems 8 fuel bytes = .ok values)
    (s0 : State) (used : Nat) (bs : List (BitVec 8))
    (vec p oldData tp brkStart : BitVec 64) (b : MallocngBudget) (ivs : List (BitVec 64 × Nat))
    (hfit : TierCFundingResourcesFit h (tierCU64DecodeFundingProfile n) sInit) (hne : bytes ≠ [])
    (hlen : bs.length = 8 * used) (htotal : used + bytes.length ≤ n) (hb : bytes.length < 2^64)
    (hwf : tierCVecCapacity 4 0 used ≠ 0 →
      (MallocngInitBlock J γ).pureWf oldData (8 * tierCVecCapacity 4 0 used, bs))
    (hpc : s0.pc = nestedPl0.base + 340#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx2 : s0.readReg64 .x2 = vec)
    (hx21 : s0.readReg64 .x21 = vec)
    (hx8 : s0.readReg64 .x8 = BitVec.ofNat 64 bytes.length)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem) :
    let A := mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
    let capacity := tierCVecCapacity 4 0 used
    let newCapacity := tierCVecCapacity 4 0 (used + values.length)
    let stored := bs ++ tierCU64AppendValueBytes values
    SepWP (nestedPC0.rebase nestedPl0.base (fun _ => none)) (nestedPl0.base + 708#64) s0
      (tierCU64AppendLocals s0.sp vec p oldData capacity used bytes.length ∗ inputBytes p bytes ∗
        memRegion (s0.sp - 64#64) 64 ∗ memRegion (s0.sp - 112#64) 48 ∗
        tierCU64GrowOld J γ oldData capacity bs ∗ MallocngEnv J γ A tp brkStart b ivs s0 ∗
        stackFrameAt (s0.sp - 112#64) mallocngStackBytes)
      (fun sf Q => tierCU64AppendStable s0 sf ∧ ∃ data : BitVec 64,
        (MallocngInitBlock J γ).pureWf data (8 * newCapacity, stored) ∧
        (Q ⊢ tierCU64AppendLocals s0.sp vec (p + BitVec.ofNat 64 bytes.length) data
            newCapacity (used + values.length) 0 ∗ inputBytes p bytes ∗
          memRegion (s0.sp - 64#64) 64 ∗ memRegion (s0.sp - 112#64) 48 ∗
          (MallocngInitBlock J γ).interp data (8 * newCapacity, stored) ∗
          MallocngPostEnv J γ A tp brkStart (tierCU64AppendRunBudget used bs values b) ivs s0 sf ∗
          stackFrameAt (s0.sp - 112#64) mallocngStackBytes))
      (fun sf => ⌜TierCU64AppendLoopOom s0 sf⌝) := by
  dsimp only
  refine SepWP.mono (tierCVecU64_append_growing_loop_resources hAlloc γ h n sInit fuel bytes values ho s0 used bs vec p oldData tp brkStart b ivs hfit hne hlen htotal hb hwf hpc hrun hsp hx2 hx21 hx8 hcl)
    (fun _ _ _ _ hp => hp) ?_
  intro sf R hs hm
  simp only [satisfies_pure_sepConj] at hm ⊢
  exact ⟨tierCU64AppendResourceOom_forget hm.1, hm.2⟩

end CaseStudies.AlloyRlp.Proofs
