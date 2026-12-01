module

public import CaseStudies.AlloyRlp.Proofs.NestedVecInputBudget

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

def nestedInputBorrowed (record : BitVec 64) : List (List UInt8 × BitVec 64) → SepProp
  | [] => emp
  | (values, input) :: rest =>
    nestedInputBorrowedChild record input values ∗ nestedInputBorrowed (record + 16#64) rest

def nestedInputCopied (J : MallocngIface) (γ : GhostName)
    (record : BitVec 64) : List (List UInt8 × BitVec 64) → SepProp
  | [] => emp
  | (values, data) :: rest =>
    nestedInputCopiedChild J γ record data values ∗ nestedInputCopied J γ (record + 24#64) rest

/-- The exact failing child and peak budget, after some actual prefix of the
copy loop. The witness is an actual stock malloc entry, not a null-return model. -/
def NestedInputLoopOom [RlpTierCHeapPlaced] (values : List (List UInt8))
    (b : MallocngBudget) (s0 sf : State) : Prop :=
  ∃ before value after, values = before ++ value :: after ∧
    NestedInputMallocOom value.length (nestedInputBudget before b).peakCount s0 sf

theorem nestedInputLoopOom_prefix [RlpTierCHeapPlaced] {values : List (List UInt8)}
    {b : MallocngBudget} {s0 sm sf : State}
    (hs : Steps (nestedPC9.rebase nestedPl9.base (fun _ => none)) s0 sm)
    (ho : NestedInputLoopOom values b sm sf) : NestedInputLoopOom values b s0 sf := by
  rcases ho with ⟨before, value, after, heq, hf⟩
  exact ⟨before, value, after, heq, nestedInputMallocOom_prefix hs hf⟩

/-- Arbitrarily many actual child-copy iterations, with empty children mixed
freely among nonempty children. All sources remain borrowed, each exact owned
copy and descriptor is retained, and no-orphan heap witnesses compose across
all stock malloc calls. This internal theorem retains the exact OOM witness. -/
theorem nestedInput_loop [RlpTierCHeapPlaced] {J : MallocngIface}
    (hAlloc : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl → AllocatorContract J (tierCAllocatorPlacement mpl)) (γ : GhostName)
    (s0 : State) (children : List (List UInt8 × BitVec 64))
    (borrowed record tp brkStart : BitVec 64) (b : MallocngBudget)
    (ivs : List (BitVec 64 × Nat)) (hne : children ≠ []) (hb : 24 * children.length < 2^64)
    (hchildren : ∀ child ∈ children,
      child.1.length < 2^63 ∧ child.1.length ≤ MallocngMaxAllocSize)
    (hpc : s0.pc = nestedPl9.base + 136#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hx26 : s0.readReg64 .x26 = BitVec.ofNat 64 children.length)
    (hx27 : s0.readReg64 .x27 = record + 16#64)
    (hx28 : s0.readReg64 .x28 = borrowed + 8#64)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem) :
    let A := mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
    SepWP (nestedPC9.rebase nestedPl9.base (fun _ => none)) (nestedPl9.base + 232#64) s0
      (nestedInputBorrowed borrowed children ∗ memRegion record (24 * children.length) ∗
        MallocngEnv J γ A tp brkStart b ivs s0 ∗ stackFrameAt s0.sp mallocngStackBytes)
      (fun sf Q => sf.readReg64 .x26 = 0#64 ∧
        sf.readReg64 .x27 = record + 16#64 + BitVec.ofNat 64 (24 * children.length) ∧
        sf.readReg64 .x28 = borrowed + 8#64 + BitVec.ofNat 64 (16 * children.length) ∧
        nestedInputLoopStable s0 sf ∧
        ∃ copies : List (List UInt8 × BitVec 64), copies.map Prod.fst = children.map Prod.fst ∧
          (Q ⊢ nestedInputBorrowed borrowed children ∗ nestedInputCopied J γ record copies ∗
            MallocngPostEnv J γ A tp brkStart (nestedInputBudget (children.map Prod.fst) b) ivs s0 sf ∗
            stackFrameAt s0.sp mallocngStackBytes))
      (fun sf => ⌜NestedInputLoopOom (children.map Prod.fst) b s0 sf⌝) := by
  dsimp only
  induction children generalizing s0 borrowed record b ivs with
  | nil => exact False.elim (hne rfl)
  | cons child rest ih =>
    obtain ⟨values, input⟩ := child
    have hchild := hchildren (values, input) (by simp)
    have hpos : 0 < ((values, input) :: rest).length := by simp
    have hs := nestedInput_step hAlloc γ s0 values input borrowed record tp brkStart
      ((values, input) :: rest).length b ivs hchild.1 hchild.2 hpos (by omega)
      hpc hrun hsp hx26 hx27 hx28 hcl
    dsimp only at hs
    have hs' : SepWP _ _ _ _ _
        (fun sf => ⌜NestedInputLoopOom (((values, input) :: rest).map Prod.fst) b s0 sf⌝) :=
      SepWP.mono (heapVecU8_with_steps hs) (fun _ _ _ _ hf => hf) (by
        intro sf R hsteps ho
        simp only [satisfies_pure_sepConj] at ho ⊢
        exact ⟨⟨[], values, rest.map Prod.fst, rfl, ho.1⟩, ho.2⟩)
    have hsize : 24 * ((values, input) :: rest).length = 24 + 24 * rest.length := by simp; omega
    apply MultiPlacedLib.seq_codeLoaded
      (mid := nestedPl9.base + (if ((values, input) :: rest).length = 1 then 232#64 else 136#64)) hcl
    refine SepWP.weaken_pre ?_ (heapVecU8_seq_frame
      (F := nestedInputBorrowed (borrowed + 16#64) rest ∗
        memRegion (record + 24#64) (24 * rest.length)) hs' ?_)
    · rw [hsize, memRegion_split record 24 (24 * rest.length) (by omega)]
      simp only [nestedInputBorrowed]
      sep_entail
    · intro sm Q hpcm hrunm hm
      rcases hm with ⟨hsteps, h26m, h27m, h28m, hstablem, data, hQ⟩
      apply SepWP.done hpcm hrunm
      intro hclm
      by_cases ht : rest = []
      · subst rest
        simp only [List.length_cons, List.length_nil, Nat.reduceAdd, ↓reduceIte] at hpcm
        apply SepWP.done hpcm hrunm
        refine ⟨by simpa using h26m, ?_, ?_, hstablem, [(values, data)], rfl, ?_⟩
        · rw [h27m]; simp only [List.length_cons, List.length_nil]; bv_arith
        · rw [h28m]; simp only [List.length_cons, List.length_nil]; bv_arith
        · apply Entails.trans (sepConj_mono_left hQ)
          simp only [nestedInputBorrowed, nestedInputCopied, nestedInputBudget,
            List.map_cons, List.map_nil, nestedInputBorrowedChild, Prod.fst,
            List.length_nil, Nat.mul_zero, memRegion_zero, sepConj_emp, emp_sepConj]
          sep_entail
      · have hrest := List.length_pos_iff.mpr ht
        have hnot : ((values, input) :: rest).length ≠ 1 := by simp only [List.length_cons]; omega
        simp only [hnot, ↓reduceIte] at hpcm
        have hpre : Q ∗ (nestedInputBorrowed (borrowed + 16#64) rest ∗
            memRegion (record + 24#64) (24 * rest.length)) ⊢
            ∃∗ ivsm : List (BitVec 64 × Nat),
              ⌜MallocngNoOrphanMappings ivs ivsm s0.mem sm.mem⌝ ∗
              ((nestedInputBorrowed (borrowed + 16#64) rest ∗
                memRegion (record + 24#64) (24 * rest.length) ∗
                MallocngEnv J γ (mallocngAddrsOfPlacement
                  (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))) tp brkStart
                  (nestedInputNextBudget values b) ivsm sm ∗ stackFrameAt sm.sp mallocngStackBytes) ∗
                (nestedInputBorrowedChild borrowed input values ∗
                  nestedInputCopiedChild J γ record data values)) := by
          apply Entails.trans (sepConj_mono_left hQ)
          unfold MallocngPostEnv
          simp only [sepExists_sepConj_left, sepExists_sepConj_right]
          apply Entails.sepExists_mono
          intro ivsm
          rw [hstablem.1]
          sep_entail
        apply SepWP.weaken_pre hpre
        apply SepWP.exists_elim
        intro ivsm
        apply SepWP.pure_elim
        intro hno
        have hloop := ih sm (borrowed + 16#64) (record + 24#64)
          (nestedInputNextBudget values b) ivsm ht
          (by simp only [List.length_cons] at hb; omega)
          (fun child hc => hchildren child (List.mem_cons_of_mem _ hc)) hpcm hrunm
          (by simpa only [State.spAligned, hstablem.1] using hsp)
          (by simpa only [List.length_cons, Nat.add_sub_cancel] using h26m)
          (by rw [h27m]; bv_arith) (by rw [h28m]; bv_arith) hclm
        refine SepWP.mono (heapVecU8_frame hloop
          (F := nestedInputBorrowedChild borrowed input values ∗
            nestedInputCopiedChild J γ record data values)) ?_ ?_
        · intro sf R hpcf hrunf hf
          rcases hf with ⟨R', ⟨h26f, h27f, h28f, hstablef, copies, hvalues, hR'⟩, hR⟩
          refine ⟨h26f, ?_, ?_, nestedInputLoopStable_trans hstablem hstablef,
            (values, data) :: copies, by simp only [List.map_cons, Prod.fst, hvalues], ?_⟩
          · rw [h27f]; simp only [List.length_cons]; bv_arith
          · rw [h28f]; simp only [List.length_cons]; bv_arith
          · apply Entails.trans hR
            apply Entails.trans (sepConj_mono_left hR')
            have henv := heapVecU8_postEnv_trans J γ
              (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl)))
              tp brkStart (nestedInputBudget (rest.map Prod.fst) (nestedInputNextBudget values b))
              ivs ivsm s0 sm sf hno
            apply Entails.trans (sepConj_mono_left
              (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left henv))))
            simp only [nestedInputBorrowed, nestedInputCopied, nestedInputBudget, List.map_cons, Prod.fst]
            rw [hstablem.1]
            sep_entail
        · intro sf R hsf ho
          simp only [satisfies_pure_sepConj] at ho ⊢
          rcases ho.1 with ⟨before, value, after, heq, hf⟩
          refine ⟨⟨values :: before, value, after, ?_, nestedInputMallocOom_prefix hsteps hf⟩, ho.2⟩
          simpa only [List.cons_append, List.map_cons, Prod.fst] using congrArg (List.cons values) heq

end CaseStudies.AlloyRlp.Proofs
