module

public import CaseStudies.AlloyRlp.Proofs.NestedVecLoopModel

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Successful arbitrary nested decoding over the actual outer backedge.
The only decoding premise is the independent reviewed item model. All child
and outer allocations, reallocations, descriptor insertions and metadata are
composed, including empty children and the first outer allocation. -/
theorem nestedVec_growing_loop [RlpTierCHeapPlaced] {J : MallocngIface}
    (hAlloc : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl → AllocatorContract J (tierCAllocatorPlacement mpl)) (γ : GhostName)
    (h : HeapContext) (n : Nat) (sInit : State)
    (fuel : Nat) (bytes : List UInt8) (values : List (List UInt8))
    (ho : decodeVecU8Items fuel bytes = .ok values)
    (s0 : State) (children : List (List UInt8 × TierCAllocation))
    (p oldData tp brkStart : BitVec 64) (b : MallocngBudget) (ivs : List (BitVec 64 × Nat))
    (hfit : TierCHeapResourcesFit h n sInit) (hne : bytes ≠ [])
    (htotal : children.length + bytes.length ≤ n) (hb : bytes.length < 2^64)
    (hpc : s0.pc = nestedPl13.base + 396#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hfp : s0.readReg64 .fp = s0.sp + 80#64)
    (hx20 : s0.readReg64 .x20 = 24#64)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem) :
    let A := mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
    let capacity := tierCVecCapacity 4 0 children.length
    let newCapacity := tierCVecCapacity 4 0 (children.length + values.length)
    SepWP (nestedPC13.rebase nestedPl13.base (fun _ => none)) (nestedPl13.base + 528#64) s0
      (nestedVecLoopLocals s0.sp p oldData capacity children.length bytes.length ∗
        memRegion (s0.sp + 48#64) 32 ∗ inputBytes p bytes ∗
        nestedDecodedChildren J γ oldData children ∗ nestedDecodedOuter J γ oldData capacity children.length ∗
        memRegion (s0.sp - 224#64) 224 ∗ stackFrameAt (s0.sp - 224#64) mallocngStackBytes ∗
        MallocngEnv J γ A tp brkStart b ivs s0)
      (fun sf Q => sf.readReg64 .x24 = BitVec.ofNat 64 (children.length + values.length) ∧
        nestedVecLoopStable s0 sf ∧ ∃ (data : BitVec 64) (after : List (List UInt8 × TierCAllocation)),
          after.map Prod.fst = values ∧
          (∀ child ∈ after, child.2.capacity = tierCVecCapacity 8 0 child.1.length ∧
            (child.2.capacity = 0 → child.2.data = 1#64)) ∧
          (Q ⊢ nestedVecLoopLocals s0.sp (p + BitVec.ofNat 64 bytes.length) data newCapacity
              (children.length + values.length) 0 ∗
            memRegion (s0.sp + 48#64) 32 ∗ inputBytes p bytes ∗
            nestedDecodedChildren J γ data (children ++ after) ∗
            nestedDecodedOuter J γ data newCapacity (children.length + values.length) ∗
            memRegion (s0.sp - 224#64) 224 ∗ stackFrameAt (s0.sp - 224#64) mallocngStackBytes ∗
            MallocngPostEnv J γ A tp brkStart (nestedVecRunBudget children.length values b) ivs s0 sf))
      (fun sf => ⌜NestedVecLoopOom s0 sf⌝) := by
  dsimp only
  induction fuel generalizing bytes values s0 children p oldData b ivs with
  | zero =>
    cases bytes with
    | nil => exact False.elim (hne rfl)
    | cons first tail => simp [decodeVecU8Items] at ho
  | succ fuel ih =>
    obtain ⟨value, consumed, rest, hc, ht, rfl⟩ := nestedVec_items_cons fuel bytes values hne ho
    have hp := nestedVec_child_progress bytes value consumed hc
    have hcapbounds := tierCVecCapacity_fresh_bounds 4 (by decide) children.length
    have hcap : 24 * tierCVecCapacity 4 0 children.length < 2^64 := by
      have hm := hfit.1
      change 64 * n + 256 ≤ 0x7fffffffffffeffe at hm
      omega
    have hs := nestedVec_child_step hAlloc γ h n sInit s0 bytes value consumed hc children
      p oldData tp brkStart (tierCVecCapacity 4 0 children.length) b ivs hfit (by omega)
      hcapbounds.1 hcap (by omega) hb hpc hrun hsp hfp hx20 hcl
    dsimp only at hs
    rw [nestedVecNextCapacity_reviewed, nestedVecNextBudget_push] at hs
    have hs' := SepWP.mono (heapVecU8_with_steps hs) (fun _ _ _ _ hp => hp)
      (oom' := fun sf => ⌜NestedVecLoopOom s0 sf⌝)
      (fun sf R _ he => by
        simp only [satisfies_pure_sepConj] at he ⊢
        refine ⟨?_, he.2⟩
        rcases he.1 with he | he
        · rcases he with ⟨request, peak, _, he⟩
          exact ⟨request, peak, he⟩
        · exact ⟨_, _, he⟩)
    apply MultiPlacedLib.seq_codeLoaded
      (mid := nestedPl13.base + (if bytes.length - consumed = 0 then 528#64 else 396#64)) hcl
    refine SepWP.weaken_pre (by rw [sepConj_emp]; exact Entails.refl _)
      (heapVecU8_seq_frame (F := emp) hs' ?_)
    intro sm Q hpcm hrunm hm
    rcases hm with ⟨hsteps, h24m, hstablem, data, childData, hzero, hQ⟩
    let a : TierCAllocation := ⟨childData, tierCVecCapacity 8 0 value.length⟩
    have hspm := hstablem.1
    apply SepWP.done hpcm hrunm
    intro hclm
    by_cases hz : bytes.length - consumed = 0
    · have hdrop : bytes.drop consumed = [] := List.length_eq_zero_iff.mp (by simp [hz])
      have hrest : rest = [] := by simpa only [hdrop, decodeVecU8Items, Except.ok.injEq] using ht.symm
      subst rest
      have hused : consumed = bytes.length := by omega
      simp only [hz, ↓reduceIte] at hpcm
      refine SepWP.done hpcm hrunm ⟨by simpa using h24m, hstablem,
        data, [(value, a)], rfl, ?_, ?_⟩
      · intro child hchild
        simp only [List.mem_singleton] at hchild
        subst child
        exact ⟨rfl, hzero⟩
      · apply Entails.trans (by rw [sepConj_emp]; exact hQ)
        simp only [List.length_cons, List.length_nil, Nat.add_zero, nestedVecRunBudget,
          hused, Nat.sub_self]
        exact Entails.refl _
    · have htail : bytes.drop consumed ≠ [] := by
        intro he
        have hh := congrArg List.length he
        simp only [List.length_drop, List.length_nil] at hh
        exact hz hh
      simp only [hz, ↓reduceIte] at hpcm
      have hpre : Q ∗ emp ⊢ ∃∗ ivsm : List (BitVec 64 × Nat),
          ⌜MallocngNoOrphanMappings ivs ivsm s0.mem sm.mem⌝ ∗
          ((nestedVecLoopLocals sm.sp (p + BitVec.ofNat 64 consumed) data
              (tierCVecCapacity 4 0 (children ++ [(value, a)]).length)
              (children ++ [(value, a)]).length (bytes.drop consumed).length ∗
            memRegion (sm.sp + 48#64) 32 ∗ inputBytes (p + BitVec.ofNat 64 consumed) (bytes.drop consumed) ∗
            nestedDecodedChildren J γ data (children ++ [(value, a)]) ∗
            nestedDecodedOuter J γ data (tierCVecCapacity 4 0 (children ++ [(value, a)]).length)
              (children ++ [(value, a)]).length ∗
            memRegion (sm.sp - 224#64) 224 ∗ stackFrameAt (sm.sp - 224#64) mallocngStackBytes ∗
            MallocngEnv J γ (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement
              (tierCAllocatorPlacement nestedMpl))) tp brkStart
              (nestedVecPushBudget (tierCVecCapacity 4 0 children.length) children.length
                (nestedChildRunBudget 0 [] value b)) ivsm sm) ∗ inputBytes p (bytes.take consumed)) := by
        rw [sepConj_emp]
        apply Entails.trans hQ
        unfold MallocngPostEnv
        simp only [sepExists_sepConj_right]
        apply Entails.sepExists_mono
        intro ivsm
        rw [nestedVec_input_split p bytes consumed hp.2, hspm]
        simp only [List.length_append, List.length_singleton, List.length_drop]
        sep_entail
      apply SepWP.weaken_pre hpre
      apply SepWP.exists_elim
      intro ivsm
      apply SepWP.pure_elim
      intro hno
      have hfpm : sm.readReg64 .fp = sm.sp + 80#64 := by unfold nestedVecLoopStable at hstablem; simp_all
      have h20m : sm.readReg64 .x20 = 24#64 := by unfold nestedVecLoopStable at hstablem; simp_all
      have hl := ih (bytes.drop consumed) rest ht sm (children ++ [(value, a)])
        (p + BitVec.ofNat 64 consumed) data
        (nestedVecPushBudget (tierCVecCapacity 4 0 children.length) children.length
          (nestedChildRunBudget 0 [] value b)) ivsm htail
        (by simp only [List.length_append, List.length_singleton, List.length_drop]; omega)
        (by simp only [List.length_drop]; omega) hpcm hrunm
        (by simpa only [State.spAligned, hspm] using hsp) hfpm h20m hclm
      refine SepWP.mono (SepWP.weaken_pre (by sep_entail)
        (heapVecU8_frame (F := inputBytes p (bytes.take consumed)) hl)) ?_ ?_
      · intro sf R hpcf hrunf hf
        rcases hf with ⟨R', ⟨h24f, hstablef, data', after, hvalues, hshape, hR'⟩, hR⟩
        have hlength : (children ++ [(value, a)]).length + rest.length =
            children.length + (value :: rest).length := by simp; omega
        have hcursor : p + BitVec.ofNat 64 consumed + BitVec.ofNat 64 (bytes.drop consumed).length =
            p + BitVec.ofNat 64 bytes.length := by simp only [List.length_drop]; bv_arith
        refine ⟨by simpa only [hlength] using h24f, nestedVecLoopStable_trans hstablem hstablef,
          data', (value, a) :: after, by simp only [List.map_cons, hvalues], ?_, ?_⟩
        · intro child hchild
          rcases List.mem_cons.mp hchild with rfl | hchild
          · exact ⟨rfl, hzero⟩
          · exact hshape child hchild
        · apply Entails.trans hR
          apply Entails.trans (sepConj_mono_left hR')
          have he := heapVecU8_postEnv_trans J γ
            (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl)))
            tp brkStart (nestedVecRunBudget children.length (value :: rest) b) ivs ivsm s0 sm sf hno
          rw [hcursor, hlength, hspm]
          simp only [List.append_assoc, List.singleton_append]
          refine Entails.trans ?_ (Entails.trans (sepConj_mono_right
            (P := nestedVecLoopLocals s0.sp (p + BitVec.ofNat 64 bytes.length) data'
              (tierCVecCapacity 4 0 (children.length + (value :: rest).length))
              (children.length + (value :: rest).length) 0 ∗
              memRegion (s0.sp + 48#64) 32 ∗ inputBytes p bytes ∗
              nestedDecodedChildren J γ data' (children ++ (value, a) :: after) ∗
              nestedDecodedOuter J γ data' (tierCVecCapacity 4 0 (children.length + (value :: rest).length))
                (children.length + (value :: rest).length) ∗
              memRegion (s0.sp - 224#64) 224 ∗ stackFrameAt (s0.sp - 224#64) mallocngStackBytes) he) ?_)
          all_goals
            rw [nestedVec_input_split p bytes consumed hp.2]
            simp only [nestedVecRunBudget, List.length_append, List.length_singleton]
            sep_entail
      · intro sf R _ he
        simp only [satisfies_pure_sepConj] at he ⊢
        exact ⟨nestedVecLoopOom_prefix
          (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _) rfl hsteps he.1, he.2⟩

end CaseStudies.AlloyRlp.Proofs
