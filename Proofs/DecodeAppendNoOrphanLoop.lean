module

public import CaseStudies.AlloyRlp.Proofs.DecodeAppendSharpNoOrphanRecheck
import all CaseStudies.AlloyRlp.Proofs.DecodeAppendSharpNoOrphanRecheck
public import CaseStudies.AlloyRlp.Proofs.DecodeAppendGrowingBudget
public import CaseStudies.AlloyRlp.Proofs.DecodeAppendBudgetLoop
public import CaseStudies.AlloyRlp.Proofs.HeapVecU8GrowingLoop

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib ProofLib.StdStartup VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- A failed call after an exact finite number of preceding successful
pushes. The full failing budget is the reviewed push-budget recurrence. -/
def AppendNoOrphanLoopOom (mpl : MultiPlacement) (requestBound peakBound capacity length : Nat)
    (budget : MallocngBudget) (ivs : List (BitVec 64 × Nat)) (items : Nat) (s0 sf : State) : Prop :=
  ∃ count, count ≤ items ∧ ∃ request peak,
    request ≤ requestBound ∧ peak ≤ peakBound ∧
    AppendSharpNoOrphanGrowthOom (appendBudgetAfter capacity length budget count) ivs mpl request peak s0 sf

theorem appendSharpNoOrphanGrowthOom_prefix_rel (budget : MallocngBudget)
    {mpl : MultiPlacement} {ivs0 ivsm : List (BitVec 64 × Nat)}
    {request peak : Nat} {P : Program} {s0 sm sf : State}
    (hn : ∀ pc, P.externAt? pc = none) (hsvc : P.svc = allocMallocng)
    (hs : Steps P s0 sm) (hno : MallocngNoOrphanMappings ivs0 ivsm s0.mem sm.mem)
    (ho : AppendSharpNoOrphanGrowthOom budget ivsm mpl request peak sm sf) :
    AppendSharpNoOrphanGrowthOom budget ivs0 mpl request peak s0 sf := by
  rcases ho with ⟨sc, ivsc, hc, hr, hp, he, hpeak, hnext, ho⟩
  exact ⟨sc, ivsc, (appendSharpNoOrphanGrowthOom_prefix_steps hn hsvc hs).trans hc,
    hr, hp, he, hpeak, heapVecU8_noOrphan_trans hno hnext, ho⟩

theorem appendNoOrphanLoopOom_prefix_push [RlpTierCHeapPlaced]
    {bound peak capacity length items tailItems : Nat} {b : MallocngBudget}
    {ivs ivsm : List (BitVec 64 × Nat)} {s0 sm sf : State}
    (hs : Steps ((tchPC0.rebase tchPl0.base (fun _ => none)).withSvc allocMallocng) s0 sm)
    (hno : MallocngNoOrphanMappings ivs ivsm s0.mem sm.mem)
    (hi : tailItems < items)
    (ho : AppendNoOrphanLoopOom tchMpl bound peak (appendPushCapacity capacity length)
      (length + 1) (appendPushBudget capacity length b) ivsm tailItems sm sf) :
    AppendNoOrphanLoopOom tchMpl bound peak capacity length b ivs items s0 sf := by
  rcases ho with ⟨count, hc, request, p, hr, hp, hg⟩
  refine ⟨count + 1, by omega, request, p, hr, hp, ?_⟩
  simpa only [appendBudgetAfter] using
    appendSharpNoOrphanGrowthOom_prefix_rel _
      (by intro pc; rw [Program.withSvc_externAt?]; exact appendCore0_noHooks pc)
      rfl hs hno hg

theorem appendNoOrphanLoopOom_prefix [RlpTierCHeapPlaced]
    {P : Program} {bound peak capacity length items newItems : Nat} {b : MallocngBudget}
    {ivs ivsm : List (BitVec 64 × Nat)} {s0 sm sf : State}
    (hn : ∀ pc, P.externAt? pc = none) (hsvc : P.svc = allocMallocng)
    (hs : Steps P s0 sm) (hno : MallocngNoOrphanMappings ivs ivsm s0.mem sm.mem)
    (hi : items ≤ newItems)
    (ho : AppendNoOrphanLoopOom tchMpl bound peak capacity length b ivsm items sm sf) :
    AppendNoOrphanLoopOom tchMpl bound peak capacity length b ivs newItems s0 sf := by
  rcases ho with ⟨count, hc, request, p, hr, hp, hg⟩
  exact ⟨count, Nat.le_trans hc hi, request, p, hr, hp,
    appendSharpNoOrphanGrowthOom_prefix_rel _ hn hsvc hs hno hg⟩

/-- Arbitrary payload execution with repeated actual growth and a possibly
malformed later child. The only allocator premise is the reviewed contract;
all bounds are explicit internal resource invariants. -/
theorem appendCore_payload_noOrphan [RlpTierCHeapPlaced] (ctx : HeapContext)
    (hAlloc : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl → appendProvedAllocator VerifiedLibraries.Mallocng.Proofs.mallocngIface (appendAllocatorHeapPlacement mpl))
    (bound peakBound fuel : Nat) (s0 : State) (p vec data : BitVec 64)
    (capacity length : Nat) (payload bytes : List UInt8) (b : MallocngBudget)
    (ivs : List (BitVec 64 × Nat))
    (hn : bytes ≠ []) (hf : bytes.length ≤ fuel) (hroom : length ≤ capacity)
    (hc : capacity ≤ bound) (ht : 2 * (length + bytes.length) + 4 ≤ bound)
    (hbound : bound < 2^59) (hmax : 8 * bound ≤ MallocngMaxAllocSize)
    (hpeak : b.peakCount ≤ peakBound) (hlive : b.liveCount + (if capacity = 0 then 2 else 1) ≤ peakBound)
    (hb : bytes.length < 2^64) (hptr : p.toNat + bytes.length ≤ 2^64)
    (hfloor : 32 ≤ s0.sp.toNat) (hpc : s0.pc = tchPl0.base + 340#64)
    (hrun : s0.status = .Running) (hsp : s0.spAligned = true)
    (hx2 : s0.readReg64 .x2 = vec) (hx21 : s0.readReg64 .x21 = vec)
    (hx8 : s0.readReg64 .x8 = BitVec.ofNat 64 bytes.length) (hx19 : s0.readReg64 .x19 = 1#64)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded tchMpl s0.mem) :
    let h := {ctx with iface := VerifiedLibraries.Mallocng.Proofs.mallocngIface}
    SepWP ((tchPC0.rebase tchPl0.base (fun _ => none)).withSvc allocMallocng)
      (tchPl0.base + (if (appendUIntItems bytes.length bytes).error = 0 then 708#64 else 756#64)) s0
      (appendGrowingMemory h s0 p vec data capacity length payload bytes b ivs)
      (appendGrowingPost h s0 p vec data capacity length payload bytes b ivs (appendUIntItems bytes.length bytes))
      (fun sf => ⌜AppendNoOrphanLoopOom tchMpl (8 * bound + MaxAlignedAllocAlign) peakBound
        capacity length b ivs bytes.length s0 sf⌝) := by
  dsimp only
  let h := {ctx with iface := VerifiedLibraries.Mallocng.Proofs.mallocngIface}
  induction fuel generalizing s0 p data capacity length payload bytes b ivs with
  | zero => have hz : bytes.length = 0 := by omega
            exact False.elim (hn (List.eq_nil_of_length_eq_zero hz))
  | succ fuel ih =>
    cases bytes with
    | nil => contradiction
    | cons first tail =>
      cases hd : decodeU64 (first :: tail) with
      | error e =>
        have he0 : e.code ≠ 0 := by cases e <;> simp [DecodeError.code, RlpError.code] <;> split <;> decide
        simp only [List.length_cons, appendUIntItems, hd, he0, ↓reduceIte]
        exact SepWP.mono (AppendSharpNoOrphanRechecked.CaseStudies.AlloyRlp.Proofs.appendCore_growing_error h s0 (first :: tail) payload e p vec data
          capacity length b ivs (by simp) hd hb hptr hfloor hpc hrun hsp hx8 hx19 hcl)
          (fun _ _ _ _ hp => hp) (by wp_close_oom_default)
      | ok result =>
        rcases result with ⟨value, consumed⟩
        have hprogress := heap_uint_progress 8 (first :: tail) value consumed hd
        have hrec := appendUIntItems_cons first tail value consumed hd
        have hstepRaw := AppendSharpNoOrphanRechecked.CaseStudies.AlloyRlp.Proofs.appendCore_child_step ctx hAlloc s0 (first :: tail) payload value consumed
          p vec data capacity length bound peakBound b ivs hd hroom hc ht hbound hmax hpeak hb
          hpc hrun hsp hx2 hx21 hx8 hcl
        have hstep := SepWP.mono hstepRaw (fun _ _ _ _ hq => hq)
          (oom' := fun sf => ⌜AppendNoOrphanLoopOom tchMpl (8 * bound + MaxAlignedAllocAlign)
            peakBound capacity length b ivs (first :: tail).length s0 sf⌝)
          (by
            intro sf R _ ho
            rw [satisfies_pure_sepConj] at ho ⊢
            rcases ho.1 with ⟨request, peak, hr, hp, hg⟩
            exact ⟨⟨0, by omega, request, peak, hr, hp,
              by simpa only [appendBudgetAfter] using hg⟩, ho.2⟩)
        rw [hrec]
        apply MultiPlacedLib.seq_codeLoaded
          (mid := tchPl0.base + (if ((first :: tail).drop consumed).length = 0 then 708#64 else 340#64)) hcl
        refine heapVecU8_seq_frame (F := memRegion (s0.sp + 24#64) 24)
          (heapVecU8_with_steps hstep) ?_
        intro sm Q hpcm hrunm hm
        rcases hm with ⟨hsteps, h8m, hstable, h2m, h19m, h21m, data', hdata', hQ⟩
        apply SepWP.done hpcm hrunm
        intro hclm
        have hspm : sm.sp = s0.sp := hstable.1
        by_cases hnil : (first :: tail).drop consumed = []
        · simp only [hnil, List.length_nil, ↓reduceIte] at hpcm h8m ⊢
          apply SepWP.done hpcm hrunm
          refine ⟨hstable, by simpa [appendUIntItems] using h8m, data', ?_, ?_⟩
          · intro hr
            apply hdata'
            simp only [appendUIntItems, List.length_cons, List.length_nil] at hr
            omega
          · apply Entails.trans (sepConj_mono_left hQ)
            unfold appendGrowingResult
            simp only [appendUIntItems, List.length_cons, List.length_nil, Nat.add_zero,
              appendCapacityAfter, appendBudgetAfter, List.map_cons, List.map_nil,
              List.flatten_cons, List.flatten_nil, List.append_nil]
            rw [memRegion_split (s0.sp + 8#64) 8 8 (by decide),
              memRegion_eight (s0.sp + 8#64), memRegion_eight (s0.sp + 8#64 + 8#64)]
            simp only [sepExists_sepConj_left, sepExists_sepConj_right]
            apply Entails.sepExists_right (0#64)
            apply Entails.sepExists_right (p + BitVec.ofNat 64 consumed)
            sep_entail
        · have hne : ((first :: tail).drop consumed).length ≠ 0 := by
            exact fun he => hnil (List.eq_nil_of_length_eq_zero he)
          simp only [hne, ↓reduceIte] at hpcm
          have hbt : ((first :: tail).drop consumed).length < 2^64 := by
            simp only [List.length_drop] at *; omega
          have hft : ((first :: tail).drop consumed).length ≤ fuel := by
            simp only [List.length_drop, List.length_cons] at *; omega
          have hpn : (p + BitVec.ofNat 64 consumed).toNat = p.toNat + consumed := by
            have hlt : consumed < (first :: tail).length := by
              simp only [List.length_drop] at hne; omega
            bv_arith
          have hpt : (p + BitVec.ofNat 64 consumed).toNat + ((first :: tail).drop consumed).length ≤ 2^64 := by
            rw [hpn]
            simp only [List.length_drop] at *
            omega
          have htakeLen : ((first :: tail).take consumed).length = consumed := by
            simp only [List.length_take, Nat.min_eq_left hprogress.2.1]
          have hwire : (first :: tail).take consumed ++ (first :: tail).drop consumed = first :: tail :=
            List.take_append_drop _ _
          have hsplitInput : inputBytes p (first :: tail) =
              inputBytes p ((first :: tail).take consumed) ∗
                inputBytes (p + BitVec.ofNat 64 consumed) ((first :: tail).drop consumed) := by
            unfold inputBytes
            conv =>
              lhs
              rw [← hwire]
            rw [List.map_append, pointsToBytesRO_append, List.length_map, htakeLen]
          have hpre : Q ∗ memRegion (s0.sp + 24#64) 24 ⊢
              ∃∗ ivsm : List (BitVec 64 × Nat), ⌜MallocngNoOrphanMappings ivs ivsm s0.mem sm.mem⌝ ∗
                (appendGrowingMemory h sm (p + BitVec.ofNat 64 consumed) vec data'
                  (appendPushCapacity capacity length) (length + 1) (payload ++ wordLE value)
                  ((first :: tail).drop consumed) (appendPushBudget capacity length b) ivsm ∗
                  inputBytes p ((first :: tail).take consumed)) := by
            apply Entails.trans (sepConj_mono_left hQ)
            unfold MallocngPostEnv
            simp only [sepExists_sepConj_left, sepExists_sepConj_right]
            apply Entails.sepExists_mono
            intro ivsm
            unfold appendGrowingMemory appendStepMemory
            rw [hsplitInput, hspm]
            sep_entail
          apply SepWP.weaken_pre hpre
          apply SepWP.exists_elim
          intro ivsm
          apply SepWP.pure_elim
          intro hno
          have hbgt := appendPushBudget_live_bound capacity length peakBound b hpeak hlive
          have hnext := ih sm (p + BitVec.ofNat 64 consumed) data'
            (appendPushCapacity capacity length) (length + 1) (payload ++ wordLE value)
            ((first :: tail).drop consumed) (appendPushBudget capacity length b) ivsm hnil hft
            (appendPushCapacity_room capacity length hroom)
            (appendPushCapacity_bound capacity length (first :: tail).length bound hc ht (by simp))
            (by simp only [List.length_drop, List.length_cons] at *; omega)
            hbgt.1 hbgt.2 hbt hpt
            (by simpa only [hspm] using hfloor) hpcm hrunm
            (by simpa only [State.spAligned, hspm] using hsp) h2m h21m h8m (h19m.trans hx19) hclm
          refine SepWP.mono (heapVecU8_frame
            (F := inputBytes p ((first :: tail).take consumed)) hnext) ?_ ?_
          · intro sf R hpcf hrunf hh
            rcases hh with ⟨R', ⟨hstablef, hresult, data'', hdata'', hR'⟩, hR⟩
            refine ⟨appendChildReturnStable_trans hstable hstablef, hresult, data'', ?_, ?_⟩
            · intro hfit
              have hfits : length < capacity := by
                simp only [List.length_cons] at hfit
                omega
              have hcap' : appendPushCapacity capacity length = capacity := by
                simp only [appendPushCapacity, hfits, ↓reduceIte]
              exact (hdata'' (by rw [hcap']; simp only [List.length_cons] at hfit; omega)).trans
                (hdata' hfits)
            · apply Entails.trans hR
              apply Entails.trans (sepConj_mono_left hR')
              unfold appendGrowingResult
              simp only [List.length_cons, appendCapacityAfter, appendBudgetAfter, List.map_cons,
                List.flatten_cons, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm, List.append_assoc, hspm]
              have he := heapVecU8_postEnv_trans h.iface h.γ
                (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (appendAllocatorHeapPlacement tchMpl)))
                h.tp h.brkStart
                (appendBudgetAfter (appendPushCapacity capacity length) (length + 1)
                  (appendPushBudget capacity length b)
                  (appendUIntItems ((first :: tail).drop consumed).length ((first :: tail).drop consumed)).values.length)
                ivs ivsm s0 sm sf hno
              let G := appendRawVec vec data''
                (appendCapacityAfter (appendPushCapacity capacity length) (length + 1)
                  (appendUIntItems ((first :: tail).drop consumed).length ((first :: tail).drop consumed)).values.length)
                (length + ((appendUIntItems ((first :: tail).drop consumed).length
                  ((first :: tail).drop consumed)).values.length + 1)) ∗
                tierCOwnedVec h data'' 8 8
                  (length + ((appendUIntItems ((first :: tail).drop consumed).length
                    ((first :: tail).drop consumed)).values.length + 1))
                  (appendCapacityAfter (appendPushCapacity capacity length) (length + 1)
                    (appendUIntItems ((first :: tail).drop consumed).length ((first :: tail).drop consumed)).values.length)
                  (payload ++ (wordLE value ++
                    ((appendUIntItems ((first :: tail).drop consumed).length
                      ((first :: tail).drop consumed)).values.map wordLE).flatten)) ∗
                inputBytes p ((first :: tail).take consumed) ∗
                inputBytes (p + BitVec.ofNat 64 consumed) ((first :: tail).drop consumed) ∗
                memRegion (s0.sp + 8#64) 16 ∗ memRegion (s0.sp + 24#64) 24 ∗
                memRegion (s0.sp - 64#64) 64 ∗ memRegion (s0.sp - 112#64) 48 ∗
                stackFrameAt (s0.sp - 112#64) mallocngStackBytes
              apply Entails.trans (Q := MallocngPostEnv h.iface h.γ
                (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (appendAllocatorHeapPlacement tchMpl)))
                h.tp h.brkStart
                (appendBudgetAfter (appendPushCapacity capacity length) (length + 1)
                  (appendPushBudget capacity length b)
                  (appendUIntItems ((first :: tail).drop consumed).length ((first :: tail).drop consumed)).values.length)
                ivsm sm sf ∗ G) (by dsimp only [G]; simp only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]; sep_entail)
              apply Entails.trans (sepConj_mono_left he)
              dsimp only [G]
              rw [hsplitInput]
              simp only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]
              simp only [Nat.one_add, appendCapacityAfter, appendBudgetAfter]
              sep_entail
          · intro sf R hs ho
            simp only [satisfies_pure_sepConj] at ho ⊢
            exact ⟨appendNoOrphanLoopOom_prefix_push hsteps hno
              (by simp only [List.length_drop, List.length_cons] at *; omega) ho.1, ho.2⟩

/-- Every actual failed payload-loop call has the exact push-budget recurrence
and historical peaks bounded by the unchanged reviewed resource allowance. -/
theorem appendNoOrphanLoopOom_bounded [RlpTierCHeapPlaced] (h : HeapContext)
    (n original bound capacity length items requestBound peakBound : Nat)
    (b : MallocngBudget) (ivs : List (BitVec 64 × Nat)) (s0 sf : State)
    (hi : AppendBudgetInvariant h n original capacity b)
    (hc : capacity ≤ bound) (ht : 2 * (length + items) + 4 ≤ bound)
    (hr : length ≤ capacity) (hb : 8 * bound ≤ tierCMaxRequest n)
    (ho : AppendNoOrphanLoopOom tchMpl requestBound peakBound capacity length b ivs items s0 sf) :
    ∃ count, count ≤ items ∧
      (appendBudgetAfter capacity length b count).peakCount ≤ tierCPeakCount h n ∧
      (appendBudgetAfter capacity length b count).peakCost ≤ tierCPeakCost h n ∧
      ∃ request peak, request ≤ requestBound ∧ peak ≤ peakBound ∧
        AppendSharpNoOrphanGrowthOom (appendBudgetAfter capacity length b count)
          ivs tchMpl request peak s0 sf := by
  rcases ho with ⟨count, hcount, request, peak, hreq, hpeak, hg⟩
  have hinv := appendBudgetInvariant_after h n original bound capacity length count b hi hc
    (by omega) hr hb
  have hp := appendBudgetInvariant_peaks h n original _ _ hinv
  exact ⟨count, hcount, hp.1, hp.2, request, peak, hreq, hpeak, hg⟩

end CaseStudies.AlloyRlp.Proofs
