module

public import CaseStudies.AlloyRlp.Proofs.HeapAllocatorSealed
public import ProofLib.Hoare.Safety
public import CaseStudies.AlloyRlp.Testing.StaleTierBTargets

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

/-! The sealed-interface diagnostic does not by itself refute the decoder:
the authorized terminal OOM alternative must also be accounted for. These
lemmas characterize that remaining alternative using actual machine steps.
They are diagnostic implications, never premises of a decoder proof. -/

/-- In the extra mode a nonempty successful result has exactly one permitted
outcome: terminal allocator OOM. In particular, changing the ghost chosen
inside a call cannot supply the caller's impossible allocation token. -/
theorem sealed_heap_outcome_iff_oom (J : MallocngIface) (mpl : MultiPlacement)
    (h : HeapContext) (args : CallMemory → List (Reg × BitVec 64))
    (bytes initial : List UInt8) (width : Nat) (result : HeapResult)
    (m : CallMemory) (R : SepProp) (s0 sf : State)
    (he : result.error = 0) (hn : 0 < result.length) :
    SubroutineOutcome
      (alloyRlpHeapMultiLib.withCodeLoaded mpl
        (Testing.staleHeapCallSpec mpl { h with iface := sealedIface J, γ := 0 }
          args bytes initial width result)) m R s0 sf ↔
      sf.status = .OutOfMemory ∧
        Testing.StaleHeapAllocatorTerminalOom mpl h bytes.length s0 sf ∧ (sf.mem ⊨ R) := by
  constructor
  · intro ho
    rcases ho with ⟨_, _, hp⟩ | ⟨_, hp⟩ | ⟨_, _, hp⟩ | ⟨hs, hp⟩
    · have hf := Satisfies.mono
        (sepConj_mono_left (sealed_post_false J mpl h args bytes initial width result m s0 sf he hn)) hp
      simp only [pure_false_sepConj, satisfies_pure] at hf
    · simp [MultiPlacedLib.withCodeLoaded, Testing.staleHeapCallSpec, heapCallSpec] at hp
    · simp [MultiPlacedLib.withCodeLoaded, Testing.staleHeapCallSpec, heapCallSpec] at hp
    · change sf.mem ⊨ ⌜Testing.StaleHeapAllocatorTerminalOom mpl h bytes.length s0 sf⌝ ∗ R at hp
      exact ⟨hs, by simpa only [satisfies_pure_sepConj] using hp⟩
  · rintro ⟨hs, ho, hR⟩
    right; right; right
    refine ⟨hs, ?_⟩
    change sf.mem ⊨ ⌜Testing.StaleHeapAllocatorTerminalOom mpl h bytes.length s0 sf⌝ ∗ R
    simpa only [satisfies_pure_sepConj] using And.intro ho hR

/-- Applying an exact reviewed triple to a sealed caller forces an actual
OOM execution, not merely a capacity inequality or an abstract outcome. The
ordinary zero-budget caller is transformed in the same machine state. -/
theorem sealed_heap_ok_forces_oom (mpl : MultiPlacement) (h : HeapContext)
    (hf : MallocngIfaceFacts h.iface)
    (args : CallMemory → List (Reg × BitVec 64)) (bytes initial : List UInt8)
    (width : Nat) (result : HeapResult) (m : CallMemory) (s0 : State) (R : SepProp)
    (P : Program) (entry : BitVec 64)
    (hok : subroutine_ok P entry
      (alloyRlpHeapMultiLib.withCodeLoaded mpl
        (Testing.staleHeapCallSpec mpl { h with iface := sealedIface h.iface, γ := 0 }
          args bytes initial width result)))
    (hb : h.budget = mallocngZeroBudget) (hi : h.dynamicIvs = [])
    (he : result.error = 0) (hn : 0 < result.length)
    (hpc : s0.pc = entry) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hP : P.CodeLoaded s0.mem)
    (hc : alloyRlpHeapMultiLib.CodeLoaded mpl s0.mem)
    (hm : s0.mem ⊨ (Testing.staleHeapCallSpec mpl h args bytes initial width result).pre m s0 ∗ R) :
    ∃ sf, Steps P s0 sf ∧ sf.status = .OutOfMemory ∧
      Testing.StaleHeapAllocatorTerminalOom mpl h bytes.length s0 sf := by
  have hp := sealed_pre_of_reviewed mpl h hf args bytes initial width result m s0 R hb hi hc hm
  have hp' : s0.mem ⊨
      (alloyRlpHeapMultiLib.withCodeLoaded mpl
        (Testing.staleHeapCallSpec mpl { h with iface := sealedIface h.iface, γ := 0 }
          args bytes initial width result)).pre m s0 ∗
        (h.iface.MallocngCore h.γ (heapMallocngAddrs mpl) h.brkStart s0.brk
          h.budget h.dynamicIvs ∗ R) := by
    simpa [MultiPlacedLib.withCodeLoaded, Testing.staleHeapCallSpec, hc] using hp
  obtain ⟨sf, hs, ho⟩ := reaches_outcome_iff.1
    (subroutine_ok_iff.1 hok m _ s0 hpc hrun hp' hsp) hP
  have hout := (sealed_heap_outcome_iff_oom h.iface mpl h args bytes initial width result
    m _ s0 sf he hn).1 ho
  exact ⟨sf, hs, hout.1, hout.2.1⟩

/-- Determinism prevents a reachable non-OOM terminal state from coexisting
with any terminal OOM run. A normal return alone is insufficient here:
`Steps` can continue into the caller after RET. -/
theorem heap_no_oom_of_terminal {P : Program} {s0 st : State}
    (ht : Steps P s0 st) (hn : st.status ≠ .Running)
    (ho : st.status ≠ .OutOfMemory) :
    ¬ ∃ sf, Steps P s0 sf ∧ sf.status = .OutOfMemory := by
  rintro ⟨sf, hs, hf⟩
  rcases ProofLib.Steps.compare ht hs with h | h
  · cases h with
    | refl => exact ho hf
    | step hh _ => exact hn hh.status_running
  · cases h with
    | refl => exact ho hf
    | step hh _ => have hr := hh.status_running; rw [hf] at hr; contradiction

/-- A fetched-code-free return sentinel gives the requisite non-OOM terminal
state by one real machine step. This accounts for execution after RET rather
than treating a running normal return as terminal. -/
theorem heap_no_oom_of_unfetched {P : Program} {s0 st : State}
    (ht : Steps P s0 st) (hr : st.status = .Running)
    (hf : P.fetchMem st.mem st.pc = none) (he : P.externAt? st.pc = none) :
    ¬ ∃ sf, Steps P s0 sf ∧ sf.status = .OutOfMemory := by
  have hh : Step P st { st with status := .Halted } := Step.halt_unmapped hr hf he
  exact heap_no_oom_of_terminal (ht.trans (.step hh (.refl _)))
    (by intro h; cases h) (by intro h; cases h)

/-- A single non-OOM terminal execution from an ordinary valid caller would
refute the exact reviewed triple for the extra mode, even though both
allocator bundles are preserved. The execution and caller remain explicit
hypotheses: this theorem does not claim to have constructed either. -/
theorem sealed_heap_counterexample_of_terminal (mpl : MultiPlacement) (h : HeapContext)
    (hf : MallocngTopFacts h.iface) (hAlloc : AllocatorContract h.iface mpl)
    (args : CallMemory → List (Reg × BitVec 64)) (bytes initial : List UInt8)
    (width : Nat) (result : HeapResult) (m : CallMemory) (s0 st : State) (R : SepProp)
    (P : Program) (entry : BitVec 64)
    (hb : h.budget = mallocngZeroBudget) (hi : h.dynamicIvs = [])
    (he : result.error = 0) (hn : 0 < result.length)
    (hpc : s0.pc = entry) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hP : P.CodeLoaded s0.mem)
    (hc : alloyRlpHeapMultiLib.CodeLoaded mpl s0.mem)
    (hm : s0.mem ⊨ (Testing.staleHeapCallSpec mpl h args bytes initial width result).pre m s0 ∗ R)
    (ht : Steps P s0 st) (hterm : st.status ≠ .Running) (hno : st.status ≠ .OutOfMemory) :
    ∃ h' : HeapContext, MallocngTopFacts h'.iface ∧ AllocatorContract h'.iface mpl ∧
      (∃ R', s0.mem ⊨ (Testing.staleHeapCallSpec mpl h' args bytes initial width result).pre m s0 ∗ R') ∧
      ¬ subroutine_ok P entry (alloyRlpHeapMultiLib.withCodeLoaded mpl
        (Testing.staleHeapCallSpec mpl h' args bytes initial width result)) := by
  refine ⟨{ h with iface := sealedIface h.iface, γ := 0 },
    sealed_topFacts h.iface hf, sealed_allocatorContract hAlloc, ?_, ?_⟩
  · exact ⟨_, sealed_pre_of_reviewed mpl h hf.toMallocngIfaceFacts args bytes initial
      width result m s0 R hb hi hc hm⟩
  · intro hok
    obtain ⟨sf, hs, ho, _⟩ := sealed_heap_ok_forces_oom mpl h hf.toMallocngIfaceFacts
      args bytes initial width result m s0 R P entry hok hb hi he hn
      hpc hrun hsp hP hc hm
    exact heap_no_oom_of_terminal ht hterm hno ⟨sf, hs, ho⟩

/-- The existing public target itself would force OOM from every such
zero-budget ordinary caller on the smallest successful nonempty list.
This is an implication about the exact definition, not an alternate target. -/
theorem decodeVecU8Correct_forces_oom (hcorrect : Testing.StaleDecodeVecU8Correct)
    (mpl : MultiPlacement) (hpl : alloyRlpHeapMultiLib.Placeable mpl)
    (h : HeapContext) (hf : MallocngTopFacts h.iface)
    (initial : List UInt8) (m : CallMemory) (s0 : State) (R : SepProp)
    (hb : h.budget = mallocngZeroBudget) (hi : h.dynamicIvs = [])
    (hpc : s0.pc = alloyRlpHeapMultiLib.fnAddr mpl "rlp_decode_vec_u8")
    (hrun : s0.status = .Running) (hsp : s0.spAligned = true)
    (hc : alloyRlpHeapMultiLib.CodeLoaded mpl s0.mem)
    (hm : s0.mem ⊨ (Testing.staleHeapCallSpec mpl h (decoderArgs [0xc1, 0x01])
      [0xc1, 0x01] initial 1 (decodeVecU8Result [0xc1, 0x01])).pre m s0 ∗ R) :
    ∃ sf, Steps (alloyRlpHeapMultiLib.blockProgram mpl 12) s0 sf ∧
      sf.status = .OutOfMemory ∧ Testing.StaleHeapAllocatorTerminalOom mpl h 2 s0 sf := by
  have hk := hcorrect { h with iface := sealedIface h.iface, γ := 0 }
    (sealed_topFacts h.iface hf) [0xc1, 0x01] initial
  obtain ⟨_, i, off, hl, hk⟩ := hk
  have hl' : lookupBlockSym "rlp_decode_vec_u8" alloyRlpHeapMultiLib.blocks = some (12, 0) := by decide
  rw [hl'] at hl
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hl.symm)
  exact sealed_heap_ok_forces_oom mpl h hf.toMallocngIfaceFacts _ _ initial 1 _ m s0 R
    (alloyRlpHeapMultiLib.blockProgram mpl 12) _ (hk mpl hpl) hb hi
    (by decide) (by decide) hpc hrun hsp (hc 12 (by decide)) hc hm

/-- Exact remaining witness sufficient to refute the current public target:
a valid ordinary caller and one real run to an unfetched sentinel. No
allocator OOM exclusion is silently inferred from the reviewed budget. -/
theorem decodeVecU8Correct_false_of_unfetched
    (mpl : MultiPlacement) (hpl : alloyRlpHeapMultiLib.Placeable mpl)
    (h : HeapContext) (hf : MallocngTopFacts h.iface)
    (initial : List UInt8) (m : CallMemory) (s0 st : State) (R : SepProp)
    (hb : h.budget = mallocngZeroBudget) (hi : h.dynamicIvs = [])
    (hpc : s0.pc = alloyRlpHeapMultiLib.fnAddr mpl "rlp_decode_vec_u8")
    (hrun : s0.status = .Running) (hsp : s0.spAligned = true)
    (hc : alloyRlpHeapMultiLib.CodeLoaded mpl s0.mem)
    (hm : s0.mem ⊨ (Testing.staleHeapCallSpec mpl h (decoderArgs [0xc1, 0x01])
      [0xc1, 0x01] initial 1 (decodeVecU8Result [0xc1, 0x01])).pre m s0 ∗ R)
    (ht : Steps (alloyRlpHeapMultiLib.blockProgram mpl 12) s0 st)
    (htr : st.status = .Running)
    (htf : (alloyRlpHeapMultiLib.blockProgram mpl 12).fetchMem st.mem st.pc = none) :
    ¬ Testing.StaleDecodeVecU8Correct := by
  intro hok
  obtain ⟨sf, hs, ho, _⟩ := decodeVecU8Correct_forces_oom hok mpl hpl h hf initial
    m s0 R hb hi hpc hrun hsp hc hm
  exact heap_no_oom_of_unfetched ht htr htf
    (MultiPlacedLib.externAt?_blockProgram_none _ _ _ _) ⟨sf, hs, ho⟩

end CaseStudies.AlloyRlp.Proofs
