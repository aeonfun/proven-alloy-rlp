module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawTerminalOom

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

/-- Internal, reviewable composition of the existing normal raw contract
with the already approved heap terminal-OOM predicate. This is not the
current reviewed raw Spec, and is deliberately not a public export. -/
def rawTerminalSpec (mpl : MultiPlacement) (ctx : HeapContext)
    (bytes initial : List UInt8) : Spec CallMemory :=
  { rawSpec mpl {ctx with iface := mallocngIface} bytes initial (decodeRawResult bytes) with
    onOom := fun _ s0 sf => ⌜HeapAllocatorTerminalOom
      (rawAllocatorHeapPlacement mpl) ctx bytes.length s0 sf⌝ }

/-- Every normal clause is literally the current reviewed raw clause;
only the existing approved terminal-OOM outcome is composed here. -/
theorem raw_terminal_spec_normal (mpl : MultiPlacement) (ctx : HeapContext)
    (bytes initial : List UInt8) :
    (rawTerminalSpec mpl ctx bytes initial).pre =
      (rawSpec mpl {ctx with iface := mallocngIface} bytes initial (decodeRawResult bytes)).pre ∧
    (rawTerminalSpec mpl ctx bytes initial).post =
      (rawSpec mpl {ctx with iface := mallocngIface} bytes initial (decodeRawResult bytes)).post :=
  ⟨rfl, rfl⟩

/-- Outcome composition over actual execution, with no allocator-success
or resource-policy assumption. The reviewed raw contract remains unchanged. -/
theorem raw_terminal_contract_placed [RlpRawPlaced] (ctx : HeapContext)
    (hAlloc : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl → AllocatorContract mallocngIface (rawAllocatorHeapPlacement mpl)) (bytes initial : List UInt8) :
    subroutine_ok (rawPC16.rebase rawPl16.base (fun _ => none)) rawPl16.base
      (alloyRlpTierCHeapMultiLib.withCodeLoaded rawMpl
        (rawTerminalSpec rawMpl ctx bytes initial)) := by
  apply subroutine_ok.of_codeLoaded
  intro m R s0 hpc hrun hm hsp _
  have hpre : alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl s0.mem ∧
      (s0.mem ⊨ (rawSpec rawMpl {ctx with iface := mallocngIface}
        bytes initial (decodeRawResult bytes)).pre m s0 ∗ R) := by
    change s0.mem ⊨ ((rawSpec rawMpl {ctx with iface := mallocngIface}
      bytes initial (decodeRawResult bytes)).pre m s0 ∗
      ⌜alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl s0.mem⌝) ∗ R at hm
    rw [sepConj_comm ((rawSpec rawMpl {ctx with iface := mallocngIface}
      bytes initial (decodeRawResult bytes)).pre m s0), sepConj_assoc,
      satisfies_pure_sepConj] at hm
    exact hm
  obtain ⟨sf, hs, hout⟩ := raw_decode_returns_or_terminal_oom ctx hAlloc bytes initial
    m R s0 hpc hrun hsp hpre.1 hpre.2
  apply reaches_outcome_iff.mpr
  intro _
  refine ⟨sf, hs, ?_⟩
  rcases hout with hret | ⟨hoom, hterminal, hR⟩
  · rcases (raw_outcome_iff_returned _ _ _ _ _ _ _ _).1 hret with ⟨hr, hcc, hpost⟩
    exact Or.inl ⟨hr, hcc, hpost⟩
  · apply Or.inr (Or.inr (Or.inr ?_))
    constructor
    · exact hoom
    · rw [MultiPlacedLib.withCodeLoaded, rawTerminalSpec, satisfies_pure_sepConj]
      exact ⟨hterminal, hR⟩

/-- Placement-generic composition with the sole public allocator premise.
This does not assert the stricter current HeaderDecodeRawCorrect target. -/
theorem raw_terminal_contract (ctx : HeapContext)
    (hAlloc : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl → AllocatorContract mallocngIface (rawAllocatorHeapPlacement mpl)) (bytes initial : List UInt8) :
    alloyRlpTierCHeapMultiLib.subroutineOk "rlp_header_decode_raw"
      (fun mpl => rawTerminalSpec mpl ctx bytes initial) := by
  refine ⟨by decide, 16, 0, by decide, fun mpl hpl => ?_⟩
  letI : RlpRawPlaced := ⟨mpl, hpl⟩
  have hf : alloyRlpTierCHeapMultiLib.fnAddr mpl "rlp_header_decode_raw" = rawPl16.base := by
    have hlook : lookupBlockSym "rlp_header_decode_raw" alloyRlpTierCHeapMultiLib.blocks =
        some (16, 0) := by decide
    simp only [MultiPlacedLib.fnAddr, hlook, rawPl16, MultiPlacedLib.blockPlacement,
      BitVec.add_zero]
    rfl
  rw [hf]
  exact raw_terminal_contract_placed ctx hAlloc bytes initial

end CaseStudies.AlloyRlp.Proofs.Raw
