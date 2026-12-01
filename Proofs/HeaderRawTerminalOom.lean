module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawComplete
public import CaseStudies.AlloyRlp.Proofs.HeapAllocatorTerminalOom
import all ProofLib.SepLogic.WP.Defs
import all ProofLib.Hoare.SubroutineOk

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

/-- The real raw decoder already excludes OOM under its reviewed resources.
Its internal terminal-outcome composition therefore also satisfies the stronger
Tier B predicate, with no allocator-success or additional caller premise. -/
theorem raw_decode_execute_terminal [RlpRawPlaced] (ctx : HeapContext)
    (hAlloc : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl → AllocatorContract mallocngIface (rawAllocatorHeapPlacement mpl))
    (bytes initial : List UInt8) (m : CallMemory) (s0 : State)
    (hpc : s0.pc = rawPl16.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl s0.mem) :
    let h := {ctx with iface := mallocngIface}
    SepWP (rawPC16.rebase rawPl16.base (fun _ => none)) (s0.readReg64 .lr) s0
      ((rawSpec rawMpl h bytes initial (decodeRawResult bytes)).pre m s0)
      (fun sf Q => sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧
        (Q ⊢ (rawSpec rawMpl h bytes initial (decodeRawResult bytes)).post m s0 sf))
      (fun sf => ⌜HeapAllocatorTerminalOom (rawAllocatorHeapPlacement rawMpl)
        ctx bytes.length s0 sf⌝) := by
  have hex := raw_decode_total ctx hAlloc bytes initial m s0 hpc hrun hsp hcl
  dsimp only at hex ⊢
  refine SepWP.mono hex (fun _ _ _ _ hp => hp) ?_
  intro sf R _ hoom
  exact (not_satisfies_false_sepConj hoom).elim

/-- Concrete all-input outcome of the actual raw wrapper at the public
Spec allocator interface. The normal alternative satisfies every reviewed
raw clause; the other alternative includes an actual execution all the way
to terminal allocator OOM. This internal disjunction does not redefine Spec
or claim the currently stricter raw subroutineOk. -/
theorem raw_decode_returns_or_terminal_oom [RlpRawPlaced] (ctx : HeapContext)
    (hAlloc : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl → AllocatorContract mallocngIface (rawAllocatorHeapPlacement mpl))
    (bytes initial : List UInt8) (m : CallMemory) (R : SepProp) (s0 : State)
    (hpc : s0.pc = rawPl16.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl s0.mem)
    (hm : s0.mem ⊨ (rawSpec rawMpl {ctx with iface := mallocngIface}
      bytes initial (decodeRawResult bytes)).pre m s0 ∗ R) :
    ∃ sf, Steps (rawPC16.rebase rawPl16.base (fun _ => none)) s0 sf ∧
      (SubroutineOutcome (rawSpec rawMpl {ctx with iface := mallocngIface}
        bytes initial (decodeRawResult bytes)) m R s0 sf ∨
      (sf.status = .OutOfMemory ∧
        HeapAllocatorTerminalOom (rawAllocatorHeapPlacement rawMpl) ctx bytes.length s0 sf ∧
        (sf.mem ⊨ R))) := by
  have hex := raw_decode_execute_terminal ctx hAlloc bytes initial m s0 hpc hrun hsp hcl
  dsimp only at hex
  have hprog : (rawPC16.rebase rawPl16.base (fun _ => none)).CodeLoaded s0.mem :=
    hcl 16 (by decide)
  unfold SepWP reaches_pc at hex
  obtain ⟨sf, hs, hout⟩ := hex R hm hprog
  refine ⟨sf, hs, ?_⟩
  rcases hout with ⟨hpcf, hrunf, Q, hQ, hspf, hcsf, hpost⟩ | ⟨hoom, hmem⟩
  · left
    apply (raw_outcome_iff_returned _ _ _ _ _ _ _ _).2
    exact ⟨⟨hpcf, hspf, hrunf⟩, ⟨hspf, hcsf⟩,
      Satisfies.mono (sepConj_mono_left hpost) hQ⟩
  · rw [satisfies_pure_sepConj] at hmem
    exact Or.inr ⟨hoom, hmem⟩

end CaseStudies.AlloyRlp.Proofs.Raw
