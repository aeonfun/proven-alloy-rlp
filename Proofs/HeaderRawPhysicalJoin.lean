module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawPhysicalExecution
public import CaseStudies.AlloyRlp.Proofs.HeaderRawPromotionBounds
import CaseStudies.AlloyRlp.Proofs.AllocatorInterface
import all ProofLib.SepLogic.WP.Defs

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

/-- Two executions can each supply the reviewed normal result. If both end
in OOM, determinism identifies the terminal state, so their pure OOM facts
can be combined without identifying separate normal visits to the return PC. -/
theorem raw_wp_join_oom {P : Program} {target : BitVec 64} {s0 : State}
    {pre : SepProp} {post : State → SepProp → Prop} {A B : State → Prop}
    (hA : SepWP P target s0 pre post (fun sf => ⌜A sf⌝))
    (hB : SepWP P target s0 pre post (fun sf => ⌜B sf⌝)) :
    SepWP P target s0 pre post (fun sf => ⌜A sf ∧ B sf⌝) := by
  unfold SepWP reaches_pc at hA hB ⊢
  intro R hm hc
  obtain ⟨sa, hsa, ha⟩ := hA R hm hc
  rcases ha with ha | ⟨hsta, hma⟩
  · exact ⟨sa, hsa, Or.inl ha⟩
  obtain ⟨sb, hsb, hb⟩ := hB R hm hc
  rcases hb with hb | ⟨hstb, hmb⟩
  · exact ⟨sb, hsb, Or.inl hb⟩
  have heq : sa = sb := by
    have hend {s t : State} (hs : s.status = .OutOfMemory) (ht : Steps P s t) : s = t := by
      cases ht with
      | refl => rfl
      | step h _ => have hr := h.status_running; rw [hs] at hr; contradiction
    rcases ProofLib.Steps.compare hsa hsb with h | h
    · exact hend hsta h
    · exact (hend hstb h).symm
  subst sb
  change sa.mem ⊨ ⌜A sa⌝ ∗ R at hma
  change sa.mem ⊨ ⌜B sa⌝ ∗ R at hmb
  rw [satisfies_pure_sepConj] at hma hmb
  refine ⟨sa, hsa, Or.inr ⟨hsta, ?_⟩⟩
  change sa.mem ⊨ ⌜A sa ∧ B sa⌝ ∗ R
  rw [satisfies_pure_sepConj]
  exact ⟨⟨hma.1, hmb.1⟩, hma.2⟩

/-- All-input exact reviewed normal correctness, with actual failing-call
resources, physical shortage, quantified PROT_NONE promotion bound, and
nondecreasing physical potential simultaneously. Only the public allocator
bundle is assumed. This is an internal result pending OOM exclusion. -/
theorem raw_decode_execute_accounted [RlpRawPlaced] (ctx : HeapContext)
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
      (fun sf => ⌜(RawDecodeSnapshot ctx bytes s0 sf ∧
        RawProtNoneUpgrade s0.mem sf.mem ctx.dynamicIvs ∧
        rwBytes (rawProtNoneDelta s0.mem sf.mem) ≤ tierCRawMappedReserve ctx (decodeRawResult bytes).spans.length ∧
        ∃ sz : Nat, PAGE_SIZE ≤ sz ∧ sz % PAGE_SIZE = 0 ∧
          sz ≤ tierCRawStepReserve ctx (decodeRawResult bytes).spans.length ∧ sf.physMemAvail < sz) ∧
        (physPlusRw s0 ≤ physPlusRw sf ∧
          s0.physMemAvail ≤ sf.physMemAvail + tierCRawPhysicalCharge ctx (decodeRawResult bytes).spans.length)⌝) := by
  dsimp only
  apply raw_wp_join_oom
  · exact SepWP.mono (raw_decode_execute_promotion_bound ctx hAlloc bytes initial m s0 hpc hrun hsp hcl)
      (fun _ _ _ _ hp => hp.1)
  · have hAllocUp : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl → AllocatorContract VerifiedLibraries.Mallocng.Proofs.mallocngIface (rawAllocatorHeapPlacement mpl) := by
      simpa only [allocatorInterface_upstream] using hAlloc
    simpa only [allocatorInterface_upstream] using
      raw_decode_execute_snapshot_potential ctx hAllocUp bytes initial m s0 hpc hrun hsp hcl

end CaseStudies.AlloyRlp.Proofs.Raw
