module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawSuccessContract
public import CaseStudies.AlloyRlp.Proofs.HeaderRawAllErrors

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

/-- The only remaining abnormal execution obligation. It records a
successful nonempty shallow partition, its exact request, a reachable real
malloc entry, and that allocator call's original terminal OOM predicate.
It is proof vocabulary, not a new allowed outcome in any reviewed Spec. -/
def RawDecodeOom [RlpRawPlaced] (ctx : HeapContext) (bytes : List UInt8)
    (s0 sf : State) : Prop :=
  ∃ header : Header, ∃ off : Nat, ∃ spans : List (Nat × Nat),
    decodeHeader bytes = .ok (header, off) ∧ header.list = true ∧
    0 < header.payloadLength ∧
    rawItemSpans header.payloadLength off ((bytes.drop off).take header.payloadLength) = .ok spans ∧
    RawMallocOom (16 * spans.length)
      (mallocngAllocBudget true (16 * spans.length) ctx.budget).peakCount s0 sf

/-- Strengthened internal witness retaining the heap at the failing call.
No reviewed contract or permitted outcome changes. -/
def RawDecodeSnapshot [RlpRawPlaced] (ctx : HeapContext) (bytes : List UInt8)
    (s0 sf : State) : Prop :=
  ∃ header : Header, ∃ off : Nat, ∃ spans : List (Nat × Nat),
    decodeHeader bytes = .ok (header, off) ∧ header.list = true ∧
    0 < header.payloadLength ∧
    rawItemSpans header.payloadLength off ((bytes.drop off).take header.payloadLength) = .ok spans ∧
    RawMallocSnapshot VerifiedLibraries.Mallocng.Proofs.mallocngIface (16 * spans.length)
      (mallocngAllocBudget true (16 * spans.length) ctx.budget) ctx.dynamicIvs s0 sf

/-- The strengthened witness implies the original reachable malloc OOM. -/
theorem raw_decode_snapshot_oom [RlpRawPlaced] {ctx : HeapContext} {bytes : List UInt8}
    {s0 sf : State} (ho : RawDecodeSnapshot ctx bytes s0 sf) :
    RawDecodeOom ctx bytes s0 sf := by
  rcases ho with ⟨header, off, spans, hh, hl, hn, hs, ho⟩
  exact ⟨header, off, spans, hh, hl, hn, hs, rawMallocSnapshot_oom ho⟩

arm64_proof_prelude
set_option maxHeartbeats 12000000
set_option Elab.async false

/-- Reuse a closed returning branch without changing any reviewed clause. -/
theorem raw_returning_contract_wp [RlpRawPlaced] (h : HeapContext)
    (bytes initial : List UInt8) (m : CallMemory) (s0 : State)
    (hsub : subroutine_ok (rawPC16.rebase rawPl16.base (fun _ => none))
      ((rawPC16.rebase rawPl16.base (fun _ => none)).fnAddr "rlp_header_decode_raw")
      (alloyRlpTierCHeapMultiLib.withCodeLoaded rawMpl
        (rawSpec rawMpl h bytes initial (decodeRawResult bytes))))
    (hpc : s0.pc = rawPl16.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl s0.mem) :
    SepWP (rawPC16.rebase rawPl16.base (fun _ => none)) (s0.readReg64 .lr) s0
      ((rawSpec rawMpl h bytes initial (decodeRawResult bytes)).pre m s0)
      (fun sf Q => sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧
        (Q ⊢ (rawSpec rawMpl h bytes initial (decodeRawResult bytes)).post m s0 sf)) := by
  refine SepWP.call_subroutine_frame hsub (x := m) (F := emp)
    (by simpa only [Program.fnAddr_rebase, rawPC16_fnOff_0x0, BitVec.add_zero] using hpc)
    hrun hsp rfl ?_ ?_ ?_ ?_ ?_
  · intro R hm
    simpa [MultiPlacedLib.withCodeLoaded, hcl] using hm
  · intro R sf hs hm
    simp [MultiPlacedLib.withCodeLoaded, rawSpec, tierCHeapCallSpec] at hm
  · intro R code sf hs hm
    simp [MultiPlacedLib.withCodeLoaded, rawSpec, tierCHeapCallSpec] at hm
  · intro sf hpcf hrunf hspf hcsf
    simp only [MultiPlacedLib.withCodeLoaded, sepConj_emp]
    apply SepWP.done hpcf hrunf
    exact ⟨hspf, hcsf, Entails.refl _⟩
  · intro R sf hs hm
    simp [MultiPlacedLib.withCodeLoaded, rawSpec, tierCHeapCallSpec] at hm

/-- All-input real-machine execution with the exact reviewed normal
pre/post and the sole allocator premise. Final unrestricted subroutineOk
still requires refuting RawDecodeOom from the reviewed resource envelope. -/
theorem raw_decode_execute_snapshot [RlpRawPlaced] (ctx : HeapContext)
    (hAlloc : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl → AllocatorContract VerifiedLibraries.Mallocng.Proofs.mallocngIface (rawAllocatorHeapPlacement mpl))
    (bytes initial : List UInt8) (m : CallMemory) (s0 : State)
    (hpc : s0.pc = rawPl16.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl s0.mem) :
    let h := {ctx with iface := VerifiedLibraries.Mallocng.Proofs.mallocngIface}
    SepWP (rawPC16.rebase rawPl16.base (fun _ => none)) (s0.readReg64 .lr) s0
      ((rawSpec rawMpl h bytes initial (decodeRawResult bytes)).pre m s0)
      (fun sf Q => sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧
        (Q ⊢ (rawSpec rawMpl h bytes initial (decodeRawResult bytes)).post m s0 sf))
      (fun sf => ⌜RawDecodeSnapshot ctx bytes s0 sf⌝) := by
  dsimp only
  let h : HeapContext := {ctx with iface := VerifiedLibraries.Mallocng.Proofs.mallocngIface}
  change SepWP _ _ _ ((rawSpec rawMpl h bytes initial (decodeRawResult bytes)).pre m s0) _ _
  cases ho : decodeHeader bytes with
  | error e =>
    refine SepWP.mono (raw_returning_contract_wp h bytes initial m s0
      (raw_headerOnly_placed h bytes initial ?_) hpc hrun hsp hcl)
      (fun _ _ _ _ hp => hp) (by wp_close_oom_default)
    intro header off he
    rw [ho] at he
    contradiction
  | ok result =>
    rcases result with ⟨header, off⟩
    by_cases hl : header.list = true
    · by_cases hz : header.payloadLength = 0
      · refine SepWP.mono (raw_returning_contract_wp h bytes initial m s0
          (raw_headerOnly_placed h bytes initial ?_) hpc hrun hsp hcl)
          (fun _ _ _ _ hp => hp) (by wp_close_oom_default)
        intro header' off' he hl'
        rw [ho] at he
        rcases Prod.mk.inj (Except.ok.inj he) with ⟨rfl, rfl⟩
        exact hz
      · have hn : 0 < header.payloadLength := by omega
        cases hs : rawItemSpans header.payloadLength off ((bytes.drop off).take header.payloadLength) with
        | error err =>
          obtain ⟨e, rfl⟩ := raw_spans_error_header _ _ _ err hs
          exact SepWP.mono (raw_returning_contract_wp h bytes initial m s0
            (raw_malformed_list_placed h bytes initial header off e ho hl hn hs) hpc hrun hsp hcl)
            (fun _ _ _ _ hp => hp) (by wp_close_oom_default)
        | ok spans =>
          refine SepWP.mono
            (raw_success_contract_run ctx hAlloc bytes initial header off spans ho hl hn hs m s0 hpc hrun hsp hcl)
            (fun _ _ _ _ hp => hp) ?_
          intro sf R hst hoom
          rw [satisfies_pure_sepConj] at hoom ⊢
          exact ⟨⟨header, off, spans, ho, hl, hn, hs, hoom.1⟩, hoom.2⟩
    · refine SepWP.mono (raw_returning_contract_wp h bytes initial m s0
        (raw_headerOnly_placed h bytes initial ?_) hpc hrun hsp hcl)
        (fun _ _ _ _ hp => hp) (by wp_close_oom_default)
      intro header' off' he hl'
      rw [ho] at he
      rcases Prod.mk.inj (Except.ok.inj he) with ⟨rfl, rfl⟩
      contradiction

/-- The original all-input execution interface is retained by forgetting
only the additional resource snapshot on an abnormal outcome. -/
theorem raw_decode_execute [RlpRawPlaced] (ctx : HeapContext)
    (hAlloc : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl → AllocatorContract VerifiedLibraries.Mallocng.Proofs.mallocngIface (rawAllocatorHeapPlacement mpl))
    (bytes initial : List UInt8) (m : CallMemory) (s0 : State)
    (hpc : s0.pc = rawPl16.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl s0.mem) :
    let h := {ctx with iface := VerifiedLibraries.Mallocng.Proofs.mallocngIface}
    SepWP (rawPC16.rebase rawPl16.base (fun _ => none)) (s0.readReg64 .lr) s0
      ((rawSpec rawMpl h bytes initial (decodeRawResult bytes)).pre m s0)
      (fun sf Q => sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧
        (Q ⊢ (rawSpec rawMpl h bytes initial (decodeRawResult bytes)).post m s0 sf))
      (fun sf => ⌜RawDecodeOom ctx bytes s0 sf⌝) := by
  have hex := raw_decode_execute_snapshot ctx hAlloc bytes initial m s0 hpc hrun hsp hcl
  dsimp only at hex ⊢
  refine SepWP.mono hex (fun _ _ _ _ hp => hp) ?_
  intro sf R hst ho
  rw [satisfies_pure_sepConj] at ho ⊢
  exact ⟨raw_decode_snapshot_oom ho.1, ho.2⟩

end CaseStudies.AlloyRlp.Proofs.Raw
