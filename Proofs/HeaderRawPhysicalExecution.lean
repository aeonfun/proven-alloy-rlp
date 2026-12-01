module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawExecution
public import CaseStudies.AlloyRlp.Proofs.HeaderRawChargeBounds
public import CaseStudies.AlloyRlp.Proofs.HeaderRawPotentialCall

public import CaseStudies.AlloyRlp.Proofs.HeaderRawPhysicalSuccessContract
public import CaseStudies.AlloyRlp.Proofs.HeaderRawAllErrors

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

local notation "J" => VerifiedLibraries.Mallocng.Proofs.mallocngIface

/-- All-input real-machine execution with the exact reviewed normal
pre/post and the sole allocator premise. Final unrestricted subroutineOk
still requires refuting RawDecodeOom from the reviewed resource envelope. -/
theorem raw_decode_execute_snapshot_potential [RlpRawPlaced] (ctx : HeapContext)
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
      (fun sf => ⌜physPlusRw s0 ≤ physPlusRw sf ∧ s0.physMemAvail ≤ sf.physMemAvail + tierCRawPhysicalCharge ctx (decodeRawResult bytes).spans.length⌝) := by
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
            (raw_success_contract_run_potential ctx hAlloc bytes initial header off spans ho hl hn hs m s0 hpc hrun hsp hcl)
            (fun _ _ _ _ hp => hp) ?_
          intro sf R hst hoom
          rw [satisfies_pure_sepConj] at hoom ⊢
          have hm := raw_list bytes header off spans ho hl hs
          rw [hm]
          refine ⟨⟨hoom.1.1, ?_⟩, hoom.2⟩
          change s0.physMemAvail ≤ sf.physMemAvail + tierCRawPhysicalCharge ctx spans.length
          rw [← raw_decoder_physical_charge]
          exact hoom.1.2
    · refine SepWP.mono (raw_returning_contract_wp h bytes initial m s0
        (raw_headerOnly_placed h bytes initial ?_) hpc hrun hsp hcl)
        (fun _ _ _ _ hp => hp) (by wp_close_oom_default)
      intro header' off' he hl'
      rw [ho] at he
      rcases Prod.mk.inj (Except.ok.inj he) with ⟨rfl, rfl⟩
      contradiction

end CaseStudies.AlloyRlp.Proofs.Raw
