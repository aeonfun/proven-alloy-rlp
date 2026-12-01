module

public import CaseStudies.AlloyRlp.Proofs.TierCVecU64DecodeAllSuccess
public import CaseStudies.AlloyRlp.Proofs.TierCVecU64DecodeError
public import CaseStudies.AlloyRlp.Proofs.TierCVecU64DecodeHeaderError

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng
open VerifiedLibraries.Mallocng.Proofs

/-- All-input execution of the original Tier C u64-vector decoder against
exactly the unchanged reviewed pre and return post. All header/scalar paths,
real growth, cleanup and both complete ABI returns are composed. Genuine
reachable stock OOM remains internal and must be excluded before export of
the reviewed total-return correctness theorem. -/
theorem tierCVecU64_decode_all_reviewed_resources [RlpTierCHeapPlaced]
    (hAlloc : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl → AllocatorContract mallocngIface (tierCAllocatorPlacement mpl))
    (h : HeapContext) (bytes initial : List UInt8) (m : CallMemory) (s0 : State)
    (hpc : s0.pc = nestedPl12.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem) :
    let ctx := { h with iface := mallocngIface }
    let spec := tierCFreshSpec nestedMpl ctx bytes initial (decodeVecU64Result bytes)
    SepWP (nestedPC12.rebase nestedPl12.base (fun _ => none)) (s0.readReg64 .lr) s0
      (spec.pre m s0)
      (fun sf Q => sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧ (Q ⊢ spec.post m s0 sf))
      (fun sf => ⌜∃ values : List Nat, values.length ≤ bytes.length ∧
        TierCU64AppendResourceOom mallocngIface h.γ h.tp h.brkStart 0 [] values h.budget s0 sf⌝) := by
  cases hh : decodeHeader bytes with
  | error e =>
    have he : decodeBytesList bytes = .error (.header e) := by
      simp [decodeBytesList, decodeBytes, hh, Except.mapError, Except.bind, Bind.bind]
    exact SepWP.mono (tierCVecU64_decode_header_error_reviewed h s0 m bytes initial
      (.header e) he hpc hrun hsp hcl) (fun _ _ _ _ hp => hp) (by wp_close_oom_default)
  | ok pair =>
    rcases pair with ⟨header, off⟩
    cases hl : header.list with
    | false =>
      have he : decodeBytesList bytes = .error .unexpectedString := by
        simp [decodeBytesList, decodeBytes, hh, hl, Except.mapError, Except.bind, Bind.bind]
      exact SepWP.mono (tierCVecU64_decode_header_error_reviewed h s0 m bytes initial
        .unexpectedString he hpc hrun hsp hcl) (fun _ _ _ _ hp => hp) (by wp_close_oom_default)
    | true =>
      cases hi : decodeUIntItems 8 ((bytes.drop off).take header.payloadLength).length
          ((bytes.drop off).take header.payloadLength) with
      | error e =>
        refine SepWP.mono
          (tierCVecU64_decode_error_reviewed_resources hAlloc h s0 m bytes initial header off e hh hl hi
            hpc hrun hsp hcl) (fun _ _ _ _ hp => hp) ?_
        intro sf R hs hm
        simp only [satisfies_pure_sepConj] at hm ⊢
        have hn := tierCU64AppendAccepted_length
          ((bytes.drop off).take header.payloadLength).length
          ((bytes.drop off).take header.payloadLength)
        have hpay : ((bytes.drop off).take header.payloadLength).length ≤ bytes.length := by
          simp only [List.length_take, List.length_drop]
          omega
        exact ⟨⟨_, Nat.le_trans hn hpay, hm.1⟩, hm.2⟩
      | ok values =>
        have hs : decodeBytesList bytes = .ok
            ((bytes.drop off).take header.payloadLength, off + header.payloadLength) := by
          simp [decodeBytesList, decodeBytes, hh, hl, Except.mapError, Except.bind, Bind.bind]
        have ho : decodeVecU64 bytes = .ok (values, off + header.payloadLength) := by
          simp only [decodeVecU64, decodeUIntList, hs, Except.bind, Bind.bind, hi]
        refine SepWP.mono
          (tierCVecU64_decode_all_success_reviewed_resources hAlloc h s0 m bytes initial values
            (off + header.payloadLength) ho hpc hrun hsp hcl) (fun _ _ _ _ hp => hp) ?_
        intro sf R hs hm
        simp only [satisfies_pure_sepConj] at hm ⊢
        have hn := heap_items_length 8
          ((bytes.drop off).take header.payloadLength).length
          ((bytes.drop off).take header.payloadLength) values hi
        simp only [List.length_take, List.length_drop] at hn
        exact ⟨⟨values, by omega, hm.1⟩, hm.2⟩

/-- Existing complete outcome follows by forgetting the reached entry resources. -/
theorem tierCVecU64_decode_all_reviewed_post [RlpTierCHeapPlaced]
    (hAlloc : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl → AllocatorContract mallocngIface (tierCAllocatorPlacement mpl))
    (h : HeapContext) (bytes initial : List UInt8) (m : CallMemory) (s0 : State)
    (hpc : s0.pc = nestedPl12.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem) :
    let ctx := { h with iface := mallocngIface }
    let spec := tierCFreshSpec nestedMpl ctx bytes initial (decodeVecU64Result bytes)
    SepWP (nestedPC12.rebase nestedPl12.base (fun _ => none)) (s0.readReg64 .lr) s0
      (spec.pre m s0)
      (fun sf Q => sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧ (Q ⊢ spec.post m s0 sf))
      (fun sf => ⌜TierCU64AppendLoopOom s0 sf⌝) := by
  dsimp only
  refine SepWP.mono (tierCVecU64_decode_all_reviewed_resources hAlloc h bytes initial m s0 hpc hrun hsp hcl)
    (fun _ _ _ _ hp => hp) ?_
  intro sf R hs hm
  simp only [satisfies_pure_sepConj] at hm ⊢
  obtain ⟨values, _, ho⟩ := hm.1
  exact ⟨tierCU64AppendResourceOom_forget ho, hm.2⟩

end CaseStudies.AlloyRlp.Proofs
