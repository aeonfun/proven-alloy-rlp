module

public import CaseStudies.AlloyRlp.Proofs.NestedVecDecodeSuccess
public import CaseStudies.AlloyRlp.Proofs.NestedVecDecodeError
public import CaseStudies.AlloyRlp.Proofs.NestedVecHeaderOnly

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng
open VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- All-input original nested decoder execution refinement with precisely the
unchanged reviewed pre and return post. Every header, child parse, vector
growth, descriptor conversion and error cleanup is proved over actual code.
The remaining internal alternative retains a genuine reachable stock OOM;
it must be excluded before the reviewed total-return theorem can be exported. -/
theorem nestedVec_decode_all_reviewed_post [RlpTierCHeapPlaced]
    (hAlloc : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl → AllocatorContract mallocngIface (tierCAllocatorPlacement mpl))
    (h : HeapContext) (bytes initial : List UInt8) (m : CallMemory) (s0 : State)
    (hpc : s0.pc = nestedPl13.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem) :
    let ctx := { h with iface := mallocngIface }
    let spec := nestedHeapSpec nestedMpl ctx bytes initial (decodeVecVecU8Result bytes)
    SepWP (nestedPC13.rebase nestedPl13.base (fun _ => none)) (s0.readReg64 .lr) s0
      (spec.pre m s0)
      (fun sf Q => sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧ (Q ⊢ spec.post m s0 sf))
      (fun sf => ⌜NestedVecLoopOom s0 sf⌝) := by
  classical
  dsimp only
  by_cases hn : NestedVecHeaderOnly bytes
  · have ht := nestedVec_headerOnly_placed { h with iface := mallocngIface } bytes initial hn
    have hc : subroutine_ok (nestedPC13.rebase nestedPl13.base (fun _ => none)) nestedPl13.base
        (alloyRlpTierCHeapMultiLib.withCodeLoaded nestedMpl
          (nestedHeapSpec nestedMpl { h with iface := mallocngIface } bytes initial (decodeVecVecU8Result bytes))) := by
      simpa only [Program.fnAddr_rebase, nestedPC13_fnOff_0x0, BitVec.add_zero] using ht
    refine SepWP.call_subroutine_frame (x := m) (F := emp) hc hpc hrun hsp rfl ?_ ?_ ?_ ?_
    · intro R hm
      refine Satisfies.mono (Entails.trans (Entails.pure_right hcl (Entails.refl _)) ?_) hm
      simp only [MultiPlacedLib.withCodeLoaded]
      sep_entail
    · intro R sf hs ho
      simp [MultiPlacedLib.withCodeLoaded, nestedHeapSpec, tierCHeapCallSpec, satisfies_pure_sepConj] at ho
    · intro R code sf hs ho
      simp [MultiPlacedLib.withCodeLoaded, nestedHeapSpec, tierCHeapCallSpec, satisfies_pure_sepConj] at ho
    · intro sf hpcf hrunf hspf hcsf
      apply SepWP.done hpcf hrunf
      exact ⟨hspf, hcsf, by rw [sepConj_emp]; exact Entails.refl _⟩
  · have hex : ∃ (header : Header) (off : Nat), decodeHeader bytes = .ok (header, off) ∧
        header.list = true ∧ 0 < header.payloadLength := by
      by_cases hex : ∃ (header : Header) (off : Nat), decodeHeader bytes = .ok (header, off) ∧
          header.list = true ∧ 0 < header.payloadLength
      · exact hex
      · apply False.elim
        apply hn
        intro header off hh hl
        by_cases hz : header.payloadLength = 0
        · exact hz
        · exact False.elim (hex ⟨header, off, hh, hl, by omega⟩)
    obtain ⟨header, off, hh, hl, hpos⟩ := hex
    cases hi : decodeVecU8Items ((bytes.drop off).take header.payloadLength).length
        ((bytes.drop off).take header.payloadLength) with
    | error e =>
      exact nestedVec_decode_error_reviewed hAlloc h s0 m bytes initial header off e hh hl hi hpc hrun hsp hcl
    | ok values =>
      have hbound := decodeHeader_bounds bytes header off hh
      have hpaylen : ((bytes.drop off).take header.payloadLength).length = header.payloadLength := by
        simp only [List.length_take, List.length_drop]; omega
      have hne : values ≠ [] := by
        intro he
        have hp := nestedVec_items_empty _ _ (by simpa only [he] using hi)
        have hz := congrArg List.length hp
        simp only [hpaylen, List.length_nil] at hz
        omega
      have hs : decodeBytesList bytes = .ok ((bytes.drop off).take header.payloadLength, off + header.payloadLength) := by
        simp [decodeBytesList, decodeBytes, hh, hl, Except.mapError, Except.bind, Bind.bind]
      have ho : decodeVecVecU8 bytes = .ok (values, off + header.payloadLength) := by
        simp only [decodeVecVecU8, hs, Except.bind, Bind.bind, hi]
      exact nestedVec_decode_success_reviewed hAlloc h s0 m bytes initial values (off + header.payloadLength)
        ho hne hpc hrun hsp hcl

end CaseStudies.AlloyRlp.Proofs
