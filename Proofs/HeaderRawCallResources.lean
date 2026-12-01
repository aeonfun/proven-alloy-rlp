module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawEmptyList
public import CaseStudies.AlloyRlp.Spec.AllocatorInterface

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng
set_option maxRecDepth 200000
set_option maxHeartbeats 8000000

/-- The actual empty-list path needs no allocator reserve. Every allocating
path retains the previous directly proved linear actual-output funding. -/
theorem raw_decode_complete_call_resources (ctx : HeapContext)
    (bytes initial : List UInt8)
    (hOld : alloyRlpTierCHeapMultiLib.subroutineOk "rlp_header_decode_raw"
      (fun mpl => rawSpec mpl {ctx with iface := mallocngIface} bytes initial (decodeRawResult bytes))) :
    alloyRlpTierCHeapMultiLib.subroutineOk "rlp_header_decode_raw"
      (fun mpl => rawResourceSpec mpl {ctx with iface := mallocngIface} bytes initial (decodeRawResult bytes)
        (fun h _ => TierCRawCallResourcesFit h bytes)) := by
  by_cases hh : bytes.head? = some 0xc0
  · have he : ∃ tail, bytes = 0xc0 :: tail := by
      cases bytes with
      | nil => simp at hh
      | cons first tail =>
        simp only [List.head?_cons, Option.some.injEq] at hh
        exact ⟨tail, by rw [hh]⟩
    obtain ⟨tail, rfl⟩ := he
    refine ⟨by decide, 16, 0, by decide, fun mpl hpl => ?_⟩
    letI : RlpRawPlaced := ⟨mpl, hpl⟩
    have ht := raw_emptyList_resource_placed {ctx with iface := mallocngIface} tail initial
      (fun h _ => TierCRawCallResourcesFit h (0xc0 :: tail))
    have hf : alloyRlpTierCHeapMultiLib.fnAddr mpl "rlp_header_decode_raw" = rawPl16.base := by
      have hlook : lookupBlockSym "rlp_header_decode_raw" alloyRlpTierCHeapMultiLib.blocks =
          some (16, 0) := by decide
      simp only [MultiPlacedLib.fnAddr, hlook, rawPl16, MultiPlacedLib.blockPlacement,
        BitVec.add_zero]
      rfl
    rw [hf]
    change subroutine_ok (rawPC16.rebase rawPl16.base (fun _ => none)) rawPl16.base
      (alloyRlpTierCHeapMultiLib.withCodeLoaded rawMpl
        (rawResourceSpec rawMpl {ctx with iface := mallocngIface} (0xc0 :: tail) initial
          (decodeRawResult (0xc0 :: tail)) (fun h _ => TierCRawCallResourcesFit h (0xc0 :: tail))))
    simpa only [Program.fnAddr_rebase, rawPC16_fnOff_0x0, BitVec.add_zero] using ht
  · obtain ⟨hex, i, off, hlook, hok⟩ := hOld
    refine ⟨hex, i, off, hlook, fun mpl hpl => ?_⟩
    apply subroutine_ok_mono_entails (hok mpl hpl)
    · intro m s
      apply sepConj_mono_left
      simp only [rawResourceSpec, rawSpec, tierCHeapCallSpec]
      apply Entails.pure_left
      intro hp
      exact Entails.pure_right
        ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1,
          hp.2.2.2.2.2.resolve_left hh⟩ (Entails.refl _)
    · intro m s sf
      exact Entails.refl _

end CaseStudies.AlloyRlp.Proofs.Raw
