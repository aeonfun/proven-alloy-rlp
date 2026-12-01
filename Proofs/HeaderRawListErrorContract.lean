module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawListError

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 12000000
set_option Elab.async false

/-- The exact reviewed raw heap contract for a malformed child anywhere in a
complete nonempty outer list, after arbitrarily many valid immediate children.
This path never allocates and needs no allocator premise. -/
theorem raw_malformed_list_placed [RlpRawPlaced] (h : HeapContext)
    (bytes initial : List UInt8) (header : Header) (off : Nat) (e : RlpError)
    (ho : decodeHeader bytes = .ok (header, off)) (hl : header.list = true)
    (hn : 0 < header.payloadLength)
    (hs : rawItemSpans header.payloadLength off
      ((bytes.drop off).take header.payloadLength) = .error (.header e)) :
    let prog := rawPC16.rebase rawPl16.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "rlp_header_decode_raw")
      (alloyRlpTierCHeapMultiLib.withCodeLoaded rawMpl
        (rawSpec rawMpl h bytes initial (decodeRawResult bytes))) := by
  dsimp only
  have hmodel : decodeRawResult bytes = { error := e.code } := by
    simpa only [DecodeError.code] using raw_list_error bytes header off (.header e) ho hl hs
  rw [hmodel]
  wp_entry
  raw_args bytes
  have hsp0 : s0.sp = a.sp := by assumption
  have hlen : initial.length = 56 := by assumption
  have hmem : pointsToBytes a.output (initial.map UInt8.toBitVec) ⊢ memRegion a.output 56 := by
    simpa only [List.length_map, hlen] using
      pointsToBytes_entails_memRegion a.output (initial.map UInt8.toBitVec)
  refine raw_pure_lift h rawMpl a bytes initial { error := e.code }
    (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _) ?_
  change SepWP (rawPurePC16.rebase rawPl16.base (fun _ => none)) _ _ _ _
  refine SepWP.weaken_pre (sepConj_mono_right (sepConj_mono_left hmem)) ?_
  have hcore := raw_list_error_pure s0 bytes a.output header off e ho hl hn hs
    (by omega) hx1 hx2 (by assumption) (by wp_norm_lhs) (by assumption)
  let F := memRegion (a.sp - 8192#64) 7536 ∗ tierCHeapLibraryData rawMpl ∗
    MallocngEnv h.iface h.γ (heapMallocngAddrs rawMpl) h.tp h.brkStart h.budget h.dynamicIvs s0
  refine SepWP.weaken_pre (P' :=
    (inputBytes (s0.readReg64 .x0) bytes ∗ memRegion a.output 56 ∗
      memRegion (s0.sp - 656#64) 656) ∗ F) ?_ ?_
  · dsimp only [F]
    rw [show heapScratchBytes = 8192 by rfl,
      memRegion_split_sub a.sp 8192 7536 656, hx0, hsp0]
    sep_entail
  · refine SepWP.mono (SepWP.frame_sepPost hcore (F := F)) ?_
    intro sf Q _ _ ⟨⟨hret, hsp, hcs, hproc⟩, hQ⟩
    refine ⟨hret, hproc, hsp, hcs, Entails.trans hQ ?_⟩
    dsimp only [F]
    unfold rawFrame
    simp only [raw_output_kind_zero, hx0, hsp0]
    rw [memRegion_split_sub a.sp 8192 7536 656]
    sep_entail

/-- Placement-generic intermediate result for every malformed nonempty list,
with all other reviewed contract clauses retained. -/
theorem raw_malformed_list (h : HeapContext) (bytes initial : List UInt8)
    (header : Header) (off : Nat) (e : RlpError)
    (ho : decodeHeader bytes = .ok (header, off)) (hl : header.list = true)
    (hn : 0 < header.payloadLength)
    (hs : rawItemSpans header.payloadLength off
      ((bytes.drop off).take header.payloadLength) = .error (.header e)) :
    alloyRlpTierCHeapMultiLib.subroutineOk "rlp_header_decode_raw"
      (fun mpl => rawSpec mpl h bytes initial (decodeRawResult bytes)) := by
  refine ⟨by decide, 16, 0, by decide, fun mpl hpl => ?_⟩
  letI : RlpRawPlaced := ⟨mpl, hpl⟩
  have ht := raw_malformed_list_placed h bytes initial header off e ho hl hn hs
  have hf : alloyRlpTierCHeapMultiLib.fnAddr mpl "rlp_header_decode_raw" = rawPl16.base := by
    have hlook : lookupBlockSym "rlp_header_decode_raw" alloyRlpTierCHeapMultiLib.blocks = some (16, 0) := by decide
    simp only [MultiPlacedLib.fnAddr, hlook, rawPl16, MultiPlacedLib.blockPlacement, BitVec.add_zero]
    rfl
  rw [hf]
  change subroutine_ok (rawPC16.rebase rawPl16.base (fun _ => none)) rawPl16.base
    (alloyRlpTierCHeapMultiLib.withCodeLoaded rawMpl
      (rawSpec rawMpl h bytes initial (decodeRawResult bytes)))
  simpa only [Program.fnAddr_rebase, rawPC16_fnOff_0x0, BitVec.add_zero] using ht

end CaseStudies.AlloyRlp.Proofs.Raw
