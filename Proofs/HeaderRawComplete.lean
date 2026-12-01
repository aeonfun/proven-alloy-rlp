module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawPhysicalJoin
public import CaseStudies.AlloyRlp.Proofs.HeaderRawOutcome
import all ProofLib.SepLogic.WP.Defs

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

/-- Scalar physical accounting and the actual failing-call shortage exclude
the final abnormal branch under exactly the reviewed resource envelope. -/
theorem raw_decode_total [RlpRawPlaced] (ctx : HeapContext)
    (hAlloc : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl → AllocatorContract mallocngIface (rawAllocatorHeapPlacement mpl))
    (bytes initial : List UInt8) (m : CallMemory) (s0 : State)
    (hpc : s0.pc = rawPl16.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl s0.mem) :
    let h := {ctx with iface := mallocngIface}
    SepWP (rawPC16.rebase rawPl16.base (fun _ => none)) (s0.readReg64 .lr) s0
      ((rawSpec rawMpl h bytes initial (decodeRawResult bytes)).pre m s0)
      (fun sf Q => sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧
        (Q ⊢ (rawSpec rawMpl h bytes initial (decodeRawResult bytes)).post m s0 sf)) := by
  have hex := raw_wp_remember_pre
    (raw_decode_execute_accounted ctx hAlloc bytes initial m s0 hpc hrun hsp hcl)
  dsimp only at hex ⊢
  refine SepWP.mono hex (fun _ _ _ _ hp => hp) ?_
  intro sf R _ ho
  simp only [sepConj_assoc, satisfies_pure_sepConj] at ho
  obtain ⟨⟨T, hT⟩, ⟨⟨_, _, _, sz, _, _, hsz, hshort⟩, _, hcharge⟩, _⟩ := ho
  simp only [rawSpec, tierCHeapCallSpec, sepConj_assoc, satisfies_pure_sepConj] at hT
  have hf : TierCRawResourcesFit ctx (decodeRawResult bytes).spans.length s0 := hT.1.2.2.2.2.2
  have hreserve := hf.2.1
  omega

/-- Actual decoder entry through RET, with the complete unchanged reviewed
contract and exactly the public placement-indexed allocator premise. -/
theorem raw_decode_complete_placed [RlpRawPlaced] (ctx : HeapContext)
    (hAlloc : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl → AllocatorContract mallocngIface (rawAllocatorHeapPlacement mpl)) (bytes initial : List UInt8) :
    subroutine_ok (rawPC16.rebase rawPl16.base (fun _ => none)) rawPl16.base
      (alloyRlpTierCHeapMultiLib.withCodeLoaded rawMpl
        (rawSpec rawMpl {ctx with iface := mallocngIface} bytes initial (decodeRawResult bytes))) := by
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
  have hex := raw_decode_total ctx hAlloc bytes initial m s0 hpc hrun hsp hpre.1
  dsimp only at hex
  unfold SepWP reaches_pc at hex
  obtain ⟨sf, hs, hout⟩ := hex R hpre.2 (hpre.1 16 (by decide))
  apply reaches_outcome_iff.mpr
  intro _
  refine ⟨sf, hs, ?_⟩
  rcases hout with ⟨hpcF, hrunF, Q, hQ, hspF, hcsF, hpost⟩ | ⟨_, ho⟩
  · exact Or.inl ⟨⟨hpcF, hspF, hrunF⟩, ⟨hspF, hcsF⟩,
      Satisfies.mono (sepConj_mono_left hpost) hQ⟩
  · exact (not_satisfies_false_sepConj ho).elim

/-- Placement-generic all-input correctness at the real Spec interface. -/
theorem raw_decode_complete (ctx : HeapContext)
    (hAlloc : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl → AllocatorContract mallocngIface (rawAllocatorHeapPlacement mpl)) (bytes initial : List UInt8) :
    alloyRlpTierCHeapMultiLib.subroutineOk "rlp_header_decode_raw"
      (fun mpl => rawSpec mpl {ctx with iface := mallocngIface} bytes initial (decodeRawResult bytes)) := by
  refine ⟨by decide, 16, 0, by decide, fun mpl hpl => ?_⟩
  letI : RlpRawPlaced := ⟨mpl, hpl⟩
  have hf : alloyRlpTierCHeapMultiLib.fnAddr mpl "rlp_header_decode_raw" = rawPl16.base := by
    have hlook : lookupBlockSym "rlp_header_decode_raw" alloyRlpTierCHeapMultiLib.blocks = some (16, 0) := by decide
    simp only [MultiPlacedLib.fnAddr, hlook, rawPl16, MultiPlacedLib.blockPlacement, BitVec.add_zero]
    rfl
  rw [hf]
  exact raw_decode_complete_placed ctx hAlloc bytes initial

end CaseStudies.AlloyRlp.Proofs.Raw
