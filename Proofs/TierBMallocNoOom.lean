module

public import CaseStudies.AlloyRlp.Spec.HeapNoOomContracts
public import CaseStudies.AlloyRlp.Proofs.TierBMallocRecheck
import all CaseStudies.AlloyRlp.Proofs.TierBMallocRecheck
public import CaseStudies.AlloyRlp.Proofs.TierBMallocResources
public import CaseStudies.AlloyRlp.Proofs.DecodeAppendPromotionFrame
public import CaseStudies.AlloyRlp.Proofs.HeapVecU8GrowCycle
import all CaseStudies.AlloyRlp.Proofs.DecodeAppendWritableCaller
import all CaseStudies.AlloyRlp.Spec.HeapNoOomContracts
import all CaseStudies.AlloyRlp.Spec.HeapContracts

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib ProofLib.StdStartup VerifiedLibraries.Mallocng
open VerifiedLibraries.Mallocng.Proofs

set_option maxRecDepth 200000
set_option maxHeartbeats 8000000
set_option Elab.async false

local notation "J" => VerifiedLibraries.Mallocng.Proofs.mallocngIface

/-- Internal malloc-only contract used by the restricted execution proof.
Normal ownership and resources are exactly those of heapCallSpec. -/
def tierBMallocCallSpec (mpl : MultiPlacement) (h : HeapContext)
    (args : CallMemory → List (Reg × BitVec 64)) (bytes initial : List UInt8)
    (width : Nat) (result : HeapResult) : Spec CallMemory :=
  { heapCallSpec mpl h args bytes initial width result with
    onOom := fun _ s0 sf => ⌜TierBMallocOom mpl h bytes.length s0 sf⌝ }

/-- Close the actual standard-handler no-OOM contract from a fully proved
restricted execution. The exact frame supplies permission-promotion facts;
the handler supplies physical conservation and noncanonical writable-byte
preservation. Every good step transports to the original program. -/
theorem tierBMalloc_noOom_of_restricted {P : Program} {entry : BitVec 64}
    (mpl : MultiPlacement) (ctx : HeapContext)
    (args : CallMemory → List (Reg × BitVec 64)) (bytes initial : List UInt8)
    (width : Nat) (result : HeapResult)
    (hn : ∀ pc, P.externAt? pc = none) (hsvc : P.svc = Syscall.standard)
    (hcall : subroutine_ok (P.withSvc appendWritableSvc) entry
      (alloyRlpHeapMultiLib.withCodeLoaded mpl
        (tierBMallocCallSpec mpl {ctx with iface := J} args bytes initial width result))) :
    subroutine_ok P entry
      (alloyRlpHeapMultiLib.withCodeLoaded mpl
        (heapNoOomCallSpec mpl {ctx with iface := J} args bytes initial width result)) := by
  let h : HeapContext := {ctx with iface := J}
  let spec := alloyRlpHeapMultiLib.withCodeLoaded mpl
    (tierBMallocCallSpec mpl h args bytes initial width result)
  refine subroutine_ok_of_steps_outcome ?_
  intro m R s0 hpc hrun hpre hsp hcl
  have hfit : HeapResourcesFit h bytes.length s0 := by
    have hp := hpre
    simp only [MultiPlacedLib.withCodeLoaded, heapNoOomCallSpec, heapCallSpec,
      sepConj_assoc, satisfies_pure_sepConj] at hp
    rcases hp.1 with ⟨_, _, _, _, _, _, _, _, _, _, hf⟩
    exact hf
  have hsupport : HeapPnIn (spec.pre m s0) (MallocngInIntervals ctx.dynamicIvs) :=
    HeapPnIn.sepConj (tierB_pre_protNone mpl ctx args bytes initial width result m s0)
      (HeapPnIn.pure _)
  obtain ⟨sf, he, ho, hpn⟩ := append_subroutine_protNone_trace hcall m R s0
    (MallocngInIntervals ctx.dynamicIvs) hsupport hpc hrun hpre hsp
    (hcl.of_base_code rfl rfl)
  have hphys := AppendWritableCallerRechecked.ProofLib.physPlusRw_steps_withSvc_alloc hn he
  have hkeep := appendWritable_steps hn he
  have hg : sf.status = .Running ∨ sf.status = .OutOfMemory := by
    rcases ho with hr | ⟨_, hp⟩ | ⟨_, _, hp⟩ | ⟨hs, _⟩
    · exact Or.inl hr.1.2.2
    · exact False.elim (not_satisfies_false_sepConj hp)
    · exact False.elim (not_satisfies_false_sepConj hp)
    · exact Or.inr hs
  have hs := AppendWritableCallerRechecked.CaseStudies.AlloyRlp.Proofs.append_steps_alloc_to_standard
    hn hsvc he hg
  refine ⟨sf, hs, ?_⟩
  rcases ho with hr | ⟨_, hp⟩ | ⟨_, _, hp⟩ | ⟨_, hp⟩
  · exact Or.inl hr
  · exact False.elim (not_satisfies_false_sepConj hp)
  · exact False.elim (not_satisfies_false_sepConj hp)
  · have hom : TierBMallocOom mpl h bytes.length s0 sf := by
      simp only [MultiPlacedLib.withCodeLoaded, tierBMallocCallSpec, satisfies_pure_sepConj] at hp
      exact hp.1
    exact False.elim (tierBMallocOom_false mpl h heapAllocIface_facts bytes.length s0 sf
      hfit hphys hkeep hpn hs.keepsFrozen hom)

/-- Every u64 value returns an owned encoding under the existing Tier B
resource precondition. No terminal allocator OOM is possible. -/
theorem heapEncodeU64_noOom_placed [RlpHeapPlaced] (ctx : HeapContext)
    (value : BitVec 64) (initial : List UInt8) :
    let prog := heapPC14.rebase heapPl14.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "rlp_encode_u64_vec")
      (alloyRlpHeapMultiLib.withCodeLoaded heapMpl
        (heapNoOomCallSpec heapMpl {ctx with iface := J}
          (fun m => [(.x0, value), (.x1, m.output)]) [] initial 1 (encodeU64VecResult value.toNat))) := by
  have hcall := TierBMallocRechecked.CaseStudies.AlloyRlp.Proofs.heapEncodeU64_placed
    ctx ⟨RlpHeapPlaced.placeable, rfl⟩ value initial
  apply tierBMalloc_noOom_of_restricted heapMpl ctx _ [] initial 1 (encodeU64VecResult value.toNat)
    (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _) rfl
  exact hcall

/-- Every byte-string encoding returns under the existing Tier B reserve. -/
theorem heapBytesEncode_noOom_placed [RlpHeapPlaced] (ctx : HeapContext)
    (bytes initial : List UInt8) :
    let prog := heapPC13.rebase heapPl13.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "rlp_encode_bytes_vec")
      (alloyRlpHeapMultiLib.withCodeLoaded heapMpl
        (heapNoOomCallSpec heapMpl {ctx with iface := J}
          (decoderArgs bytes) bytes initial 1 (encodeBytesVecResult bytes))) := by
  have hcall := TierBMallocRechecked.CaseStudies.AlloyRlp.Proofs.heapBytesEncode_concrete_placed
    ctx ⟨RlpHeapPlaced.placeable, rfl⟩ bytes initial
  apply tierBMalloc_noOom_of_restricted heapMpl ctx _ bytes initial 1 (encodeBytesVecResult bytes)
    (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _) rfl
  exact hcall

/-- All String inputs return, including malformed headers and invalid UTF-8,
under the unchanged resource predicate. -/
theorem heapString_noOom_placed [RlpHeapPlaced] (ctx : HeapContext)
    (bytes initial : List UInt8) :
    let prog := heapPC10.rebase heapPl10.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "rlp_decode_string")
      (alloyRlpHeapMultiLib.withCodeLoaded heapMpl
        (heapNoOomCallSpec heapMpl {ctx with iface := J}
          (decoderArgs bytes) bytes initial 1 (decodeStringResult bytes))) := by
  have hcall := TierBMallocRechecked.CaseStudies.AlloyRlp.Proofs.heapString_concrete_placed
    ctx ⟨RlpHeapPlaced.placeable, rfl⟩ bytes initial
  apply tierBMalloc_noOom_of_restricted heapMpl ctx _ bytes initial 1 (decodeStringResult bytes)
    (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _) rfl
  exact hcall

/-- All Bytes inputs return with the reviewed ownership and budget bounds.
The concrete base-irrelevance equality removes the internal sparse view. -/
theorem heapBytes_noOom_placed [RlpHeapPlaced] (ctx : HeapContext)
    (bytes initial : List UInt8) :
    let prog := heapPC9.rebase heapPl9.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "rlp_decode_bytes")
      (alloyRlpHeapMultiLib.withCodeLoaded heapMpl
        (heapNoOomCallSpec heapMpl {ctx with iface := J}
          (decoderArgs bytes) bytes initial 1 (decodeBytesResult bytes))) := by
  have hcall := TierBMallocRechecked.CaseStudies.AlloyRlp.Proofs.heapBytes_sparse_placed
    {ctx with iface := J} ⟨RlpHeapPlaced.placeable, rfl⟩ bytes initial
  simp only [TierBMallocRechecked.CaseStudies.AlloyRlp.Proofs.heapCallSpec_sparse_concrete_eq] at hcall
  apply tierBMalloc_noOom_of_restricted heapMpl ctx _ bytes initial 1 (decodeBytesResult bytes)
    (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _) rfl
  exact hcall

end CaseStudies.AlloyRlp.Proofs
