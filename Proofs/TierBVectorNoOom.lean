module

public import CaseStudies.AlloyRlp.Spec.HeapNoOomContracts
public import CaseStudies.AlloyRlp.Proofs.TierBVectorRecheck
import all CaseStudies.AlloyRlp.Proofs.TierBVectorRecheck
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

/-- A true-size vector allocation failure contradicts the existing reserve.
The execution invariants are established by the handler and exact frame. -/
theorem tierBVectorOom_false (mpl : MultiPlacement) (h : HeapContext)
    (facts : MallocngIfaceFacts h.iface) (n : Nat) (s0 sf : State)
    (hfit : HeapResourcesFit h n s0)
    (hphys : physPlusRw sf = physPlusRw s0)
    (hkeep : AppendKeepsWritable s0.mem sf.mem)
    (hpn : ∀ a, s0.mem.perm a = some Perm.protNone → sf.mem.perm a = some Perm.rw →
      MallocngInIntervals h.dynamicIvs a)
    (hfrozen : s0.mem.KeepsFrozen sf.mem)
    (ho : TierBVectorOom mpl h n s0 sf) : False := by
  obtain ⟨sc, request, peak, _, _, _, hreq, hpeak, ho, hsnapshot⟩ := ho
  exact heap_oom_false_of_snapshot mpl h facts n request peak s0 sc sf appendWritableSvc
    appendWritableSvc_sanitized hfit hreq hpeak hsnapshot hphys hkeep hpn hfrozen ho

/-- Internal vector contract used by the restricted execution proof.
Normal ownership and resources are exactly those of heapCallSpec. -/
def tierBVectorCallSpec (mpl : MultiPlacement) (h : HeapContext)
    (args : CallMemory → List (Reg × BitVec 64)) (bytes initial : List UInt8)
    (width : Nat) (result : HeapResult) : Spec CallMemory :=
  { heapCallSpec mpl h args bytes initial width result with
    onOom := fun _ s0 sf => ⌜TierBVectorOom mpl h bytes.length s0 sf⌝ }

/-- Close the actual standard-handler no-OOM contract from a fully proved
restricted execution. The exact frame supplies permission-promotion facts;
the handler supplies physical conservation and noncanonical writable-byte
preservation. Every good step transports to the original program. -/
theorem tierBVector_noOom_of_restricted {P : Program} {entry : BitVec 64}
    (mpl : MultiPlacement) (ctx : HeapContext)
    (args : CallMemory → List (Reg × BitVec 64)) (bytes initial : List UInt8)
    (width : Nat) (result : HeapResult)
    (hn : ∀ pc, P.externAt? pc = none) (hsvc : P.svc = Syscall.standard)
    (hcall : subroutine_ok (P.withSvc appendWritableSvc) entry
      (alloyRlpHeapMultiLib.withCodeLoaded mpl
        (tierBVectorCallSpec mpl {ctx with iface := J} args bytes initial width result))) :
    subroutine_ok P entry
      (alloyRlpHeapMultiLib.withCodeLoaded mpl
        (heapNoOomCallSpec mpl {ctx with iface := J} args bytes initial width result)) := by
  let h : HeapContext := {ctx with iface := J}
  let spec := alloyRlpHeapMultiLib.withCodeLoaded mpl
    (tierBVectorCallSpec mpl h args bytes initial width result)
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
  · have hom : TierBVectorOom mpl h bytes.length s0 sf := by
      simp only [MultiPlacedLib.withCodeLoaded, tierBVectorCallSpec, satisfies_pure_sepConj] at hp
      exact hp.1
    exact False.elim (tierBVectorOom_false mpl h heapAllocIface_facts bytes.length s0 sf
      hfit hphys hkeep hpn hs.keepsFrozen hom)

/-- The growing vector decoder returns under the unchanged Tier B resource
precondition, including malformed input and repeated reallocations. -/
theorem heapVecU8_noOom_placed [RlpHeapPlaced] (ctx : HeapContext)
    (bytes initial : List UInt8) :
    let prog := heapPC12.rebase heapPl12.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "rlp_decode_vec_u8")
      (alloyRlpHeapMultiLib.withCodeLoaded heapMpl
        (heapNoOomCallSpec heapMpl {ctx with iface := J}
          (decoderArgs bytes) bytes initial 1 (decodeVecU8Result bytes))) := by
  have hcall := TierBVectorRechecked.CaseStudies.AlloyRlp.Proofs.heapVecU8_concrete_placed
    ctx ⟨RlpHeapPlaced.placeable, rfl⟩ bytes initial
  apply tierBVector_noOom_of_restricted heapMpl ctx _ bytes initial 1 (decodeVecU8Result bytes)
    (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _) rfl
  exact hcall

/-- The growing vector decoder returns under the unchanged Tier B resource
precondition, including malformed input and repeated reallocations. -/
theorem heapVecU64_noOom_placed [RlpHeapPlaced] (ctx : HeapContext)
    (bytes initial : List UInt8) :
    let prog := heapPC11.rebase heapPl11.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "rlp_decode_vec_u64")
      (alloyRlpHeapMultiLib.withCodeLoaded heapMpl
        (heapNoOomCallSpec heapMpl {ctx with iface := J}
          (decoderArgs bytes) bytes initial 8 (decodeVecU64Result bytes))) := by
  have hcall := TierBVectorRechecked.CaseStudies.AlloyRlp.Proofs.heapVecU64_concrete_placed
    ctx ⟨RlpHeapPlaced.placeable, rfl⟩ bytes initial
  apply tierBVector_noOom_of_restricted heapMpl ctx _ bytes initial 8 (decodeVecU64Result bytes)
    (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _) rfl
  exact hcall

end CaseStudies.AlloyRlp.Proofs
