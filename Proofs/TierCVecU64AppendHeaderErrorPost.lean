module

public import CaseStudies.AlloyRlp.Proofs.TierCVecU64AppendHeaderFailModel
public import CaseStudies.AlloyRlp.Proofs.TierCVecU64AppendLongOneFail
public import CaseStudies.AlloyRlp.Proofs.HeapVecU64LongFields

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

def tierCU64HeaderErrorPost (entry : State) (bytes : List UInt8)
    (p out cursor : BitVec 64) (error : Nat) : State → SepProp → Prop :=
  sepPost (fun sf => sf.sp = entry.sp ∧ CalleeSavedPreserved entry sf ∧ MallocngProcPreserved entry sf)
    (∃∗ index : Nat, ⌜index < 8 ∧ heapU8ErrorCode index = error⌝ ∗
      inputBytes p bytes ∗ memRegion (entry.sp - 112#64) 112 ∗
      (out ↦₆₄ BitVec.ofNat 64 index) ∗ memRegion (out + 8#64) 16 ∗ memRegion cursor 16)

theorem tierCU64_header_region16 (p : BitVec 64) :
    memRegion p 16 = memRegion p 8 ∗ memRegion (p + 8#64) 8 :=
  memRegion_split p 8 8 (by decide)

/-- Retain every owned byte while hiding the unspecified error cursor and
payload. The ordinal and independent reviewed error code stay explicit. -/
theorem pure_tierCU64_header_error_index [RlpTierCHeapPlaced] (s0 : State)
    (bytes : List UInt8) (p out cursor : BitVec 64) (error index : Nat)
    (hi : index < 8) (hc : heapU8ErrorCode index = error) {P R : SepProp}
    (hp : SepWP (nestedPurePC0.rebase nestedPl0.base (fun _ => none)) (s0.readReg64 .lr) s0 P
      (sepPost (fun sf => sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧ MallocngProcPreserved s0 sf) R))
    (hpre : inputBytes p bytes ∗ memRegion (s0.sp - 112#64) 112 ∗ memRegion out 24 ∗
        (cursor ↦₆₄ p) ∗ ((cursor + 8#64) ↦₆₄ BitVec.ofNat 64 bytes.length) ⊢ P := by
      simp only [inputBytes, List.map_nil, pointsToBytesRO_nil, emp_sepConj]
      sep_entail)
    (hpost : R ⊢ inputBytes p bytes ∗ memRegion (s0.sp - 112#64) 112 ∗
        (out ↦₆₄ BitVec.ofNat 64 index) ∗ memRegion (out + 8#64) 16 ∗ memRegion cursor 16 := by
      simp only [tierCU64_header_region16, inputBytes, List.map_nil, pointsToBytesRO_nil, emp_sepConj]
      sep_entail) :
    SepWP (nestedPurePC0.rebase nestedPl0.base (fun _ => none)) (s0.readReg64 .lr) s0
      (inputBytes p bytes ∗ memRegion (s0.sp - 112#64) 112 ∗ memRegion out 24 ∗
        (cursor ↦₆₄ p) ∗ ((cursor + 8#64) ↦₆₄ BitVec.ofNat 64 bytes.length))
      (tierCU64HeaderErrorPost s0 bytes p out cursor error) := by
  refine SepWP.mono (SepWP.weaken_pre hpre hp) ?_
  intro sf Q hpcf hrunf hret
  rcases hret with ⟨hregs, hQ⟩
  refine ⟨hregs, Entails.trans hQ ?_⟩
  apply Entails.sepExists_right index
  apply Entails.pure_right ⟨hi, hc⟩
  exact hpost

theorem tierCU64_header_error_model (bytes : List UInt8) (e : DecodeError)
    (he : decodeBytesList bytes = .error e) : decodeVecU64Result bytes = { error := e.code } := by
  simp [decodeVecU64Result, heapWordResult, decodeVecU64, decodeUIntList, he,
    Except.bind, Bind.bind]

theorem tierCU64_header_model_code (bytes : List UInt8) (e : DecodeError) (code : Nat)
    (he : decodeBytesList bytes = .error e)
    (hm : decodeVecU64Result bytes = { error := code }) : e.code = code := by
  exact congrArg HeapResult.error ((tierCU64_header_error_model bytes e he).symm.trans hm)

end CaseStudies.AlloyRlp.Proofs
