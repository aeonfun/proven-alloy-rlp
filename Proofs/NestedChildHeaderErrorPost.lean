module

public import CaseStudies.AlloyRlp.Proofs.NestedChildHeaderFail
public import CaseStudies.AlloyRlp.Proofs.HeapVecU8HeaderOnly
public import CaseStudies.AlloyRlp.Proofs.HeapVecU8Cleanup

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

def nestedChildHeaderErrorPost (entry : State) (bytes : List UInt8)
    (p out slice : BitVec 64) (error : Nat) : State → SepProp → Prop :=
  sepPost (fun sf => sf.sp = entry.sp ∧ CalleeSavedPreserved entry sf ∧ MallocngProcPreserved entry sf)
    (∃∗ index : Nat, ⌜index < 10 ∧ heapU8ErrorCode index = error⌝ ∗
      inputBytes p bytes ∗ memRegion (entry.sp - 128#64) 128 ∗
      nestedChildErr out (BitVec.ofNat 64 index) ∗ memRegion slice 16)

/-- Turn a checked Rust ordinal return into the independent reviewed error
code, keeping all unspecified Result payload and cursor bytes owned. -/
theorem pure_nestedChild_header_error_index [RlpTierCHeapPlaced] (s0 : State)
    (bytes : List UInt8) (p out slice : BitVec 64) (error index : Nat)
    (hi : index < 10) (hc : heapU8ErrorCode index = error)
    (hp : SepWP (nestedChildPurePC10.rebase nestedChildPl10.base (fun _ => none)) (s0.readReg64 .lr) s0
      (inputBytes p bytes ∗ memRegion (s0.sp - 128#64) 128 ∗ memRegion out 32 ∗
        (slice ↦₆₄ p) ∗ ((slice + 8#64) ↦₆₄ BitVec.ofNat 64 bytes.length))
      (sepPost (fun sf => sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧ MallocngProcPreserved s0 sf)
        (inputBytes p bytes ∗ memRegion (s0.sp - 128#64) 128 ∗
          nestedChildErr out (BitVec.ofNat 64 index) ∗ memRegion slice 16))) :
    SepWP (nestedChildPurePC10.rebase nestedChildPl10.base (fun _ => none)) (s0.readReg64 .lr) s0
      (inputBytes p bytes ∗ memRegion (s0.sp - 128#64) 128 ∗ memRegion out 32 ∗
        (slice ↦₆₄ p) ∗ ((slice + 8#64) ↦₆₄ BitVec.ofNat 64 bytes.length))
      (nestedChildHeaderErrorPost s0 bytes p out slice error) := by
  refine SepWP.mono hp ?_
  intro sf Q hpcf hrunf hret
  rcases hret with ⟨hregs, hQ⟩
  refine ⟨hregs, Entails.trans hQ ?_⟩
  apply Entails.trans (Entails.pure_right (And.intro hi hc) (Entails.refl _))
  exact Entails.sepExists_intro (P := fun i : Nat =>
    ⌜i < 10 ∧ heapU8ErrorCode i = error⌝ ∗ inputBytes p bytes ∗
      memRegion (s0.sp - 128#64) 128 ∗ nestedChildErr out (BitVec.ofNat 64 i) ∗ memRegion slice 16) index

theorem nestedChild_header_error_model (bytes : List UInt8) (e : DecodeError)
    (he : decodeBytesList bytes = .error e) : decodeVecU8Result bytes = { error := e.code } := by
  simp [decodeVecU8Result, heapByteResult, decodeVecU8, decodeUIntList, he,
    Except.bind, Bind.bind, Except.map]

end CaseStudies.AlloyRlp.Proofs
