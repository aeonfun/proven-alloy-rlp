module

public import CaseStudies.AlloyRlp.Proofs.NonVacuityModel
public import CaseStudies.AlloyRlp.Spec.TierCContracts

@[expose] public section
namespace CaseStudies.AlloyRlp.NonVacuity
open Arm64 Arm64.Obj ProofLib ProofLib.Disproof
open Proofs.AllocatorEntry
set_option maxRecDepth 200000
set_option maxHeartbeats 8000000

def pureDataRegions (lib : MultiPlacedLib) (mpl : MultiPlacement) : List DisproofRegion :=
  lib.data.map fun d =>
    if d.readOnly then .roBytes (mpl.ρ d.sym) (lib.patchedData mpl d)
    else .rwBytes (mpl.ρ d.sym) (lib.patchedData mpl d)

abbrev pureLibraryData (lib : MultiPlacedLib) (mpl : MultiPlacement) := lib.dataInit mpl

theorem pureDataRegions_own (lib : MultiPlacedLib) (mpl : MultiPlacement) :
    DisproofRegion.listToSepProp (pureDataRegions lib mpl) = pureLibraryData lib mpl := by
  rw [regionsOwn_eq_sepAll]
  unfold pureDataRegions pureLibraryData MultiPlacedLib.dataInit
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro d hd
  dsimp only [Function.comp_def]
  split <;> rfl

def pureCallerRegions (bytes initial : List UInt8) : List DisproofRegion :=
  [.roBytes modelCall.input (bytes.map UInt8.toBitVec),
   .rwBytes modelCall.output (initial.map UInt8.toBitVec),
   .rwRegion (modelSp - 4096#64) 4096]

def pureCallerData (bytes initial : List UInt8) : SepProp :=
  inputBytes modelCall.input bytes ∗ pointsToBytes modelCall.output (initial.map UInt8.toBitVec) ∗
    memRegion (modelSp - 4096#64) 4096

theorem pureCallerRegions_own (bytes initial : List UInt8) :
    DisproofRegion.listToSepProp (pureCallerRegions bytes initial) = pureCallerData bytes initial := rfl

def pureRegions (lib : MultiPlacedLib) (mpl : MultiPlacement) (bytes initial : List UInt8) :=
  pureCallerRegions bytes initial ++ pureDataRegions lib mpl

/-- Finite geometric obligations; no correctness or allocator assumption occurs here. -/
def PureLayout (lib : MultiPlacedLib) (mpl : MultiPlacement) (bytes initial : List UInt8) : Prop :=
  RegionsPairwiseDisjointB ((pureRegions lib mpl bytes initial).map DisproofRegion.toSpec) = true ∧
  (modelPrograms lib mpl).all (fun p => decide
    (p.base.toNat % 4 = 0 ∧ p.base.toNat + p.code.length ≤ coverSize)) = true ∧
  (modelPrograms lib mpl).Pairwise (fun p q =>
    p.base.toNat + p.code.length ≤ q.base.toNat ∨ q.base.toNat + q.code.length ≤ p.base.toNat) ∧
  ((modelPrograms lib mpl).all fun p => ((pureRegions lib mpl bytes initial).map DisproofRegion.toSpec).all
    fun r => (MemRegionSpec.mk p.base p.code.length Perm.rx []).disjointB r) = true ∧
  ((pureRegions lib mpl bytes initial).map DisproofRegion.toSpec).all
    (fun r => decide (r.base.toNat + r.len ≤ coverSize)) = true

instance (lib : MultiPlacedLib) (mpl : MultiPlacement) (bytes initial : List UInt8) :
    Decidable (PureLayout lib mpl bytes initial) := inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _))

theorem pure_memory (lib : MultiPlacedLib) (mpl : MultiPlacement) (bytes initial : List UInt8)
    (hl : PureLayout lib mpl bytes initial) :
    ∃ m : Memory, lib.CodeLoaded mpl m ∧
      m ⊨ pureCallerData bytes initial ∗ pureLibraryData lib mpl ∧
      ∀ a : BitVec 64, (m.perm a).mapped = true → a.toNat < coverSize := by
  obtain ⟨hdisj, hshape, hsep, hfresh, hcover⟩ := hl
  have hs : ∀ p ∈ modelPrograms lib mpl,
      p.base.toNat % 4 = 0 ∧ p.base.toNat + p.code.length ≤ 2^64 := by
    intro p hp
    have hh := of_decide_eq_true (List.all_eq_true.mp hshape p hp)
    exact ⟨hh.1, Nat.le_trans hh.2 (by decide)⟩
  have hf : ∀ p ∈ modelPrograms lib mpl, ∀ a, InRegion p.base p.code.length a →
      (buildRegionsMem ((pureRegions lib mpl bytes initial).map DisproofRegion.toSpec)).perm a = none := by
    intro p hp a ha
    apply buildRegionsMem_perm_none
    intro r hr
    have hd := (MemRegionSpec.disjointB_iff _ _).mp
      (List.all_eq_true.mp (List.all_eq_true.mp hfresh p hp) r hr)
    exact DisjointRegions.not_inRegion_right hd (by
      change p.code.length ≤ 2^64
      have := (hs p hp).2
      omega) ha
  obtain ⟨m, hloaded, hres, hout⟩ := codeImages_with_frame (modelPrograms lib mpl)
    (buildRegionsMem ((pureRegions lib mpl bytes initial).map DisproofRegion.toSpec))
    (DisproofRegion.listToSepProp (pureRegions lib mpl bytes initial)) hs hsep
    (buildRegionsMem_satisfies _ hdisj) hf
  refine ⟨m, ?_, ?_, ?_⟩
  · intro i hi
    exact hloaded _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)
  · simpa only [pureRegions, regionsOwn_append, pureCallerRegions_own, pureDataRegions_own] using hres
  · intro a ha
    by_cases hin : ∃ p ∈ modelPrograms lib mpl, InRegion p.base p.code.length a
    · obtain ⟨p, hp, ha⟩ := hin
      exact region_address_bound _ _ _
        (of_decide_eq_true (List.all_eq_true.mp hshape p hp)).2 ha
    · have he := hout a (by simpa using hin)
      have hm : ((buildRegionsMem ((pureRegions lib mpl bytes initial).map DisproofRegion.toSpec)).perm a).mapped = true := by
        simpa only [Memory.perm, he] using ha
      exact regionsMem_covered _ (fun r hr => of_decide_eq_true (List.all_eq_true.mp hcover r hr)) a hm

def bufferSpec (lib : MultiPlacedLib) (mpl : MultiPlacement)
    (args : CallMemory → List (Reg × BitVec 64))
    (input initial : List UInt8) (result : CallMemory → Nat × List UInt8)
    (extra : Prop := True) (inputAlign outputAlign : Nat := 1) : Spec CallMemory where
  pre := fun m s =>
    ⌜(∀ rv ∈ args m, s.readReg64 rv.1 = rv.2) ∧
      s.sp = m.sp ∧ scratchBytes ≤ m.sp.toNat ∧
      m.input ≠ 0#64 ∧ m.output ≠ 0#64 ∧
      input.length < 2^63 ∧ initial.length < 2^63 ∧
      m.input.toNat + input.length ≤ 2^64 ∧
      m.output.toNat + initial.length ≤ 2^64 ∧
      m.input.toNat % inputAlign = 0 ∧ m.output.toNat % outputAlign = 0 ∧ extra⌝ ∗
    inputBytes m.input input ∗
    pointsToBytes m.output (initial.map UInt8.toBitVec) ∗
    memRegion (m.sp - BitVec.ofNat 64 scratchBytes) scratchBytes ∗
    lib.dataInit mpl
  post := fun m s0 sf =>
    ⌜sf.readReg64 .x0 = BitVec.ofNat 64 (result m).1 ∧ NonHeapProcPreserved s0 sf⌝ ∗
    inputBytes m.input input ∗
    pointsToBytes m.output ((result m).2.map UInt8.toBitVec) ∗
    memRegion (m.sp - BitVec.ofNat 64 scratchBytes) scratchBytes ∗
    lib.dataInit mpl

def purePlacement (lib : MultiPlacedLib) : MultiPlacement where
  base i := BitVec.ofNat 64 (0x100000 + i * 0x10000)
  ρ s := BitVec.ofNat 64 (0x1000000 + (lib.data.map (·.sym)).idxOf s * 0x10000)

theorem bufferCallWitness (lib : MultiPlacedLib) (mpl : MultiPlacement) (name : String)
    (args : CallMemory → List (Reg × BitVec 64)) (bytes initial : List UInt8)
    (result : CallMemory → Nat × List UInt8) (extra : Prop) (inputAlign outputAlign : Nat)
    (hp : lib.Placeable mpl) (hl : PureLayout lib mpl bytes initial)
    (ha : ArgsFit (args modelCall))
    (hb : bytes.length < 2^63 ∧ initial.length < 2^63 ∧
      modelCall.input.toNat + bytes.length ≤ 2^64 ∧ modelCall.output.toNat + initial.length ≤ 2^64 ∧
      modelCall.input.toNat % inputAlign = 0 ∧ modelCall.output.toNat % outputAlign = 0 ∧ extra) :
    CallWitness lib mpl name (bufferSpec lib mpl args bytes initial result extra inputAlign outputAlign) modelCall := by
  obtain ⟨m, hcl, hm, _⟩ := pure_memory lib mpl bytes initial hl
  refine ⟨modelState m (lib.fnAddr mpl name) (args modelCall), hp, hcl,
    ⟨rfl, rfl, (by change (modelState Memory.empty 0#64 []).spAligned = true; decide +kernel)⟩, ?_⟩
  rw [bufferSpec, satisfies_pure_sepConj]
  refine ⟨⟨modelState_args _ _ _ ha, rfl, by decide, by decide, by decide, hb⟩, ?_⟩
  simpa only [pureCallerData, modelCall, scratchBytes, sepConj_assoc, modelState] using hm

end CaseStudies.AlloyRlp.NonVacuity
