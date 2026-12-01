/-
Copyright 2026 Google LLC

Model definitions copied from VerifiedLibraries/Mallocng/Proofs/Cells.lean (Apache-2.0).
-/

module

public import CaseStudies.AlloyRlp.Spec.AllocatorPrimitives
public import VerifiedLibraries.Mallocng.Spec.Top
public import ProofLib
public import CaseStudies.AlloyRlp.Spec.AllocatorModel.GhostToken

set_option autoImplicit false

@[expose] public section
namespace CaseStudies.AlloyRlp.AllocatorModel
open Arm64 ProofLib VerifiedLibraries.Mallocng
open AllocatorPrimitives

/-- Separating conjunction of `f x` across `xs : List α`. -/
def BigSep {α : Type} (f : α → SepProp) : List α → SepProp
  | [] => emp
  | x :: xs => f x ∗ BigSep f xs

/-- Separating conjunction of `f x` over elements `x ∈ dom` satisfying `keep x`. -/
def SetSep {α : Type} (dom : List α) (keep : α → Prop) [DecidablePred keep]
    (f : α → SepProp) : SepProp :=
  BigSep (fun x => if keep x then f x else emp) dom

/-- List of `n` consecutive 64-bit addresses `[base, base + 1, ..., base + (n - 1)]`. -/
def rangeAddrs (base : BitVec 64) (n : Nat) : List (BitVec 64) :=
  (List.range n).map (fun i => base + BitVec.ofNat 64 i)

/-- Extract the `n`-byte list `[val base, val (base + 1), ..., val (base + n - 1)]` from `val`. -/
def readBytesFromMap (val : BitVec 64 → BitVec 8) (base : BitVec 64) (n : Nat) : List (BitVec 8) :=
  (rangeAddrs base n).map val

/-- Flat read-write (`↦₈`) byte map over `dom` gated by `keep`. -/
def ByteMap (dom : List (BitVec 64)) (keep : BitVec 64 → Prop) [DecidablePred keep]
    (val : BitVec 64 → BitVec 8) : SepProp :=
  SetSep dom keep (fun a => a ↦₈ val a)

/-- Flat `PROT_NONE` (`↦₈ₙ`) byte map over `dom` gated by `keep`. -/
def ProtNoneByteMap (dom : List (BitVec 64)) (keep : BitVec 64 → Prop) [DecidablePred keep]
    (val : BitVec 64 → BitVec 8) : SepProp :=
  SetSep dom keep (fun a => a ↦₈ₙ val a)

/-- Flat `AllocatorPrimitives.memMapped · 1` virtual-address reservation set over `dom` gated by `keep`. -/
def MappedSet (dom : List (BitVec 64)) (keep : BitVec 64 → Prop) [DecidablePred keep] : SepProp :=
  SetSep dom keep (fun a => AllocatorPrimitives.memMapped a 1)

end CaseStudies.AlloyRlp.AllocatorModel
