/-
Copyright 2026 Google LLC

Model definitions copied from VerifiedLibraries/Mallocng/Proofs/GhostToken.lean (Apache-2.0).
-/

module

public import CaseStudies.AlloyRlp.Spec.AllocatorPrimitives
public import VerifiedLibraries.Mallocng.Spec.Top
public import ProofLib
public import CaseStudies.AlloyRlp.Spec.AllocatorModel.SizeClasses

set_option autoImplicit false

@[expose] public section
namespace CaseStudies.AlloyRlp.AllocatorModel
open Arm64 ProofLib VerifiedLibraries.Mallocng
open AllocatorPrimitives

/-- Computable injection `(a, b) ↦ (2 ^ a) * (2 * b + 1)` splitting a single `GhostName` (`Nat`)
    into an independent live-block ghost name and an `auxv`-snapshot ghost name. -/
def natPair (a b : Nat) : Nat :=
  (2 ^ a) * (2 * b + 1)

def natUnpair (n : Nat) : Nat × Nat :=
  if _ : n = 0 then (0, 0)
  else if n % 2 = 0 then
    let p := natUnpair (n / 2)
    (p.1 + 1, p.2)
  else
    (0, n / 2)
termination_by n
decreasing_by omega

abbrev liveGhost (γ : GhostName) : GhostName := (natUnpair γ).1

abbrev auxvGhost (γ : GhostName) : GhostName := (natUnpair γ).2

/-- Ghost live-block map: `req p = some n` iff `p` is a live block of request size `n`; `ov p` is
    the recorded alignment-overhead bound of `p` (meaningful only while `req p ≠ none`). -/
structure MallocngLiveMap where
  req : BitVec 64 → Option Nat
  ov  : BitVec 64 → Nat

instance : CoeFun MallocngLiveMap (fun _ => BitVec 64 → Option Nat) := ⟨MallocngLiveMap.req⟩

def MallocngLiveMap.enc (L : MallocngLiveMap) : BitVec 64 → Option Nat :=
  fun q => (L.req q).map (natPair (L.ov q))

/-- Authoritative live-allocation ghost map component of `γ`. -/
def MallocngLiveAuth (γ : GhostName) (L : MallocngLiveMap) : SepProp :=
  AllocatorPrimitives.ghostMapAuth (liveGhost γ) L.enc

/-- Pure alignment and bounds invariant carried by every live `mallocng` block token `Block γ p n`. -/
abbrev MallocngBlockWf (p : BitVec 64) (n : Nat) : Prop :=
  p ≠ 0#64 ∧ 16 ∣ p.toNat ∧ p.toNat + n ≤ 2 ^ 48 ∧ n ≤ MallocngMaxAllocSize

/-- Overhead-indexed block token: `MallocngBlockWf p n` plus the fragment `p ↦ natPair k n`, so the
    authoritative map records `ov p = k`. -/
def MallocngBlockTokenK (γ : GhostName) (p : BitVec 64) (n k : Nat) : SepProp :=
  ⌜MallocngBlockWf p n⌝ ∗ AllocatorPrimitives.ghostMapElem (liveGhost γ) p (natPair k n)

/-- Concrete per-block ghost ownership token `Block γ p n` (overhead hidden). -/
def MallocngBlockToken (γ : GhostName) (p : BitVec 64) (n : Nat) : SepProp :=
  ∃∗ k : Nat, MallocngBlockTokenK γ p n k

/-- Concrete startup `auxv` snapshot `(preEntries, randPtr, sufEntries, nullVal, sec)` preserved
    across `mallocngIface.MallocngCore` for post-allocator `getauxval` teardown. -/
abbrev MallocngAuxvSnap : Type :=
  List (BitVec 64 × BitVec 64) × BitVec 64 × List (BitVec 64 × BitVec 64) × BitVec 64 × BitVec 64

def encodePairList : List (BitVec 64 × BitVec 64) → Nat
  | [] => 0
  | (t, v) :: rest => natPair (natPair t.toNat v.toNat) (encodePairList rest) + 1

def encodeAuxvSnap (auxvPtr : BitVec 64) (snap : MallocngAuxvSnap) : Nat :=
  let (pre, randPtr, suf, nullVal, sec) := snap
  natPair auxvPtr.toNat
    (natPair (encodePairList pre)
      (natPair randPtr.toNat
        (natPair (encodePairList suf)
          (natPair nullVal.toNat sec.toNat))))

end CaseStudies.AlloyRlp.AllocatorModel
