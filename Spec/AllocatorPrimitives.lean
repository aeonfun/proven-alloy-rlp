/-
Copyright 2026 Google LLC

Definitions reproduced from ProofLib/SepLogic.lean, SepLogic/Defs.lean and
SepLogic/Bytes.lean, licensed under the Apache License, Version 2.0.
You may obtain a copy at https://www.apache.org/licenses/LICENSE-2.0.
Unless required by applicable law or agreed to in writing, software is
distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND.
-/

module

public import Arm64

/-!
Specification-only spellings of the nine foundational predicates and byte
operations used by the concrete upstream mallocng model. Their equality to
the existing ProofLib spellings is proved in Proofs/AllocatorPrimitives.
These definitions prepare a model relocation without modifying ProofLib or
Arm64. They do not change either reviewed allocator or decoder contract.
-/

@[expose] public section
namespace CaseStudies.AlloyRlp.AllocatorPrimitives
open Arm64

def ghostMapAuthHeap (γ : GhostName) (L : BitVec 64 → Option Nat) : Heap :=
  { phys := fun _ => none
    auth := fun γ' k => if γ' = γ then some (L k) else none
    frag := fun _ _ => none }

def ghostMapElemHeap (γ : GhostName) (p : BitVec 64) (v : Nat) : Heap :=
  { phys := fun _ => none
    auth := fun _ _ => none
    frag := fun γ' k => if γ' = γ ∧ k = p then some v else none }

def ghostMapAuth (γ : GhostName) (L : BitVec 64 → Option Nat) : SepProp :=
  ⟨fun h => h = ghostMapAuthHeap γ L⟩

def ghostMapElem (γ : GhostName) (p : BitVec 64) (v : Nat) : SepProp :=
  ⟨fun h => h = ghostMapElemHeap γ p v⟩

def mappedHeap (base : BitVec 64) (len : Nat) : Heap :=
  { phys := fun _ => none, mapped := fun a => decide (InRegion base len a) }

@[inline] def memMapped (base : BitVec 64) (len : Nat) : SepProp :=
  ⟨fun h => h = mappedHeap base len⟩

def unpack64 (v : BitVec 64) : List (BitVec 8) :=
  [v.extractLsb' 0 8, v.extractLsb' 8 8, v.extractLsb' 16 8, v.extractLsb' 24 8,
   v.extractLsb' 32 8, v.extractLsb' 40 8, v.extractLsb' 48 8, v.extractLsb' 56 8]

def unpack32 (w : BitVec 32) : List (BitVec 8) :=
  [w.extractLsb' 0 8, w.extractLsb' 8 8, w.extractLsb' 16 8, w.extractLsb' 24 8]

def unpack16 (w : BitVec 16) : List (BitVec 8) :=
  [w.extractLsb' 0 8, w.extractLsb' 8 8]

end CaseStudies.AlloyRlp.AllocatorPrimitives
