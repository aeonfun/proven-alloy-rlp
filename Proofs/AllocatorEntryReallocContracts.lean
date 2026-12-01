module

/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

public import CaseStudies.AlloyRlp.Proofs.AllocatorEntryFree
import all CaseStudies.AlloyRlp.Proofs.AllocatorEntryFree
public import VerifiedLibraries.Mallocng.Proofs.InternalPlaced
import all VerifiedLibraries.Mallocng.Proofs.InternalPlaced

@[expose] public section

set_option maxHeartbeats 2000000

namespace CaseStudies.AlloyRlp.Proofs.AllocatorEntry.Realloc
open VerifiedLibraries.Mallocng.Proofs CaseStudies.AlloyRlp.Proofs

open Arm64 Arm64.Obj Arm64.CType ProofLib ProofLib.SepLogic VerifiedLibraries.Mallocng

/-! Carried realloc interfaces. The malloc statement is the only behavior
hypothesis left open; all specs use the standard supervisor and the carried
library's exact loaded-code predicate. -/

attribute [simp, arm64_norm, wp_norm] heapCarriedPl13_base heapCarriedPl14_base

@[simp] theorem realloc_body_extern [HeapAllocatorCarriedPlacement]
    (b pc : BitVec 64) :
    (heapCarriedPC14.rebase b (fun _ => none)).externAt? pc = none :=
  externAt?_placedProgram_rebase_none heapCarriedLib14 heapCarriedPl14 Syscall.standard b pc

@[simp] theorem realloc_entry_extern [HeapAllocatorCarriedPlacement]
    (b pc : BitVec 64) :
    (heapCarriedPC13.rebase b (fun _ => none)).externAt? pc = none :=
  externAt?_placedProgram_rebase_none heapCarriedLib13 heapCarriedPl13 Syscall.standard b pc

def libcMallocImplPlacedTightKSpecAt (mpl : MultiPlacement)
    (γ : GhostName) (tp brkStart : BitVec 64) (b : MallocngBudget)
    (ivs0 : List (BitVec 64 × Nat)) (req : Nat) : Spec Unit :=
  let ok := decide (req ≤ MallocngMaxAllocSize)
  let bf := mallocngAllocBudget ok req b
  heapCarriedWithCL mpl {
    pre := fun (_ : Unit) s0 =>
      ⌜(s0.readReg64 .x0).toNat = req⌝ ∗
      stackFrame s0 704 ∗
      MallocngEnv mallocngIface γ (mallocngAddrsOfPlacement mpl) tp brkStart b ivs0 s0
    post := fun _ s0 sf =>
      ⌜MallocngProcPreserved s0 sf ∧
       MallocngMappedDelta 16 (MallocngTightStepBound (if ok then req else 0) b.peakCount) s0.mem sf.mem⌝ ∗
      stackFrame s0 704 ∗
      if req ≤ MallocngMaxAllocSize then
        ∃∗ p : BitVec 64,
        ∃∗ bs : List (BitVec 8),
        ∃∗ st' : MallocngSt,
          ⌜sf.readReg64 .x0 = p ∧
           sf.tpidrEl0 = tp ∧ sf.brkStart = brkStart ∧
           MallocngBlockWf p req ∧
           bs.length = req ∧
           MallocngNoOrphanMappings ivs0 (dynamicRootRegions st') s0.mem sf.mem ∧
           MallocngCountIvsWF bf (dynamicRootRegions st') st' ∧
           ∃ g' ∈ st'.groups, ∃ idx : Nat, ∃ hIdx : idx < g'.slots.length,
             g'.slots[idx]'hIdx = .liveUser p req (max req VerifiedLibraries.Mallocng.MallocngMinBlockCost) ∧
             p.toNat - (g'.slotStart idx).toNat ≤ 255 * 16 ∧
             (g'.isMmapped = true → bs = List.replicate req 0#8)⌝ ∗
          MallocngRoTablesA (mallocngAddrsOfPlacement mpl) ∗
          MallocngCoreStA γ (mallocngAddrsOfPlacement mpl) brkStart sf.brk bf.liveCost bf.peakCost st' ∗
          MallocngRuntime (mallocngAddrsOfPlacement mpl) tp ∗
          (p ↦ₛ bs) ∗
          MallocngBlockTokenK γ p req 0
      else
        ⌜sf.readReg64 .x0 = 0#64⌝ ∗
        MallocngPostEnv mallocngIface γ (mallocngAddrsOfPlacement mpl) tp brkStart bf ivs0 s0 sf
    onOom := fun _ s0 sf => ⌜MallocngTightOomCond Syscall.standard (if ok then req else 0) b.peakCount s0 sf⌝
  }

abbrev libcMallocImplPlacedTightKSpec [HeapAllocatorCarriedPlacement] :=
  libcMallocImplPlacedTightKSpecAt cmpl

/-- Exact malloc dependency for realloc at a single placement. The full spec is
`libcMallocImplPlacedTightKSpecAt`; no realloc or free behavior is assumed. -/
def AllocatorReallocMallocHyp (mpl : MultiPlacement) : Prop :=
  ∀ (γ : GhostName) (tp brkStart : BitVec 64) (b : MallocngBudget)
    (ivs0 : List (BitVec 64 × Nat)) (req : Nat),
    subroutine_ok (allocatorCarriedBlockProg mpl 9 Syscall.standard) (mpl.base 9)
      (libcMallocImplPlacedTightKSpecAt mpl γ tp brkStart b ivs0 req)

def LibcMallocImplPlacedTightKStmt [HeapAllocatorCarriedPlacement] : Prop :=
  ∀
    (γ : GhostName) (tp brkStart : BitVec 64) (b : MallocngBudget)
    (ivs0 : List (BitVec 64 × Nat)) (req : Nat),
    subroutine_ok (allocatorCarriedBlockProg cmpl 9 Syscall.standard) (cbase 9)
      (libcMallocImplPlacedTightKSpec γ tp brkStart b ivs0 req)

def libcReallocPlacedSpec [HeapAllocatorCarriedPlacement]
    (γ : GhostName) (tp brkStart p newSize : BitVec 64) (a : Nat)
    (oldBlk : Option (Nat × List (BitVec 8)))
    (b : MallocngBudget) (ivs0 : List (BitVec 64 × Nat)) : Spec Unit :=
  let ok := decide (newSize.toNat ≤ MallocngMaxAllocSize)
  let keptBs := ((oldBlk.map Prod.snd).getD []).take newSize.toNat
  let bf := mallocngReallocBudget ok oldBlk newSize.toNat b
  heapCarriedWithCL cmpl {
    pre := fun (_ : Unit) s0 =>
      ⌜s0.readReg64 .x0 = p ∧ s0.readReg64 .x1 = newSize ∧
       (OptOwn (MallocngTightInitBlock γ a)).pureWf p oldBlk⌝ ∗
      stackFrame s0 800 ∗
      MallocngEnv mallocngIface γ caddrs tp brkStart b ivs0 s0 ∗
      (OptOwn (MallocngTightInitBlock γ a)).interp p oldBlk
    post := fun _ s0 sf =>
      ⌜MallocngCallAccounting 16
         (MallocngTightStepBound (if ok then mallocngReallocRes a newSize.toNat else 0) b.peakCount)
         s0 sf⌝ ∗
      stackFrame s0 800 ∗
      MallocngPostEnv mallocngIface γ caddrs tp brkStart bf ivs0 s0 sf ∗
      if ok then
        ∃∗ q : BitVec 64,
          ⌜sf.readReg64 .x0 = q ∧
           (MallocngTightInitBlock γ a).pureWf q (newSize.toNat, keptBs)⌝ ∗
          (MallocngTightInitBlock γ a).interp q (newSize.toNat, keptBs)
      else
        ⌜sf.readReg64 .x0 = 0#64⌝ ∗
        (OptOwn (MallocngTightInitBlock γ a)).interp p oldBlk
    onOom := fun _ s0 sf =>
      ⌜MallocngTightOomCond Syscall.standard (if ok then newSize.toNat else 0) b.peakCount s0 sf⌝
  }

def LibcReallocPlacedStmt [HeapAllocatorCarriedPlacement] : Prop :=
  ∀
    (γ : GhostName) (tp brkStart p newSize : BitVec 64) (a : Nat)
    (oldBlk : Option (Nat × List (BitVec 8)))
    (b : MallocngBudget) (ivs0 : List (BitVec 64 × Nat)),
    subroutine_ok (allocatorCarriedBlockProg cmpl 14 Syscall.standard) (cbase 14)
      (libcReallocPlacedSpec γ tp brkStart p newSize a oldBlk b ivs0)

theorem call_placed_libcMallocImpl_tightK [HeapAllocatorCarriedPlacement]
    (h : LibcMallocImplPlacedTightKStmt)
    {P : Program} (γ : GhostName) (tp brkStart : BitVec 64) (b : MallocngBudget)
    (ivs0 : List (BitVec 64 × Nat)) (req : Nat)
    (hext : ∀ pc, P.externAt? pc = none := by
      intro pc; simp [Program.rebase, PlacedLib.program, Program.externAt?, Program.hookAtOff?])
    (hsvc : P.svc = Syscall.standard := by rfl) :
    subroutine_ok P (cbase 9) (libcMallocImplPlacedTightKSpec γ tp brkStart b ivs0 req) :=
  subroutine_ok_block_to_block (j := 9) (by decide) (h γ tp brkStart b ivs0 req) hext hsvc

theorem call_placed_libcRealloc [HeapAllocatorCarriedPlacement] (h : LibcReallocPlacedStmt)
    {P : Program} (γ : GhostName) (tp brkStart p newSize : BitVec 64) (a : Nat)
    (oldBlk : Option (Nat × List (BitVec 8)))
    (b : MallocngBudget) (ivs0 : List (BitVec 64 × Nat))
    (hext : ∀ pc, P.externAt? pc = none := by
      intro pc; simp [Program.rebase, PlacedLib.program, Program.externAt?, Program.hookAtOff?])
    (hsvc : P.svc = Syscall.standard := by rfl) :
    subroutine_ok P (cbase 14) (libcReallocPlacedSpec γ tp brkStart p newSize a oldBlk b ivs0) :=
  subroutine_ok_block_to_block (j := 14) (by decide) (h γ tp brkStart p newSize a oldBlk b ivs0)
    hext hsvc
end CaseStudies.AlloyRlp.Proofs.AllocatorEntry.Realloc
