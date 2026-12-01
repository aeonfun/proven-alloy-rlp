module

public import CaseStudies.AlloyRlp.Proofs.AllocatorEntryMallocInternalPlaced
import all CaseStudies.AlloyRlp.Proofs.AllocatorEntryMallocInternalPlaced
public import VerifiedLibraries.Mallocng.Proofs.Cost.TokSpecs
import all VerifiedLibraries.Mallocng.Proofs.Cost.TokSpecs

@[expose] public section

set_option maxHeartbeats 2000000

set_option autoImplicit false

namespace CaseStudies.AlloyRlp.Proofs.AllocatorEntry.Malloc
open Arm64 Arm64.Obj Arm64.CType ProofLib VerifiedLibraries.Mallocng
open VerifiedLibraries.Mallocng.Proofs CaseStudies.AlloyRlp.Proofs

/-! The upstream token-generic implementation contracts, using carried loading.
The public token-generic C specification is reused directly from upstream. -/

def libcMallocImplPlacedTokSpec [HeapAllocatorCarriedPlacement]
    (B : GhostName → BitVec 64 → Nat → Nat → SepProp)
    (γ : GhostName) (tp brkStart : BitVec 64) (b : MallocngBudget)
    (ivs0 : List (BitVec 64 × Nat)) (req : Nat) : Spec Unit :=
  let ok := decide (req ≤ MallocngMaxAllocSize)
  let bf := mallocngAllocBudget ok req b
  heapCarriedWithCL cmpl {
    pre := fun (_ : Unit) s0 =>
      ⌜(s0.readReg64 .x0).toNat = req⌝ ∗
      stackFrame s0 704 ∗
      MallocngEnv mallocngIface γ caddrs tp brkStart b ivs0 s0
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
          MallocngRoTablesA caddrs ∗
          MallocngCoreStA γ caddrs brkStart sf.brk bf.liveCost bf.peakCost st' ∗
          MallocngRuntime caddrs tp ∗
          (p ↦ₛ bs) ∗
          B γ p req 16
      else
        ⌜sf.readReg64 .x0 = 0#64⌝ ∗
        MallocngPostEnv mallocngIface γ caddrs tp brkStart bf ivs0 s0 sf
    onOom := fun _ s0 sf => ⌜MallocngTightOomCond Syscall.standard (if ok then req else 0) b.peakCount s0 sf⌝
  }

/-- Placed `__libc_malloc_impl(req)` (`blk09`, `704` B stack) returning `B γ p req 16`. -/
def LibcMallocImplPlacedTokStmt (B : GhostName → BitVec 64 → Nat → Nat → SepProp) : Prop :=
  ∀ [HeapAllocatorCarriedPlacement]
    (γ : GhostName) (tp brkStart : BitVec 64) (b : MallocngBudget)
    (ivs0 : List (BitVec 64 × Nat)) (req : Nat),
    subroutine_ok (allocatorCarriedBlockProg cmpl 9 Syscall.standard) (cbase 9)
      (libcMallocImplPlacedTokSpec B γ tp brkStart b ivs0 req)

/-- Placed `default_malloc(req)` / `malloc(req)` (`blk04`, `704` B stack) returning `B γ p req 16`. -/
def DefaultMallocPlacedTokStmt (B : GhostName → BitVec 64 → Nat → Nat → SepProp) : Prop :=
  ∀ [HeapAllocatorCarriedPlacement]
    (γ : GhostName) (tp brkStart : BitVec 64) (b : MallocngBudget)
    (ivs0 : List (BitVec 64 × Nat)) (req : Nat),
    subroutine_ok (allocatorCarriedBlockProg cmpl 4 Syscall.standard) (cbase 4)
      (libcMallocImplPlacedTokSpec B γ tp brkStart b ivs0 req)

theorem call_placed_defaultMalloc_tok [HeapAllocatorCarriedPlacement]
    {B : GhostName → BitVec 64 → Nat → Nat → SepProp} (h : DefaultMallocPlacedTokStmt B)
    {P : Program} (γ : GhostName) (tp brkStart : BitVec 64) (b : MallocngBudget)
    (ivs0 : List (BitVec 64 × Nat)) (req : Nat)
    (hext : ∀ pc, P.externAt? pc = none := by
      intro pc; simp [Program.rebase, PlacedLib.program, Program.externAt?, Program.hookAtOff?])
    (hsvc : P.svc = Syscall.standard := by rfl) :
    subroutine_ok P (cbase 4) (libcMallocImplPlacedTokSpec B γ tp brkStart b ivs0 req) :=
  subroutine_ok_block_to_block (j := 4) (by decide) (h γ tp brkStart b ivs0 req) hext hsvc

theorem DefaultMallocPlacedTightStmt.toTok (h : DefaultMallocPlacedTightStmt) :
    DefaultMallocPlacedTokStmt mallocngOldTok := h

end CaseStudies.AlloyRlp.Proofs.AllocatorEntry.Malloc
