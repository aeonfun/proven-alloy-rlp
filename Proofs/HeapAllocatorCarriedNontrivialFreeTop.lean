module

public import CaseStudies.AlloyRlp.Proofs.Carried.NontrivialFreeStage1
public import CaseStudies.AlloyRlp.Proofs.HeapAllocatorCarriedSpecs

@[expose] public section

namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib ProofLib.SepLogic VerifiedLibraries.Mallocng
open VerifiedLibraries.Mallocng.Proofs
open TierCFree

/-! ## The carried allocator's top-level `nontrivial_free` contract

Upstream states `nontrivialFreeTopPlacedSpec` (`PlacedLibcFreeHelpers.lean`) over the stock
`mallocngLib` table and the `MallocngMultiPlacement` class. The carried port needs the same contract
at the carried class, so this is an exact transcription with `maddrs` replaced by `caddrs`, `mmpl` by
`cmpl`, and `withCL` by `heapCarriedWithCL`. Nothing is weakened.

It lives here rather than beside `heapCarriedWithCL` because its postcondition mentions `NfRetSep`,
which the carried chain *redefines* in `Carried/NontrivialFreeStage1`. Referring to it from a module
that does not import that stage would silently capture the **upstream** `NfRetSep`, and then the
carried proof's `dsimp only [NfRetSep]` would fail to unfold the hypothesis atom. -/

/-- The carried mirror of `nontrivialFreeTopPlacedSpec`. -/
def heapCarriedNontrivialFreeTopPlacedSpec [HeapAllocatorCarriedPlacement]
    (γ : GhostName) (brkStart : BitVec 64) (b : MallocngBudget)
    (st : MallocngSt) (g : GroupDesc) (idx : Nat) : Spec Unit :=
  heapCarriedWithCL cmpl {
    pre := fun (_ : Unit) s0 =>
      ⌜s0.readReg64 .x0 = g.metaPtr ∧
       s0.readReg64 .x1 = BitVec.ofNat 64 idx ∧
       g ∈ st.groups ∧
       ∃ hIdx : idx < g.slots.length, g.slots[idx]'hIdx = .claimed⌝ ∗
      stackFrame s0 224 ∗
      MallocngRoTablesA caddrs ∗
      MallocngCoreStInflightA 1 γ caddrs brkStart s0.brk b.liveCost b.peakCost st
    post := fun (_ : Unit) s0 sf =>
      ∃∗ st' : MallocngSt,
        ⌜MallocngProcPreserved s0 sf ∧
         sf.brk = s0.brk ∧
         sf.tpidrEl0 = s0.tpidrEl0 ∧
         sf.mem.perm = s0.mem.perm ∧
         MallocngMappedDelta 0 0 s0.mem sf.mem ∧
         totalLiveCount st' ≤ totalLiveCount st ∧
         (dynamicRootRegions st').length ≤ (dynamicRootRegions st).length ∧
         st'.metaAreas.length ≤ st.metaAreas.length ∧
         Cost.GroupsGrpMono st.groups st'.groups⌝ ∗
        stackFrame s0 224 ∗
        MallocngRoTablesA caddrs ∗
        MallocngCoreStA γ caddrs brkStart s0.brk b.liveCost b.peakCost st' ∗
        if sf.readReg64 .x1 = 0#64 then
          ⌜dynamicRootRegions st' = dynamicRootRegions st⌝
        else
          let miBase := sf.readReg64 .x0
          let miLen := (sf.readReg64 .x1).toNat
          ⌜0 < miLen ∧
           4096 ∣ miBase.toNat ∧
           4096 ∣ miLen ∧
           miBase.toNat + miLen ≤ 2 ^ 48 ∧
           (∀ a : BitVec 64, MallocngInIntervals (dynamicRootRegions st) a →
             InRegion miBase miLen a ∨ MallocngInIntervals (dynamicRootRegions st') a)⌝ ∗
          memRegion miBase miLen ∗
          memMapped miBase miLen
  }

end CaseStudies.AlloyRlp.Proofs
