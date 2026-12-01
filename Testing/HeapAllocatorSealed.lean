module

import CaseStudies.AlloyRlp.Proofs.HeapAllocatorSealed

namespace CaseStudies.AlloyRlp.Testing
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng
open CaseStudies.AlloyRlp.Proofs

/- The extra mode preserves both entire reviewed bundles; no new interface
law or allocator assumption is required to construct their proofs. -/
example (J : MallocngIface) (hf : MallocngTopFacts J) :
    MallocngTopFacts (sealedIface J) := sealed_topFacts J hf

example {J : MallocngIface} {mpl : MultiPlacement}
    (hAlloc : AllocatorContract J mpl) : AllocatorContract (sealedIface J) mpl :=
  sealed_allocatorContract hAlloc

/- Its initial ghost mode is deliberately different from the normal modes
chosen by startup. Arbitrary HeapContext does not require startup reachability. -/
example (J : MallocngIface) (A : VerifiedLibraries.Mallocng.MallocngAddrs)
    (tp brkStart brk : BitVec 64) (b : MallocngBudget) (ivs : List (BitVec 64 × Nat)) :
    (sealedIface J).MallocngHeap 0 A tp brkStart brk b ivs =
      sealedCore A b ivs ∗ MallocngRuntime A tp := rfl

example (J : MallocngIface) (p : BitVec 64) (n : Nat) :
    (sealedIface J).Block 0 p n = ⌜False⌝ := rfl

/- Concrete pure-spec witness for the smallest nonempty successful list.
The impossibility below is a postcondition statement, not an execution. -/
example : decodeVecU8Result [0xc1, 0x01] =
    { payload := [0x01], length := 1, consumed := 2 } := by decide

example (J : MallocngIface) (mpl : MultiPlacement) (h : HeapContext)
    (initial : List UInt8) (m : CallMemory) (s0 sf : State) :
    (heapCallSpec mpl { h with iface := sealedIface J, γ := 0 }
      (decoderArgs [0xc1, 0x01]) [0xc1, 0x01] initial 1
      (decodeVecU8Result [0xc1, 0x01])).post m s0 sf ⊢ ⌜False⌝ :=
  sealed_post_false J mpl h _ _ initial 1 _ m s0 sf (by decide) (by decide)

end CaseStudies.AlloyRlp.Testing
