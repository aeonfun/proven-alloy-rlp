module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorTransport
public import CaseStudies.AlloyRlp.Proofs.HeapAllocatorBaseMatch

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng
open VerifiedLibraries.Mallocng.Proofs

/-- The Tier C allocator record has exactly the reviewed static-data addresses.
Only its unused nominal base selects the errno block. -/
theorem tierCAllocator_addrs (mpl : MultiPlacement) :
    mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement mpl)) =
      { heapMallocngAddrs mpl with base := mpl.base 20 } := by
  rfl

/-- Concrete-interface environment transport uses the proved base irrelevance,
with no law assumed about an arbitrary abstract interface. -/
theorem tierCAllocator_env_match (mpl : MultiPlacement) (γ : GhostName)
    (tp brkStart : BitVec 64) (b : MallocngBudget) (ivs : List (BitVec 64 × Nat)) (s : State) :
    MallocngEnv mallocngIface γ (heapMallocngAddrs mpl) tp brkStart b ivs s =
      MallocngEnv mallocngIface γ
        (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement mpl)))
        tp brkStart b ivs s := by
  rw [tierCAllocator_addrs]
  exact mallocngEnv_base_irrel γ (heapMallocngAddrs mpl) (mpl.base 20) tp brkStart b ivs s

theorem tierCAllocator_postEnv_match (mpl : MultiPlacement) (γ : GhostName)
    (tp brkStart : BitVec 64) (b : MallocngBudget) (ivs : List (BitVec 64 × Nat))
    (s0 sf : State) :
    MallocngPostEnv mallocngIface γ (heapMallocngAddrs mpl) tp brkStart b ivs s0 sf =
      MallocngPostEnv mallocngIface γ
        (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement mpl)))
        tp brkStart b ivs s0 sf := by
  simp only [MallocngPostEnv, tierCAllocator_env_match]

end CaseStudies.AlloyRlp.Proofs
