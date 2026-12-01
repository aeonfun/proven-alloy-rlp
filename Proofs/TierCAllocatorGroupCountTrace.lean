module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorGroupCountPrefixes
import VerifiedLibraries.Mallocng.Proofs.PlacedMallocImplHelpers2

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

set_option maxHeartbeats 1000000
set_option Elab.async false

/-- Exact per-call mapping traces compose even when an intermediate interval
is retired or unmapped. No monotone-mapping assumption is needed. -/
theorem tierCAllocator_noOrphan_trans {ivs0 ivsm ivsf : List (BitVec 64 × Nat)}
    {m0 mm mf : Memory}
    (h0 : MallocngNoOrphanMappings ivs0 ivsm m0 mm)
    (h1 : MallocngNoOrphanMappings ivsm ivsf mm mf) :
    MallocngNoOrphanMappings ivs0 ivsf m0 mf := by
  intro a hfinal horiginal
  cases hm : (mm.perm a).mapped with
  | false => exact h1 a hfinal (Or.inl hm)
  | true => exact h1 a hfinal (Or.inr (h0 a hm horiginal))

/-- Recover the exact mapping transition of the original group preparation,
real metadata call and pure count execution. The preparation's permission
fact is retained from its actual stores rather than independently assumed. -/
theorem tierCAllocatorGroupCountedPost_noOrphan [RlpTierCHeapPlaced]
    {s0 prepared sm sf : State} {inflight : Nat} {γ : GhostName} {brkStart : BitVec 64}
    {b : MallocngBudget} {ivs ivsf : List (BitVec 64 × Nat)} {st : MallocngSt}
    {errno : BitVec 32} {Qmeta Frame Q : SepProp} {sc : Nat} {useOld : BitVec 64}
    (hp : TierCAllocatorGroupPreparedState s0 prepared)
    (hm : tierCAllocatorMetaInitializedPost
      ((prepared.writeReg64 .lr (tierCMallocMetaPl26.base + 664#64)).setPC tierCMetaExhaustedPl25.base)
      inflight γ brkStart b ivs st errno ivsf sm Qmeta)
    (hc : tierCAllocatorGroupCountedPost
      ((prepared.writeReg64 .lr (tierCMallocMetaPl26.base + 664#64)).setPC tierCMetaExhaustedPl25.base)
      sm inflight γ brkStart b ivsf st errno Frame sc useOld sf Q) :
    MallocngNoOrphanMappings ivs ivsf s0.mem sf.mem := by
  rcases hm with ⟨after, _, hIvs, _, _, _, _, _, _, _, _, _, hNo, _⟩
  change MallocngNoOrphanMappings ivs (dynamicRootRegions after) prepared.mem sm.mem at hNo
  rcases hc with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hMem, _⟩
  exact mallocngNoOrphanMappings_congr_perm rfl hIvs hp.2.2.2.2.2 (congrArg Memory.perm hMem) hNo

end CaseStudies.AlloyRlp.Proofs
