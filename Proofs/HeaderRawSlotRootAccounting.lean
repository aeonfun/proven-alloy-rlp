module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawSlotRootMap

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

/-- The real root mmap charges exactly its fresh RW bytes. Stack and
metadata writes introduce no other physical or permission change. -/
theorem raw_slot_root_mapping_charge {entry sf : State} {mb : BitVec 64} {len : Nat}
    (h : RawSlotRootMapping entry sf mb len) :
    rwBytes sf.mem = rwBytes entry.mem + len ∧ entry.physMemAvail = sf.physMemAvail + len := by
  rcases h with ⟨_, _, _, hfit, _, _, hperm, hphys, hbudget, hcan, _⟩
  have hbalance := raw_vm_map_balance (by omega : mb.toNat + len ≤ 2^64) hcan
  refine ⟨?_, by omega⟩
  rw [rwBytes_congr (fun a => congrFun hperm a), hbalance]

/-- Decoder-entry RW history composes through the pending root mapping
before it is absorbed into the newly published full-core model. -/
theorem raw_slot_root_mapping_cover {initial entry sf : State} {mb : BitVec 64} {len : Nat}
    {ivs : List (BitVec 64 × Nat)}
    (hc : HeapRwCover initial.mem entry.mem ivs)
    (h : RawSlotRootMapping entry sf mb len) :
    HeapRwCover initial.mem sf.mem (ivs ++ [(mb, len)]) := by
  rcases h with ⟨_, _, _, _, _, _, hp, _⟩
  exact raw_malloc_mmap_history_cover hc hp

/-- Publication transports every exact pending-mapping field through its
proved permission/physical-preserving stores, process state and RET. -/
theorem raw_slot_root_mapping_after_publish {entry sm sf : State} {mb : BitVec 64} {len : Nat}
    (hm : RawSlotRootMapping entry sm mb len) (hp : RawSlotPureStatePres sm sf) :
    RawSlotRootMapping entry sf mb len := by
  rcases hm with ⟨hne, hneg, hal, hfit, hbrk, hproc, hperm, hphys, hbudget, hcan, hd, hu, hn⟩
  have hperm' := hp.2.2.trans hperm
  exact ⟨hne, hneg, hal, hfit, hp.1.2.1.trans hbrk,
    MallocngProcPreserved.trans hproc hp.1.1, hperm', hp.2.1.trans hphys, hbudget, hcan,
    mappedDelta_perm_right hd hp.2.2, rawAllocator_mmapRw_upgrade hperm' [],
    raw_malloc_mmap_no_orphan hperm'⟩

end CaseStudies.AlloyRlp.Proofs.Raw
