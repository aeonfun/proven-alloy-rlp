module

public import CaseStudies.AlloyRlp.Proofs.HeapPhysical

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 ProofLib VerifiedLibraries.Mallocng

/-- Exact actual promotion permissions plus conservation charge at most the
promoted range, regardless of already-RW bytes. This uses no virtual-capacity
inference and is valid under arbitrary unrelated mappings. -/
theorem tierCAllocatorMeta_promote_debit (s0 sf : State) (addr : BitVec 64) (len : Nat)
    (hp : sf.mem.perm = (s0.mem.setPermNonFrozen addr len Perm.rw).perm)
    (hc : physPlusRw sf = physPlusRw s0) :
    s0.physMemAvail - len ≤ sf.physMemAvail := by
  have hcover : HeapRwCover s0.mem sf.mem [(addr, len)] := by
    intro a hrw
    by_cases hin : InRegion addr len a
    · exact Or.inr ⟨(addr, len), List.mem_cons_self, hin⟩
    · have hout : ¬ (a - addr).toNat < len := hin
      apply Or.inl
      rw [hp, Memory.perm_setPermNonFrozen] at hrw
      simpa only [decide_eq_false hout, Bool.false_and, Bool.false_eq_true, ↓reduceIte] using hrw
  have hrw := heap_rwBytes_le_of_cover s0.mem sf.mem [(addr, len)] hcover
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at hrw
  unfold physPlusRw at hc
  omega

end CaseStudies.AlloyRlp.Proofs
