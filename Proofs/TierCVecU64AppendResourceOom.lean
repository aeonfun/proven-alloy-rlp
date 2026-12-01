module

public import CaseStudies.AlloyRlp.Proofs.TierCVecU64AppendBudget
public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorEntryModel

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

/-- Failing growth after an exact accepted prefix. The current budget and
initialized old buffer are determined by that prefix, not existentially
disconnected from the original run. -/
def TierCU64AppendResourceOom [RlpTierCHeapPlaced] (J : MallocngIface)
    (γ : GhostName) (tp brkStart : BitVec 64) (used : Nat) (bs : List (BitVec 8))
    (values : List Nat) (b : MallocngBudget) (s0 sf : State) : Prop :=
  ∃ accepted remaining : List Nat, values = accepted ++ remaining ∧ remaining ≠ [] ∧
    ∃ oldData : BitVec 64, ∃ ivs : List (BitVec 64 × Nat),
      let capacity := tierCVecCapacity 4 0 (used + accepted.length)
      TierCAllocatorResourceOom J γ tp brkStart
        (tierCU64AppendRunBudget used bs accepted b) ivs
        (if capacity = 0 then none else
          some (oldData, 8 * capacity, bs ++ tierCU64AppendValueBytes accepted))
        (tierCU64GrowRequest capacity) s0 sf

theorem tierCU64AppendResourceOom_prefix [RlpTierCHeapPlaced]
    {J : MallocngIface} {γ : GhostName} {tp brkStart : BitVec 64}
    {used : Nat} {bs : List (BitVec 8)} {values : List Nat} {b : MallocngBudget}
    {P : Program} {s0 sm sf : State}
    (hn : ∀ pc, P.externAt? pc = none) (hsvc : P.svc = Syscall.standard)
    (hs : Steps P s0 sm)
    (ho : TierCU64AppendResourceOom J γ tp brkStart used bs values b sm sf) :
    TierCU64AppendResourceOom J γ tp brkStart used bs values b s0 sf := by
  obtain ⟨accepted, remaining, hv, hr, data, ivs, ho⟩ := ho
  exact ⟨accepted, remaining, hv, hr, data, ivs,
    tierCAllocatorResourceOom_prefix hn hsvc hs ho⟩

/-- Existing complete compositions can forget the stronger history while
retaining exactly their previous internal outcome. -/
theorem tierCU64AppendResourceOom_forget [RlpTierCHeapPlaced]
    {J : MallocngIface} {γ : GhostName} {tp brkStart : BitVec 64}
    {used : Nat} {bs : List (BitVec 8)} {values : List Nat} {b : MallocngBudget}
    {s0 sf : State}
    (ho : TierCU64AppendResourceOom J γ tp brkStart used bs values b s0 sf) :
    TierCU64AppendLoopOom s0 sf := by
  obtain ⟨accepted, remaining, _, _, data, ivs, ho⟩ := ho
  exact ⟨_, _, tierCAllocatorResourceOom_growth ho⟩

/-- OOM in the current iteration has an empty accepted prefix. -/
theorem tierCU64AppendResourceOom_first [RlpTierCHeapPlaced]
    {J : MallocngIface} {γ : GhostName} {tp brkStart : BitVec 64}
    {used : Nat} {bs : List (BitVec 8)} {values : List Nat} {b : MallocngBudget}
    {oldData : BitVec 64} {ivs : List (BitVec 64 × Nat)} {s0 sf : State}
    (hne : values ≠ [])
    (ho : TierCAllocatorResourceOom J γ tp brkStart b ivs
      (if tierCVecCapacity 4 0 used = 0 then none else
        some (oldData, 8 * tierCVecCapacity 4 0 used, bs))
      (tierCU64GrowRequest (tierCVecCapacity 4 0 used)) s0 sf) :
    TierCU64AppendResourceOom J γ tp brkStart used bs values b s0 sf := by
  refine ⟨[], values, rfl, hne, oldData, ivs, ?_⟩
  simpa only [List.length_nil, Nat.add_zero, tierCU64AppendRunBudget,
    tierCU64AppendValueBytes_nil, List.append_nil] using ho

/-- A completed real iteration extends the exact accepted-prefix history,
including realloc's transient historical peak and initialized word bytes. -/
theorem tierCU64AppendResourceOom_cons [RlpTierCHeapPlaced]
    {J : MallocngIface} {γ : GhostName} {tp brkStart : BitVec 64}
    {used : Nat} {bs : List (BitVec 8)} {value : Nat} {rest : List Nat}
    {b : MallocngBudget} {s0 sf : State}
    (ho : TierCU64AppendResourceOom J γ tp brkStart (used + 1)
      (bs ++ unpack64 (BitVec.ofNat 64 value)) rest
      (tierCU64AppendNextBudget (tierCVecCapacity 4 0 used) used bs b) s0 sf) :
    TierCU64AppendResourceOom J γ tp brkStart used bs (value :: rest) b s0 sf := by
  obtain ⟨accepted, remaining, hv, hr, data, ivs, ho⟩ := ho
  refine ⟨value :: accepted, remaining, by simp only [List.cons_append, hv], hr,
    data, ivs, ?_⟩
  simpa only [List.length_cons, tierCU64AppendRunBudget,
    tierCU64AppendValueBytes_cons, List.append_assoc, Nat.add_assoc, Nat.add_comm 1] using ho

/-- The prefix remembered at OOM satisfies the original reviewed peak
envelope. This follows from the exact history and the existing push budget
proof, without any success assumption for the failing call. -/
theorem tierCU64AppendResourceOom_budget [RlpTierCHeapPlaced]
    {J : MallocngIface} {γ : GhostName} {tp brkStart : BitVec 64}
    {used : Nat} {bs : List (BitVec 8)} {values : List Nat} {b : MallocngBudget}
    {s0 sf : State} (h : HeapContext) (n : Nat)
    (hb : TierCU64AppendBudgetState h n used b) (hn : used + values.length ≤ n)
    (ho : TierCU64AppendResourceOom J γ tp brkStart used bs values b s0 sf) :
    ∃ accepted remaining : List Nat, values = accepted ++ remaining ∧ remaining ≠ [] ∧
      TierCU64AppendBudgetState h n (used + accepted.length)
        (tierCU64AppendRunBudget used bs accepted b) ∧
      ∃ oldData : BitVec 64, ∃ ivs : List (BitVec 64 × Nat),
        let capacity := tierCVecCapacity 4 0 (used + accepted.length)
        TierCAllocatorResourceOom J γ tp brkStart
          (tierCU64AppendRunBudget used bs accepted b) ivs
          (if capacity = 0 then none else
            some (oldData, 8 * capacity, bs ++ tierCU64AppendValueBytes accepted))
          (tierCU64GrowRequest capacity) s0 sf := by
  obtain ⟨accepted, remaining, hv, hr, data, ivs, ho⟩ := ho
  have hlen := congrArg List.length hv
  simp only [List.length_append] at hlen
  exact ⟨accepted, remaining, hv, hr,
    tierCU64AppendRunBudget_state h n used bs accepted b hb (by omega), data, ivs, ho⟩

end CaseStudies.AlloyRlp.Proofs
