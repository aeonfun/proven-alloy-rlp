module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawAllocatorInvoke
public import CaseStudies.AlloyRlp.Proofs.HeapVecU8AllocatorFinish
import all ProofLib.SepLogic.WP.Defs
import all ProofLib.Hoare.SubroutineOk

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

/-- Remember initial spatial satisfiability on an abnormal outcome, without
consuming the caller frame or assuming an allocator normal return. -/
theorem raw_wp_remember_pre {P : Program} {target : BitVec 64} {s0 : State}
    {pre : SepProp} {post : State → SepProp → Prop} {oom : State → SepProp}
    (hex : SepWP P target s0 pre post oom) :
    SepWP P target s0 pre post
      (fun sf => ⌜∃ T : SepProp, s0.mem ⊨ pre ∗ T⌝ ∗ oom sf) := by
  unfold SepWP reaches_pc at hex ⊢
  intro R hm hcl
  obtain ⟨sf, hs, hout⟩ := hex R hm hcl
  refine ⟨sf, hs, ?_⟩
  rcases hout with hr | ⟨ho, hp⟩
  · exact Or.inl hr
  · right
    refine ⟨ho, ?_⟩
    change sf.mem ⊨ (⌜∃ T : SepProp, s0.mem ⊨ pre ∗ T⌝ ∗ oom sf) ∗ R
    rw [sepConj_assoc, satisfies_pure_sepConj]
    exact ⟨⟨R, hm⟩, hp⟩

/-- The failing call's actual heap environment, budget and current dynamic
intervals. The no-orphan fact connects that call to the original decoder
entry instead of accumulating earlier malloc mapping deltas. -/
def RawMallocSnapshot [RlpRawPlaced] (J : MallocngIface) (request : Nat)
    (limit : MallocngBudget) (initialIvs : List (BitVec 64 × Nat)) (s0 sf : State) : Prop :=
  ∃ sc : State, ∃ budget : MallocngBudget, ∃ ivs : List (BitVec 64 × Nat),
    Steps (rawPC16.rebase rawPl16.base (fun _ => none)) s0 sc ∧
    sc.status = .Running ∧ sc.pc = rawMpl.base 22 ∧
    (sc.readReg64 .x0).toNat = request ∧
    budget.peakCount ≤ limit.peakCount ∧ budget.peakCost ≤ limit.peakCost ∧
    MallocngNoOrphanMappings initialIvs ivs s0.mem sc.mem ∧
    (∃ (γ : GhostName) (tp brkStart : BitVec 64) (T : SepProp),
      sc.mem ⊨ MallocngEnv J γ (rawAllocatorAddrs rawMpl) tp brkStart budget ivs sc ∗ T) ∧
    MallocngOomCond Syscall.standard request budget.peakCount sc sf

/-- Resource snapshots compose over the actual prefix and its already proved
no-orphan mapping relation. No spatial heap is duplicated by this pure witness. -/
theorem rawMallocSnapshot_prefix [RlpRawPlaced] {J : MallocngIface}
    {request : Nat} {limit : MallocngBudget}
    {ivs0 ivsm : List (BitVec 64 × Nat)} {s0 sm sf : State}
    (hs : Steps (rawPC16.rebase rawPl16.base (fun _ => none)) s0 sm)
    (hn : MallocngNoOrphanMappings ivs0 ivsm s0.mem sm.mem)
    (ho : RawMallocSnapshot J request limit ivsm sm sf) :
    RawMallocSnapshot J request limit ivs0 s0 sf := by
  rcases ho with ⟨sc, budget, ivs, hc, hr, hp, hreq, hcount, hcost, hno, henv, ho⟩
  exact ⟨sc, budget, ivs, hs.trans hc, hr, hp, hreq, hcount, hcost,
    heapVecU8_noOrphan_trans hn hno, henv, ho⟩

end CaseStudies.AlloyRlp.Proofs.Raw
