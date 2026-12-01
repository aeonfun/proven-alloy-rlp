module

public import CaseStudies.AlloyRlp.Proofs.TierBAllocatorSvc
public import CaseStudies.AlloyRlp.Proofs.DecodeAppendWritableTrace
public import CaseStudies.AlloyRlp.Proofs.HeapOomPrefix
import all VerifiedLibraries.Mallocng.Proofs.InternalPlaced
import all ProofLib.Process.OracleEq

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib ProofLib.StdStartup VerifiedLibraries.Mallocng
open VerifiedLibraries.Mallocng.Proofs

/-- The proof dispatcher preserves the oracle value just as the standard
dispatcher does. Its extra rejection branches only change status. -/
theorem tierBWritableSvc_oracle (s : State) :
    (appendWritableSvc s).oracle = s.oracle := by
  classical
  unfold appendWritableSvc
  split
  · unfold allocMallocng
    split
    · rfl
    · unfold Syscall.alloc Syscall.dispatch
      split
      · rename_i nr fn hf
        have hm := List.mem_of_find?_eq_some hf
        apply Arm64.standardEntry_oracle s (nr, fn)
        simp only [Syscall.standardTable, List.mem_append, hm, or_true, true_or]
      · rfl
  · rfl

/-- Internal proof certificate for malloc-only Tier B exports. The terminal
request fits the actual reserve, rather than the public realloc allowance.
The restricted handler is a proof device whose good traces transport to the
standard handler. This is not a replacement public allocator hypothesis. -/
def TierBMallocOom (mpl : MultiPlacement) (h : HeapContext)
    (n : Nat) (s0 sf : State)
    (initialIvs : List (BitVec 64 × Nat) := h.dynamicIvs) : Prop :=
  ∃ (sc : State) (request peak : Nat),
    Steps ((alloyRlpHeapMultiLib.blockProgram mpl 0).withSvc appendWritableSvc) s0 sc ∧
    sc.status = .Running ∧
    ((sc.pc = mpl.base 44 ∧ request = (sc.readReg64 .x0).toNat) ∨
      (sc.pc = mpl.base 52 ∧ request = (sc.readReg64 .x1).toNat + MaxAlignedAllocAlign)) ∧
    request ≤ heapMaxRequest n ∧ peak ≤ heapPeakCount h ∧
    MallocngOomCond appendWritableSvc request peak sc sf ∧
    HeapAllocatorBudgetAtEntry mpl h n peak s0 sc initialIvs

/-- Compose a pure caller prefix while retaining the true request bound. -/
theorem tierBMallocOom_prefix (mpl : MultiPlacement) (h : HeapContext)
    (n : Nat) {P : Program} {s0 sm sf : State}
    {ivs0 ivsm : List (BitVec 64 × Nat)}
    (hn : ∀ pc, P.externAt? pc = none) (hs : P.svc = appendWritableSvc)
    (he : Steps P s0 sm)
    (hp : MallocngNoOrphanMappings ivs0 ivsm s0.mem sm.mem)
    (ho : TierBMallocOom mpl h n sm sf ivsm) :
    TierBMallocOom mpl h n s0 sf ivs0 := by
  rcases ho with ⟨sc, request, peak, hsc, hr, hpc, hreq, hpeak, ho,
    budget, ivs, hb, hc, henv, hno⟩
  have he' : Steps ((alloyRlpHeapMultiLib.blockProgram mpl 0).withSvc appendWritableSvc) s0 sm := by
    apply Steps.of_sameHooks (Q := P) _ hs he
    intro pc
    rw [hn pc, Program.withSvc_externAt?, MultiPlacedLib.externAt?_blockProgram_none]
  exact ⟨sc, request, peak, he'.trans hsc, hr, hpc, hreq, hpeak, ho,
    budget, ivs, hb, hc, henv, heap_noOrphan_trans hp hno⟩

/-- A growth witness with the unchanged tuple shape and the restricted
handler. Malloc-only callers retain their true request at export. -/
def TierBMallocGrowthOom (mpl : MultiPlacement) (J : MallocngIface)
    (γ : GhostName) (tp brkStart : BitVec 64) (request : Nat) (budget : MallocngBudget)
    (ivsInit : List (BitVec 64 × Nat)) (s0 sf : State) : Prop :=
  ∃ sc : State,
    Steps ((alloyRlpHeapMultiLib.blockProgram mpl 0).withSvc appendWritableSvc) s0 sc ∧
    sc.status = .Running ∧
    ((sc.pc = mpl.base 44 ∧ request = (sc.readReg64 .x0).toNat) ∨
      (sc.pc = mpl.base 52 ∧ request = (sc.readReg64 .x1).toNat + MaxAlignedAllocAlign)) ∧
    MallocngOomCond appendWritableSvc request budget.peakCount sc sf ∧
    ∃ ivs, sc.mem ⊨ MallocngEnv J γ (heapEntryMallocngAddrs mpl)
      tp brkStart budget ivs sc ∧
      MallocngNoOrphanMappings ivsInit ivs s0.mem sc.mem

theorem tierBMallocGrowthOom_export {mpl : MultiPlacement} {h : HeapContext}
    {n request : Nat} {budget : MallocngBudget} {s0 sf : State}
    {ivsInit : List (BitVec 64 × Nat)}
    (hreq : request ≤ heapMaxRequest n)
    (hpeak : budget.peakCount ≤ heapPeakCount h)
    (hcost : budget.peakCost ≤ heapPeakCost h n)
    (ho : TierBMallocGrowthOom mpl h.iface h.γ h.tp h.brkStart request budget ivsInit s0 sf) :
    TierBMallocOom mpl h n s0 sf ivsInit := by
  rcases ho with ⟨sc, hs, hr, hp, ho, ivs, he, hno⟩
  exact ⟨sc, request, budget.peakCount, hs, hr, hp, hreq, hpeak, ho,
    budget, ivs, rfl, hcost, he, hno⟩

/-- Placement and concrete-interface identity replace the allocator bundle
only inside the kernel-rechecked restricted execution. Both facts follow
from the existing placed theorem's context. -/
def TierBProvedAllocator (J : MallocngIface) (mpl : MultiPlacement) : Prop :=
  alloyRlpHeapMultiLib.Placeable mpl ∧ J = VerifiedLibraries.Mallocng.Proofs.mallocngIface

theorem tierBRestricted_malloc_cross {J : MallocngIface} {mpl : MultiPlacement}
    (hAlloc : TierBProvedAllocator J mpl) (γ : GhostName) (P : Program)
    (hno : ∀ pc, P.externAt? pc = none) (hsvc : P.svc = appendWritableSvc) :
    subroutine_ok P (mpl.base 44)
      (alloyRlpHeapMultiLib.withCodeLoaded mpl
        (allocatorMallocSpec J appendWritableSvc γ
          (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement mpl)) (mpl.base 44))) := by
  rcases hAlloc with ⟨hp, rfl⟩
  have hcall := tierB_malloc_tight_svc hp appendWritableSvc appendWritableSvc_valid γ P hno hsvc
  refine subroutine_ok_mono hcall (fun _ _ _ hp => hp) (fun _ _ _ _ hq => ?_)
    (hoom := fun _ _ _ _ ho => ?_)
  · dsimp only [MultiPlacedLib.withCodeLoaded, mallocngMallocTightSpec, allocatorMallocSpec] at hq ⊢
    simp only [sepConj_assoc] at hq ⊢
    rw [satisfies_pure_sepConj] at hq ⊢
    exact ⟨⟨hq.1.1, MallocngCallAccounting.tight_to_step hq.1.2⟩, hq.2⟩
  · dsimp only [MultiPlacedLib.withCodeLoaded, mallocngMallocTightSpec, allocatorMallocSpec] at ho ⊢
    rw [satisfies_pure_sepConj] at ho ⊢
    exact ⟨ho.1.to_oomCond (Nat.le_refl _), ho.2⟩

/-- The existing malloc conversion, retaining its exact request bound. -/
theorem tierBMallocOom_malloc (mpl : MultiPlacement) (h : HeapContext)
    (n : Nat) (s0 sc sf : State) (req : BitVec 64) (b : MallocngBudget)
    {P : Program}
    (hn : ∀ pc, P.externAt? pc = none) (hs : P.svc = appendWritableSvc)
    (he : Steps P s0 sc) (hrun : sc.status = .Running)
    (hpc : sc.pc = mpl.base 44) (hx0 : sc.readReg64 .x0 = req)
    (hreq : req.toNat ≤ heapMaxRequest n) (hpeak : b.peakCount ≤ heapPeakCount h)
    (hcost : b.peakCost ≤ heapPeakCost h n)
    (henv : ∃ ivs, sc.mem ⊨ MallocngEnv h.iface h.γ (heapEntryMallocngAddrs mpl)
      h.tp h.brkStart b ivs sc ∧
      MallocngNoOrphanMappings h.dynamicIvs ivs s0.mem sc.mem)
    (ho : MallocngOomCond appendWritableSvc req.toNat b.peakCount sc sf) :
    TierBMallocOom mpl h n s0 sf := by
  refine ⟨sc, req.toNat, b.peakCount, ?_, hrun, Or.inl ⟨hpc, by rw [hx0]⟩,
    hreq, hpeak, ho, ?_⟩
  · apply Steps.of_sameHooks (Q := P) _ hs he
    intro pc
    rw [hn pc, Program.withSvc_externAt?, MultiPlacedLib.externAt?_blockProgram_none]
  · obtain ⟨ivs, henvNow, hno⟩ := henv
    exact ⟨b, ivs, rfl, hcost, henvNow, hno⟩

/-- Pure traces lift to the restricted dispatcher with every VM field preserved. -/
theorem tierB_steps_lift_noSyscalls {prog : Program}
    (hext : ∀ pc, prog.externAt? pc = none) (hsvc : prog.svc = appendWritableSvc)
    {sa sf : State} (hsteps : Steps (prog.withSvc noSyscalls) sa sf) (hrun_f : sf.status = .Running) :
    Steps prog sa sf ∧ ProofLib.NonSyscallPreserved sa sf := by
  induction hsteps with
  | refl _ => exact ⟨Steps.refl _, ProofLib.NonSyscallPreserved.refl _⟩
  | @step s1 s2 _ h1 hrest ih =>
    have hrun2 : s2.status = .Running := by
      cases hrest with
      | refl => exact hrun_f
      | step hs2 _ => exact hs2.running_of_step
    cases h1 with
    | halt_unmapped _ _ _ => cases hrun2
    | extern _ hex _ _ => rw [Program.withSvc_externAt?, hext] at hex; cases hex
    | extern_fault _ hex _ => rw [Program.withSvc_externAt?, hext] at hex; cases hex
    | @exec inst hrun1 hfm =>
      have hfm' : prog.fetchMem s1.mem s1.pc = some inst := hfm
      have hnot_svc0 : inst.isSvc0 = false := by
        cases ht : inst.isSvc0 with
        | false => rfl
        | true =>
          cases inst with
          | system isHalt imm =>
            cases isHalt with
            | true => simp [Instr.isSvc0] at ht
            | false =>
              simp only [Instr.isSvc0, Bool.not_false, Bool.true_and, beq_iff_eq] at ht
              subst ht
              simp [Program.evalInst, Program.withSvc, execInstWithSvc_svc0, noSyscalls,
                State.setStatus] at hrun2
          | _ => simp [Instr.isSvc0] at ht
      have heval_no : (prog.withSvc noSyscalls).evalInst inst s1 = execInst inst s1 :=
        evalInst_eq_execInst_of_not_isSvc0 hnot_svc0 s1
      have heval_p : prog.evalInst inst s1 = execInst inst s1 :=
        evalInst_eq_execInst_of_not_isSvc0 hnot_svc0 s1
      have hstep_p : Step prog s1 ((prog.withSvc noSyscalls).evalInst inst s1) := by
        rw [heval_no, ← heval_p]
        exact Step.exec hrun1 hfm'
      have hnsp1 : ProofLib.NonSyscallPreserved s1 ((prog.withSvc noSyscalls).evalInst inst s1) := by
        rw [heval_no]
        exact ProofLib.execInst_nonSyscallPreserved_of_not_isSvc0 hnot_svc0 s1
      obtain ⟨hsteps_rest, hnsp_rest⟩ := ih hrun_f
      exact ⟨Steps.step hstep_p hsteps_rest, hnsp1.trans hnsp_rest⟩


end CaseStudies.AlloyRlp.Proofs
