module

public import CaseStudies.AlloyRlp.Spec.HeapContracts
public import ProofLib.SepLogic.WPFrozen
public import ProofLib.Placed.Multi

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

/-- The OOM witness uses real execution. A hook-free standard-SVC caller has
exactly the same steps as the heap image's block-0 memory-fetch view. -/
theorem heapAllocatorTerminalOom_prefix_steps {mpl : MultiPlacement}
    {P : Program} {s0 sc : State}
    (hn : ∀ pc, P.externAt? pc = none) (hs : P.svc = Syscall.standard)
    (he : Steps P s0 sc) :
    Steps (alloyRlpHeapMultiLib.blockProgram mpl 0) s0 sc := by
  apply Steps.of_sameHooks (Q := P) _ hs he
  intro pc
  rw [hn pc, MultiPlacedLib.externAt?_blockProgram_none]

/-- Pure execution cannot create an orphan mapping. -/
theorem heapOom_noOrphan_of_perm (ivs : List (BitVec 64 × Nat)) {s0 sm : State}
    (hp : sm.mem.perm = s0.mem.perm) :
    MallocngNoOrphanMappings ivs ivs s0.mem sm.mem := by
  intro a ha hi
  rcases hi with hn | hin
  · rw [hp, hn] at ha
    contradiction
  · exact hin

/-- Account for retained mappings across any number of allocator calls. -/
theorem heap_noOrphan_trans {ivs0 ivsm ivsf : List (BitVec 64 × Nat)}
    {s0 sm sf : State}
    (hp : MallocngNoOrphanMappings ivs0 ivsm s0.mem sm.mem)
    (ht : MallocngNoOrphanMappings ivsm ivsf sm.mem sf.mem) :
    MallocngNoOrphanMappings ivs0 ivsf s0.mem sf.mem := by
  intro a ha hi
  cases hm : (sm.mem.perm a).mapped with
  | false => exact ht a ha (Or.inl hm)
  | true => exact ht a ha (Or.inr (hp a hm hi))

/-- Admit the exact upstream malloc OOM predicate at the reachable entry.
This is a logical conversion of an allocator outcome, not a success or
termination assumption about the decoder. -/
theorem heapAllocatorTerminalOom_malloc (mpl : MultiPlacement) (h : HeapContext)
    (n : Nat) (s0 sc sf : State) (req : BitVec 64) (b : MallocngBudget)
    {P : Program}
    (hn : ∀ pc, P.externAt? pc = none) (hs : P.svc = Syscall.standard)
    (he : Steps P s0 sc) (hrun : sc.status = .Running)
    (hpc : sc.pc = mpl.base 44) (hx0 : sc.readReg64 .x0 = req)
    (hreq : req.toNat ≤ heapMaxRequest n) (hpeak : b.peakCount ≤ heapPeakCount h)
    (hcost : b.peakCost ≤ heapPeakCost h n)
    (henv : ∃ ivs, sc.mem ⊨ MallocngEnv h.iface h.γ (heapEntryMallocngAddrs mpl)
      h.tp h.brkStart b ivs sc ∧
      MallocngNoOrphanMappings h.dynamicIvs ivs s0.mem sc.mem)
    (ho : MallocngOomCond Syscall.standard req.toNat b.peakCount sc sf) :
    HeapAllocatorTerminalOom mpl h n s0 sf := by
  refine ⟨sc, req.toNat, b.peakCount,
    heapAllocatorTerminalOom_prefix_steps hn hs he, hrun,
    Or.inl ⟨hpc, by rw [hx0]⟩, ?_, hpeak, ho, ?_⟩
  · omega
  · obtain ⟨ivs, henvNow, hno⟩ := henv
    exact ⟨b, ivs, rfl, hcost, henvNow, hno⟩

/-- Realloc retains the full upstream alignment allowance. It is not
replaced by the byte-capacity bound used for the normal returned block. -/
theorem heapAllocatorTerminalOom_realloc (mpl : MultiPlacement) (h : HeapContext)
    (n : Nat) (s0 sc sf : State) (req : BitVec 64) (b : MallocngBudget)
    {P : Program}
    (hn : ∀ pc, P.externAt? pc = none) (hs : P.svc = Syscall.standard)
    (he : Steps P s0 sc) (hrun : sc.status = .Running)
    (hpc : sc.pc = mpl.base 52) (hx1 : sc.readReg64 .x1 = req)
    (hreq : req.toNat ≤ heapMaxRequest n) (hpeak : b.peakCount ≤ heapPeakCount h)
    (hcost : b.peakCost ≤ heapPeakCost h n)
    (henv : ∃ ivs, sc.mem ⊨ MallocngEnv h.iface h.γ (heapEntryMallocngAddrs mpl)
      h.tp h.brkStart b ivs sc ∧
      MallocngNoOrphanMappings h.dynamicIvs ivs s0.mem sc.mem)
    (ho : MallocngOomCond Syscall.standard (req.toNat + MaxAlignedAllocAlign)
      b.peakCount sc sf) : HeapAllocatorTerminalOom mpl h n s0 sf := by
  obtain ⟨ivs, henvNow, hno⟩ := henv
  exact ⟨sc, req.toNat + MaxAlignedAllocAlign, b.peakCount,
    heapAllocatorTerminalOom_prefix_steps hn hs he, hrun,
    Or.inr ⟨hpc, by rw [hx1]⟩, Nat.add_le_add_right hreq _, hpeak, ho, b, ivs, rfl, hcost, henvNow, hno⟩

/-- Compose the real execution prefix and its no-orphan mapping chain. -/
theorem heapAllocatorTerminalOom_prefix (mpl : MultiPlacement) (h : HeapContext)
    (n : Nat) {P : Program} {s0 sm sf : State}
    {ivs0 ivsm : List (BitVec 64 × Nat)}
    (hn : ∀ pc, P.externAt? pc = none) (hs : P.svc = Syscall.standard)
    (he : Steps P s0 sm)
    (hp : MallocngNoOrphanMappings ivs0 ivsm s0.mem sm.mem)
    (ho : HeapAllocatorTerminalOom mpl h n sm sf ivsm) :
    HeapAllocatorTerminalOom mpl h n s0 sf ivs0 := by
  rcases ho with ⟨sc, request, peak, hsc, hr, hpc, hreq, hpeak, ho,
    budget, ivs, hb, hc, henv, hno⟩
  exact ⟨sc, request, peak,
    (heapAllocatorTerminalOom_prefix_steps hn hs he).trans hsc,
    hr, hpc, hreq, hpeak, ho, budget, ivs, hb, hc, henv, heap_noOrphan_trans hp hno⟩

end CaseStudies.AlloyRlp.Proofs
