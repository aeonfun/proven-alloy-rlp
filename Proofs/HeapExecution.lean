module

public import CaseStudies.AlloyRlp.Proofs.HeapPhysical

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 ProofLib ProofLib.StdStartup VerifiedLibraries.Mallocng

/-- The allocator syscall domain on which the existing physical-conservation
proof agrees with the real standard handler, including OOM outcomes.
In particular, PROT_NONE mprotect must not be silently admitted. -/
def HeapAllocSvcState (s : State) : Prop :=
  (s.readReg64 .x8 = SYS_BRK ∨ s.readReg64 .x8 = SYS_MUNMAP ∨
    s.readReg64 .x8 = SYS_MREMAP ∨ s.readReg64 .x8 = SYS_MMAP ∨
    s.readReg64 .x8 = SYS_MPROTECT ∨ s.readReg64 .x8 = SYS_MADVISE) ∧
  (s.readReg64 .x8 = SYS_MPROTECT → s.readReg64 .x2 = MMAP_PROT_RW)

theorem heap_allocSvc_eq_standard (s : State) (hs : HeapAllocSvcState s) :
    allocMallocng s = Syscall.standard s := by
  have hprot : (s.readReg64 .x8 == SYS_MPROTECT &&
      s.readReg64 .x2 != MMAP_PROT_RW) = false := by
    by_cases he : s.readReg64 .x8 = SYS_MPROTECT
    · simp [he, hs.2 he]
    · simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne, bne_eq_false_iff_eq]
      exact Or.inl he
  unfold allocMallocng
  rw [hprot]
  simp only [Bool.false_eq_true, ↓reduceIte]
  change Syscall.alloc s = execSyscall s
  rcases hs.1 with hb | hu | hr | hm | hp | ha
  · rw [alloc_brk s hb, execSyscall_brk s hb]
  · rw [alloc_munmap s hu, execSyscall_munmap s hu]
  · rw [alloc_mremap s hr, execSyscall_mremap s hr]
  · rw [alloc_mmap s hm, execSyscall_mmap s hm]
  · rw [alloc_mprotect s hp, execSyscall_mprotect s hp]
  · rw [alloc_madvise s ha]
    unfold execSyscall Syscall.standard Syscall.dispatch Syscall.standardTable
      Syscall.stdioTable Syscall.fileIoOnlyTable Syscall.pollTable Syscall.allocTable
    simp [ha, SYS_BRK, SYS_MUNMAP, SYS_MREMAP, SYS_MMAP, SYS_MPROTECT, SYS_MADVISE]

theorem heap_physPlusRw_standardSvc (s : State) (hs : HeapAllocSvcState s) :
    physPlusRw (evalSvc Syscall.standard s) = physPlusRw s := by
  rw [evalSvc_standard, ← heap_allocSvc_eq_standard s hs]
  exact physPlusRw_alloc s

/-- Conservation for a real standard-handler step. The policy is needed only
when the fetched instruction actually is SVC #0, not at ordinary CPU steps.
No changed program, instruction override, or successful-return premise. -/
theorem heap_physPlusRw_step {P : Program} {s0 sf : State}
    (hn : ∀ pc, P.externAt? pc = none) (hs : P.svc = Syscall.standard)
    (hp : P.fetchMem s0.mem s0.pc = some (.system false 0#16) → HeapAllocSvcState s0)
    (h : Step P s0 sf) : physPlusRw sf = physPlusRw s0 := by
  cases h with
  | @exec inst _ hf =>
    by_cases hsvc : inst.isSvc0 = true
    · have hi : inst = .system false 0#16 := by
        cases inst <;> simp [Instr.isSvc0] at hsvc
        rcases hsvc with ⟨rfl, rfl⟩
        rfl
      subst inst
      rw [Program.evalInst_svc0, hs]
      exact heap_physPlusRw_standardSvc s0 (hp hf)
    · have hi : inst.isSvc0 = false := Bool.eq_false_iff.mpr hsvc
      rw [evalInst_eq_execInst_of_not_isSvc0 _ hi]
      have hv := execInst_vmFields_of_not_isSvc0 hi s0
      unfold physPlusRw
      rw [hv.physMemAvail_eq, rwBytes_congr hv.perm_eq]
  | halt_unmapped _ _ _ => rfl
  | extern _ he _ _ => rw [hn s0.pc] at he; nomatch he
  | extern_fault _ he _ => rw [hn s0.pc] at he

/-- The same argument includes transient and OOM states of the actual
execution, not just successful subroutine postconditions. Proving the
reachable-SVC policy for the allocating loop is still a separate obligation. -/
theorem heap_physPlusRw_steps {P : Program} {s0 sf : State}
    (hn : ∀ pc, P.externAt? pc = none) (hs : P.svc = Syscall.standard)
    (h : Steps P s0 sf)
    (hp : ∀ s, Steps P s0 s →
      P.fetchMem s.mem s.pc = some (.system false 0#16) → HeapAllocSvcState s) :
    physPlusRw sf = physPlusRw s0 := by
  induction h with
  | refl _ => rfl
  | @step s0 sm sf hfirst _ ih =>
    exact (ih (fun s hr => hp s (Steps.step hfirst hr))).trans
      (heap_physPlusRw_step hn hs (hp s0 (Steps.refl s0)) hfirst)

/-- A completed dynamic transition preserves the RW cover and physical
invariant across any number of previous calls, with no accumulated transient
delta in the next call's resource budget. -/
theorem heap_physical_post (sInit s0 sf : State)
    (ivs ivsf : List (BitVec 64 × Nat))
    (hi : physPlusRw s0 = physPlusRw sInit)
    (hc : HeapRwCover sInit.mem s0.mem ivs)
    (hu : HeapRwUpgrade s0.mem sf.mem ivs)
    (hn : MallocngNoOrphanMappings ivs ivsf s0.mem sf.mem)
    (he : physPlusRw sf = physPlusRw s0) :
    physPlusRw sf = physPlusRw sInit ∧ HeapRwCover sInit.mem sf.mem ivsf :=
  ⟨he.trans hi, heapRwCover_post sInit.mem s0.mem sf.mem ivs ivsf hc hu hn⟩

/-- Combined VA/physical discharge for a current allocator call in a real
execution from the unchanged reviewed initial resource condition. No numeric
RW-growth or physical-conservation premise is assumed: both follow from
the explicit pointwise and reachable-SVC execution obligations. -/
theorem heap_oom_false_of_execution {P : Program} (h : HeapContext) (n : Nat)
    (sInit s0 sf : State) (budget : MallocngBudget)
    (ivs : List (BitVec 64 × Nat)) (request peak : Nat)
    (hf : HeapResourcesFit h n sInit)
    (hpc : budget.peakCost ≤ heapPeakCost h n)
    (hpn : budget.peakCount ≤ heapPeakCount h)
    (hil : ivs.length ≤ 48 + 2 * budget.peakCount)
    (his : (ivs.map Prod.snd).sum ≤
      MallocngBaseOverhead + MallocngLinearFactor * budget.peakCost)
    (hc : ∀ a, (s0.mem.perm a).mapped = true →
      MallocngInIntervals (h.staticIvs ++ ivs) a)
    (hr : request ≤ heapMaxRequest n) (hp : peak ≤ heapPeakCount h)
    (hn : ∀ pc, P.externAt? pc = none) (hs : P.svc = Syscall.standard)
    (he : Steps P sInit sf)
    (hpolicy : ∀ s, Steps P sInit s →
      P.fetchMem s.mem s.pc = some (.system false 0#16) → HeapAllocSvcState s)
    (hrw : HeapRwCover sInit.mem s0.mem ivs)
    (hu : HeapRwUpgrade s0.mem sf.mem ivs)
    (ho : MallocngOomCond Syscall.standard request peak s0 sf) : False :=
  heap_oom_false_of_rwCover h n sInit s0 sf budget ivs Syscall.standard request peak hf
    hpc hpn hil his hc hr hp
    VerifiedLibraries.Mallocng.Proofs.mallocngSanitizedSvc_standard
    (heap_physPlusRw_steps hn hs he hpolicy) hrw hu ho

end CaseStudies.AlloyRlp.Proofs
