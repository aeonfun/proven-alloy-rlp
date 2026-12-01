module

public import CaseStudies.AlloyRlp.Proofs.HeapExecution

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 ProofLib ProofLib.StdStartup VerifiedLibraries.Mallocng

set_option maxHeartbeats 8000000
set_option Elab.async false

/- The restricted allocator dispatcher is used only as a proof device. Good
normal/OOM traces are transported instruction-for-instruction to the actual
standard dispatcher below; no execution premise or code override is added. -/
theorem append_alloc_eq_standard_of_good {s : State}
    (hr : (allocMallocng s).status = .Running ∨ (allocMallocng s).status = .OutOfMemory) :
    allocMallocng s = Syscall.standard s := by
  unfold allocMallocng at hr ⊢
  by_cases hcond : (s.readReg64 Reg.x8 == SYS_MPROTECT && s.readReg64 Reg.x2 != MMAP_PROT_RW) = true
  · simp only [hcond, ↓reduceIte, State.setStatus] at hr
    rcases hr with hr | hr <;> contradiction
  · simp only [Bool.not_eq_true] at hcond
    simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hr ⊢
    have hstd : Syscall.standard = execSyscall := rfl
    rw [hstd]
    unfold Syscall.alloc Syscall.dispatch at hr
    cases hfind : Syscall.allocTable.find? (·.1 == s.readReg64 Reg.x8) with
    | none =>
      simp only [hfind, State.setStatus] at hr
      rcases hr with hr | hr <;> contradiction
    | some p =>
      rcases p with ⟨nr, fn⟩
      have hmem := List.mem_of_find?_eq_some hfind
      have hpred : (nr == s.readReg64 Reg.x8) = true :=
        List.find?_some (p := fun x : BitVec 64 × (State → State) => x.1 == s.readReg64 Reg.x8) hfind
      have hx8 : s.readReg64 .x8 = nr := (beq_iff_eq.mp hpred).symm
      simp only [Syscall.allocTable, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with h | h | h | h | h | h <;> injection h with hnr _ <;> subst hnr
      · rw [alloc_brk s hx8, execSyscall_brk s hx8]
      · rw [alloc_munmap s hx8, execSyscall_munmap s hx8]
      · rw [alloc_mremap s hx8, execSyscall_mremap s hx8]
      · rw [alloc_mmap s hx8, execSyscall_mmap s hx8]
      · rw [alloc_mprotect s hx8, execSyscall_mprotect s hx8]
      · rw [alloc_madvise s hx8]
        unfold execSyscall Syscall.standard Syscall.dispatch Syscall.standardTable
          Syscall.stdioTable Syscall.fileIoOnlyTable Syscall.pollTable Syscall.allocTable
        simp [hx8, SYS_BRK, SYS_MUNMAP, SYS_MREMAP, SYS_MMAP, SYS_MPROTECT, SYS_MADVISE]


theorem append_allocSvc_valid : MallocngSvcValid allocMallocng := by
  intro s
  rcases VerifiedLibraries.Mallocng.Proofs.mallocngSvcValid_standard s with ⟨hb, hu, hm, hp, hr⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro he
    rw [heap_allocSvc_eq_standard s (by
      simp [HeapAllocSvcState, he, SYS_BRK, SYS_MUNMAP, SYS_MREMAP, SYS_MMAP, SYS_MPROTECT, SYS_MADVISE])]
    exact hb he
  · intro he
    rw [heap_allocSvc_eq_standard s (by
      simp [HeapAllocSvcState, he, SYS_BRK, SYS_MUNMAP, SYS_MREMAP, SYS_MMAP, SYS_MPROTECT, SYS_MADVISE])]
    exact hu he
  · intro he
    rw [heap_allocSvc_eq_standard s (by
      simp [HeapAllocSvcState, he, SYS_BRK, SYS_MUNMAP, SYS_MREMAP, SYS_MMAP, SYS_MPROTECT, SYS_MADVISE])]
    exact hm he
  · intro he hprot
    rw [heap_allocSvc_eq_standard s (by
      simp [HeapAllocSvcState, he, hprot, SYS_BRK, SYS_MUNMAP, SYS_MREMAP, SYS_MMAP, SYS_MPROTECT, SYS_MADVISE])]
    exact hp he hprot
  · intro he
    have he' : s.readReg64 .x8 = SYS_MREMAP := he
    rw [heap_allocSvc_eq_standard s (by
      simp [HeapAllocSvcState, he', SYS_BRK, SYS_MUNMAP, SYS_MREMAP, SYS_MMAP, SYS_MPROTECT, SYS_MADVISE])]
    exact hr he

theorem append_allocSvc_sanitized : MallocngSanitizedSvc allocMallocng := by
  intro s hrun hcall hprot hflags hzero hnonzero hoom
  have he := heap_allocSvc_eq_standard s (by
    simp [HeapAllocSvcState, hcall, SYS_BRK, SYS_MUNMAP, SYS_MREMAP, SYS_MMAP, SYS_MPROTECT, SYS_MADVISE])
  rw [he] at hoom
  exact VerifiedLibraries.Mallocng.Proofs.mallocngSanitizedSvc_standard s hrun hcall hprot hflags hzero hnonzero hoom

theorem append_steps_start_good {P : Program} {s sf : State} (hs : Steps P s sf)
    (hg : sf.status = .Running ∨ sf.status = .OutOfMemory) :
    s.status = .Running ∨ s.status = .OutOfMemory := by
  cases hs with
  | refl => exact hg
  | step h _ => exact Or.inl h.status_running

theorem append_steps_alloc_to_standard {P : Program} {s0 sf : State}
    (hn : ∀ pc, P.externAt? pc = none) (hsvc : P.svc = Syscall.standard)
    (hs : Steps (P.withSvc allocMallocng) s0 sf)
    (hg : sf.status = .Running ∨ sf.status = .OutOfMemory) : Steps P s0 sf := by
  induction hs with
  | refl s => exact Steps.refl s
  | @step s1 s2 s3 hfirst hrest ih =>
    have hg2 := append_steps_start_good hrest hg
    have ht : Steps P s2 s3 := ih hg
    have hfetch : (P.withSvc allocMallocng).fetchMem s1.mem s1.pc = P.fetchMem s1.mem s1.pc := by
      unfold Program.fetchMem
      rw [Program.withSvc_externAt?]
    cases hfirst with
    | @exec inst hrun hget =>
      have heval : (P.withSvc allocMallocng).evalInst inst s1 = P.evalInst inst s1 := by
        by_cases hsys : inst.isSvc0 = true
        · have hi : inst = .system false 0#16 := by
            cases inst <;> simp [Instr.isSvc0] at hsys
            rcases hsys with ⟨rfl, rfl⟩
            rfl
          subst inst
          have hgood : (allocMallocng s1).status = .Running ∨ (allocMallocng s1).status = .OutOfMemory := by
            simpa only [Program.evalInst_svc0, Program.withSvc_svc, evalSvc_allocMallocng] using hg2
          rw [Program.evalInst_svc0, Program.withSvc_svc, evalSvc_allocMallocng,
            Program.evalInst_svc0, hsvc, evalSvc_standard, append_alloc_eq_standard_of_good hgood]
        · have hno : inst.isSvc0 = false := Bool.eq_false_iff.mpr hsys
          rw [evalInst_eq_execInst_of_not_isSvc0 hno, evalInst_eq_execInst_of_not_isSvc0 hno]
      rw [heval] at ht
      exact Steps.step (Step.exec hrun (hfetch ▸ hget)) ht
    | halt_unmapped _ _ _ =>
      rcases hg2 with hh | hh <;> cases s1 <;> cases hh
    | extern _ he _ _ => rw [Program.withSvc_externAt?, hn] at he; nomatch he
    | extern_fault _ he _ => rw [Program.withSvc_externAt?, hn] at he; nomatch he

end CaseStudies.AlloyRlp.Proofs
