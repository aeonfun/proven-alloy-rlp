module

public import CaseStudies.AlloyRlp.Proofs.TierCHeapMemcpy
public import CaseStudies.AlloyRlp.Proofs.HeapVecU8Oom
public import ProofLib.Process.OracleEq

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib ProofLib.StdStartup VerifiedLibraries.Mallocng

/-- The actual stock copy call, with a read-only borrowed source and every
owned destination byte. Rechecking at noSyscalls recovers exact VM/process
preservation in addition to the stock ABI contract. -/
theorem tierCHeap_memcpyRO_call [RlpTierCHeapPlaced]
    (P : Program) (hno : ∀ pc, P.externAt? pc = none) (hsvc : P.svc = Syscall.standard)
    (s0 : State) (data input : BitVec 64) (bs : List (BitVec 8))
    (hb : bs.length < 2^64)
    (hpc : s0.pc = nestedMpl.base 19) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hx0 : s0.readReg64 .x0 = data) (hx1 : s0.readReg64 .x1 = input)
    (hx2 : s0.readReg64 .x2 = BitVec.ofNat 64 bs.length)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem) :
    SepWP P (s0.readReg64 .lr) s0
      (memRegion data bs.length ∗ pointsToBytesRO input bs)
      (sepPost (fun sf =>
        ProofLib.NonSyscallPreserved s0 sf ∧ sf.readReg64 .x0 = data ∧
        sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧ StdStatePreserved s0 sf ∧
        MallocngProcPreserved s0 sf)
        (pointsToBytes data bs ∗ pointsToBytesRO input bs)) := by
  have hpure : SepWP (P.withSvc noSyscalls) (s0.readReg64 .lr) s0
      (memRegion data bs.length ∗ pointsToBytesRO input bs)
      (sepPost (fun sf => sf.readReg64 .x0 = data ∧ sf.sp = s0.sp ∧
        CalleeSavedPreserved s0 sf ∧ StdStatePreserved s0 sf)
        (pointsToBytes data bs ∗ pointsToBytesRO input bs)) := by
    have hcall := tierCHeap_memcpyRO_svc noSyscalls (P.withSvc noSyscalls)
      (by intro pc; simpa only [externAt?_withSvc] using hno pc) rfl
    refine SepWP.call_subroutine_frame hcall
      (x := (data, input, bs)) (F := emp) hpc hrun hsp rfl ?_ ?_ ?_ ?_ ?_
    · intro R hm
      simpa [MultiPlacedLib.withCodeLoaded, stdMemcpyROSpec, hcl, hx0, hx1, hx2, hb,
        sepConj_assoc] using hm
    · intro R sf hs hm
      simp [MultiPlacedLib.withCodeLoaded, stdMemcpyROSpec] at hm
    · intro R code sf hs hm
      simp [MultiPlacedLib.withCodeLoaded, stdMemcpyROSpec] at hm
    · intro sf hpcf hrunf hspf hcsf
      simp only [MultiPlacedLib.withCodeLoaded, stdMemcpyROSpec, sepConj_emp]
      apply SepWP.pure_elim
      intro hout
      apply SepWP.done hpcf hrunf
      exact ⟨⟨hout.1, hspf, hcsf, hout.2⟩, Entails.refl _⟩
    · intro R sf hs hm
      simp [MultiPlacedLib.withCodeLoaded, stdMemcpyROSpec] at hm
  
  refine SepWP.mono (heapVecU8_with_steps (SepWP.lift_noSyscalls hno hpure hsvc)) ?_
  intro sf Q hpcf hrunf hf
  rcases hf with ⟨hs, hvm, ⟨h0, hspf, hcs, hstd⟩, hQ⟩
  have hor := hs.oracle_eq_of_standard hsvc hno
  have hsym := hs.symtab_eq
  have hproc : MallocngProcPreserved s0 sf := by
    unfold MallocngProcPreserved StdStatePreserved at *
    simp_all
  exact ⟨⟨hvm, h0, hspf, hcs, hstd, hproc⟩, hQ⟩

end CaseStudies.AlloyRlp.Proofs
