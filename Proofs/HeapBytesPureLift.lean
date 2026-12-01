module

public import CaseStudies.AlloyRlp.Proofs.HeapBytesPlaced
public import ProofLib.Process.OracleEq

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 ProofLib

/-- Whole-execution lifting also recovers the immutable oracle and symbol table.
A library call's narrower memory-operation contract need not expose those
fields: they follow from the actual hook-free standard-handler execution. -/
theorem heapBytes_liftPure {prog : Program} {target : BitVec 64} {s0 : State}
    {P : SepProp} {post : State → SepProp → Prop}
    (hext : ∀ pc, prog.externAt? pc = none)
    (hwp : SepWP (prog.withSvc noSyscalls) target s0 P post)
    (hsvc : prog.svc = Syscall.standard := by rfl) :
    SepWP prog target s0 P (fun sf Q =>
      ProofLib.NonSyscallPreserved s0 sf ∧ sf.oracle = s0.oracle ∧
        sf.symtab = s0.symtab ∧ post sf Q) := by
  apply SepWP.of_reaches_pc
  intro R hm hL
  have hL' : (prog.withSvc noSyscalls).CodeLoaded s0.mem := hL.of_base_code rfl rfl
  obtain ⟨sf, hsteps, hout⟩ := SepWP.to_reaches_pc hwp hm hL'
  rcases hout with ⟨hpc, hrun, Q, hQ, hpost⟩ | ⟨_, hoom⟩
  · obtain ⟨hsteps', hnsp⟩ := steps_lift_noSyscalls hext hsvc hsteps hrun
    exact ⟨sf, hsteps', Or.inl ⟨hpc, hrun, Q, hQ, hnsp,
      hsteps'.oracle_eq_of_standard hsvc hext, hsteps'.symtab_eq, hpost⟩⟩
  · exact False.elim (not_satisfies_false_sepConj hoom)

end CaseStudies.AlloyRlp.Proofs
