module

public import Arm64

@[expose] public section
namespace CaseStudies.AlloyRlp
open Arm64

/-- Process and system state preserved by the non-allocating exports. This
includes every modeled process field, the thread pointer, and FPSR. FPCR is not
modeled. General/SIMD registers, NZCV, PC, SP, memory and execution status are
covered by the functional contract and the subroutine calling convention. -/
def NonHeapProcPreserved (s0 sf : State) : Prop :=
  sf.fs = s0.fs ∧ sf.trace = s0.trace ∧ sf.tpidrEl0 = s0.tpidrEl0 ∧
  sf.brkStart = s0.brkStart ∧ sf.oracle = s0.oracle ∧ sf.symtab = s0.symtab ∧
  sf.sigActions = s0.sigActions ∧ sf.fpsr = s0.fpsr ∧ sf.brk = s0.brk ∧
  sf.oracleIdx = s0.oracleIdx ∧ sf.exclFails = s0.exclFails ∧
  sf.sigAltStack = s0.sigAltStack ∧ sf.physMemAvail = s0.physMemAvail

end CaseStudies.AlloyRlp
