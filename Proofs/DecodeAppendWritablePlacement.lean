module

public import CaseStudies.AlloyRlp.Proofs.DecodeAppendWritableWrappers
public import CaseStudies.AlloyRlp.Proofs.HeapAllocatorCarriedPlaced

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

/-- Same actual carried code placement, with validity proved at owned syscall
ranges. This is internal proof vocabulary, never an export assumption. -/
class AppendWritablePlacement where
  mpl : MultiPlacement
  svc : State → State
  placeable : heapAllocatorCarried.Placeable mpl
  svcValid : AppendWritableSvcValid svc

def appendWritablePortSvc (i : AppendWritablePlacement) : State → State := i.svc

theorem appendWritablePortSvcValid (i : AppendWritablePlacement) :
    AppendWritableSvcValid (appendWritablePortSvc i) := i.svcValid

/-- The actual brk query/growth call, with the machine-path monotonicity fact
made explicit for the local guard. -/
theorem appendWritable_brk_eval [i : AppendWritablePlacement] {s : State}
    (hx8 : s.readReg64 .x8 = 214#64)
    (hmono : s.readReg64 .x0 = 0#64 ∨ s.brk.toNat ≤ (s.readReg64 .x0).toNat) :
    (heapAllocatorCarried.blockProgram i.mpl 7 (svc := i.svc)).evalInst (.system false 0#16) s =
      execBrk s := by
  have he : i.svc s = execBrk s := (i.svcValid s).1 hx8 hmono
  have ha : Syscall.alloc s = execBrk s := alloc_brk s hx8
  rw [Program.evalInst_svc0]
  have hs : (heapAllocatorCarried.blockProgram i.mpl 7 (svc := i.svc)).svc = i.svc := rfl
  rw [hs]
  have hsame : evalSvc i.svc s = evalSvc Syscall.alloc s := by
    unfold evalSvc
    rw [he, ha]
  exact hsame.trans ((evalSvc_alloc s).trans ha)

end CaseStudies.AlloyRlp.Proofs
