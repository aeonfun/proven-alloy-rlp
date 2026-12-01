module

public import CaseStudies.AlloyRlp.Proofs.ProcessPreservation
public import VerifiedLibraries.RustStd.Proofs.Wave2.FromUtf8Step

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 ProofLib VerifiedLibraries.RustStd

/-- The UTF-8 loop retains process state at every iteration. -/
structure NonHeapFuPreserved (s_entry s : State) : Prop where
  running : s.status = .Running
  sp_eq : s.sp = s_entry.sp
  lr_eq : s.readReg64 .lr = s_entry.readReg64 .lr
  cs : CalleeSavedPreserved s_entry s
  proc : NonHeapProcPreserved s_entry s

theorem NonHeapFuPreserved.refl {s : State} (hr : s.status = .Running) : NonHeapFuPreserved s s :=
  ⟨hr, rfl, rfl, CalleeSavedPreserved.rfl s, nonHeapProc_refl s⟩

theorem NonHeapFuPreserved.step {s0 s1 s2 : State} (h1 : NonHeapFuPreserved s0 s1)
    (hr2 : s2.status = .Running) (hsp : s2.sp = s1.sp) (hlr : s2.readReg64 .lr = s1.readReg64 .lr)
    (hcs : CalleeSavedPreserved s1 s2) (hp : NonHeapProcPreserved s1 s2) : NonHeapFuPreserved s0 s2 :=
  ⟨hr2, hsp.trans h1.sp_eq, hlr.trans h1.lr_eq, h1.cs.trans hcs, nonHeapProc_trans h1.proc hp⟩

structure NonHeapFuLoopRegs (s_entry s : State)
    (p tbl ret : BitVec 64) (len idx : Nat) : Prop where
  pres : NonHeapFuPreserved s_entry s
  x0_eq : s.readReg64 .x0 = p
  x1_eq : s.readReg64 .x1 = BitVec.ofNat 64 len
  x8_eq : s.readReg64 .x8 = ret
  x9_eq : s.readReg64 (.gpr 9#5) = BitVec.ofNat 64 idx
  x10_eq : s.readReg64 (.gpr 10#5) = BitVec.ofNat 64 (len - 15)
  x11_eq : s.readReg64 (.gpr 11#5) = utf8AlignOff p
  x12_eq : s.readReg64 (.gpr 12#5) = tbl

theorem NonHeapFuLoopRegs.preserve {s0 s1 s2 : State}
    {p tbl ret : BitVec 64} {len idx : Nat}
    (h : NonHeapFuLoopRegs s0 s1 p tbl ret len idx)
    (hr2 : s2.status = .Running) (hsp : s2.sp = s1.sp)
    (hlr : s2.readReg64 .lr = s1.readReg64 .lr)
    (hcs : CalleeSavedPreserved s1 s2) (hp : NonHeapProcPreserved s1 s2)
    (hx0 : s2.readReg64 .x0 = s1.readReg64 .x0)
    (hx1 : s2.readReg64 .x1 = s1.readReg64 .x1)
    (hx8 : s2.readReg64 .x8 = s1.readReg64 .x8)
    (hx9 : s2.readReg64 (.gpr 9#5) = s1.readReg64 (.gpr 9#5))
    (hx10 : s2.readReg64 (.gpr 10#5) = s1.readReg64 (.gpr 10#5))
    (hx11 : s2.readReg64 (.gpr 11#5) = s1.readReg64 (.gpr 11#5))
    (hx12 : s2.readReg64 (.gpr 12#5) = s1.readReg64 (.gpr 12#5)) :
    NonHeapFuLoopRegs s0 s2 p tbl ret len idx :=
  ⟨h.pres.step hr2 hsp hlr hcs hp,
   hx0.trans h.x0_eq, hx1.trans h.x1_eq, hx8.trans h.x8_eq,
   hx9.trans h.x9_eq, hx10.trans h.x10_eq, hx11.trans h.x11_eq, hx12.trans h.x12_eq⟩


/-- The UTF-8 helper keeps its original memory/result contract and process state. -/
def nonHeapCoreFromUtf8ROSpec (tbl : BitVec 64) :=
  let spec := coreFromUtf8ROSpec tbl
  { spec with post := fun x s0 sf =>
      (SepProp.pure (NonHeapProcPreserved s0 sf) ∗ spec.post x s0 sf) }

end CaseStudies.AlloyRlp.Proofs
