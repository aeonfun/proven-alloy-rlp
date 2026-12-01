module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawMallocSlotResume

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Actual alloc_slot normal continuation from the full returned core.
The context bounds and both context loads are derived from owned core WF;
no invariant, lookup result or caller instruction block is assumed. -/
theorem raw_malloc_slot_resume_core [RlpRawPlaced] (s0 : State) (st : MallocngSt)
    (inflight liveCost peakCost : Nat) (γ : GhostName) (sc idx : Nat)
    (hsc : sc < 48) (hidx : idx ≤ 31)
    (hpc : s0.pc = rawPl27.base + 768#64) (hrun : s0.status = .Running)
    (hw0 : s0.readReg32 .x0 = BitVec.ofNat 32 idx)
    (hx19 : s0.readReg64 .x19 = BitVec.ofNat 64 sc)
    (hx24 : s0.readReg64 .x24 = pageOf (rawAllocatorAddrs rawMpl).lock)
    (hx25 : s0.readReg64 .x25 = pageOf (rawAllocatorAddrs rawMpl).ctx) :
    SepWP (rawPC27.rebase rawPl27.base (fun _ => none)) (rawPl27.base + 416#64) s0
      (MallocngCoreStInflightA inflight γ (rawAllocatorAddrs rawMpl)
        s0.brkStart s0.brk liveCost peakCost st)
      (sepPost (fun sf => sf.sp = s0.sp ∧ sf.brk = s0.brk ∧ sf.mem = s0.mem ∧
        MallocngProcPreserved s0 sf ∧ RawMallocEnframePreserved s0 sf (s0.readReg64 .fp) s0.physMemAvail ∧
        sf.readReg64 .x0 = (rawAllocatorAddrs rawMpl).lock ∧
        sf.readReg64 .x19 = BitVec.zeroExtend 64 st.ctx.mmapCounter ∧
        sf.readReg64 .x20 = s0.readReg64 .x20 ∧ sf.readReg64 .x21 = BitVec.ofNat 64 idx ∧
        (∃ hAct : sc < st.ctx.active.length, sf.readReg64 .x22 = st.ctx.active[sc]'hAct) ∧
        sf.readReg64 .x23 = BitVec.ofNat 64 idx)
        (MallocngCoreStInflightA inflight γ (rawAllocatorAddrs rawMpl)
          s0.brkStart s0.brk liveCost peakCost st)) := by
  have hremember := raw_malloc_core_remember_wf inflight γ (rawAllocatorAddrs rawMpl)
    s0.brkStart s0.brk liveCost peakCost st emp
  simp only [sepConj_emp] at hremember
  apply SepWP.weaken_pre hremember
  apply SepWP.pure_elim; intro hwf
  have hc := raw_malloc_slot_resume s0 st.ctx sc idx hsc hidx hwf.ctx_lens.1
    hwf.ctx_lens.2.1 hwf.ctx_lens.2.2.1 hwf.ctx_lens.2.2.2.1
    (by simp [hwf.ctx_lens.2.2.2.2.1]) hpc hrun hw0 hx19 hx24 hx25
  refine SepWP.done_sepPost hc (F := rawMallocSeqCoreRest γ (rawAllocatorAddrs rawMpl) st)
    ?_ ?_ ?_
  · rw [raw_malloc_core_context _ _ _ _ _ _ _ _ hwf]
    exact Entails.refl _
  · intro sf _ _ h
    rcases h with ⟨hsp, hbrk, hmem, hproc, hcs, h0, h19, h20, h21, h22, h23⟩
    exact ⟨hsp, hbrk, hmem, hproc, hcs, h0, h19, h20, h21, ⟨_, h22⟩, h23⟩
  · rw [raw_malloc_core_context _ _ _ _ _ _ _ _ hwf]
    exact Entails.refl _

end CaseStudies.AlloyRlp.Proofs.Raw
