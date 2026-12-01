module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawBrkInitialGrow
public import CaseStudies.AlloyRlp.Proofs.HeaderRawMetaMmapBounds

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs
open ProofLib.ProgramReflection ProofLib.GenPlacedFetches

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- The accepted initial brk result follows the actual fallthrough. -/
theorem raw_meta_brk_initial_accepted [RlpRawPlaced] (s0 : State)
    (hpc : s0.pc = rawPl25.base + 468#64) (hrun : s0.status = .Running)
    (he : s0.readReg64 .x22 = s0.readReg64 .x0) :
    SepWP (rawPC25.rebase rawPl25.base (fun _ => none))
      (rawPl25.base + 476#64) s0 emp
      (sepPost (fun sf => sf.sp = s0.sp ∧ sf.mem = s0.mem ∧
        sf.brk = s0.brk ∧ sf.physMemAvail = s0.physMemAvail ∧
        (∀ r : Reg, sf.readReg64 r = s0.readReg64 r) ∧
        MallocngProcPreserved s0 sf) emp) := by
  have hz : s0.readReg64 .x22 - s0.readReg64 .x0 = 0#64 := by rw [he]; bv_arith
  unfold MallocngProcPreserved
  wp_step; wp_step
  apply SepWP.done (by simp [arm64_norm]) (by simp [arm64_norm, hrun])
  constructor
  · simp [arm64_norm]
  · exact Entails.refl _

/-- Collision rejection follows the actual backward branch to mmap setup. -/
theorem raw_meta_brk_initial_rejected [RlpRawPlaced] (s0 : State)
    (hpc : s0.pc = rawPl25.base + 468#64) (hrun : s0.status = .Running)
    (he : s0.readReg64 .x22 ≠ s0.readReg64 .x0) :
    SepWP (rawPC25.rebase rawPl25.base (fun _ => none))
      (rawPl25.base + 304#64) s0 emp
      (sepPost (fun sf => sf.sp = s0.sp ∧ sf.mem = s0.mem ∧
        sf.brk = s0.brk ∧ sf.physMemAvail = s0.physMemAvail ∧
        (∀ r : Reg, sf.readReg64 r = s0.readReg64 r) ∧
        MallocngProcPreserved s0 sf) emp) := by
  have hz : s0.readReg64 .x22 - s0.readReg64 .x0 ≠ 0#64 := by
    intro hz
    apply he
    bv_arith
  unfold MallocngProcPreserved
  wp_step; wp_step
  apply SepWP.done (by simp [arm64_norm, he]) (by simp [arm64_norm, hrun])
  constructor
  · simp [arm64_norm]
  · exact Entails.refl _

/-- The real compare and branch select the decommit or fallback path
without a caller assumption about the brk syscall's result. -/
theorem raw_meta_brk_initial_dispatch [RlpRawPlaced] (s0 : State)
    (hpc : s0.pc = rawPl25.base + 468#64) (hrun : s0.status = .Running) :
    SepWP (rawPC25.rebase rawPl25.base (fun _ => none))
      (if s0.readReg64 .x22 = s0.readReg64 .x0 then
        rawPl25.base + 476#64 else rawPl25.base + 304#64) s0 emp
      (sepPost (fun sf => sf.sp = s0.sp ∧ sf.mem = s0.mem ∧
        sf.brk = s0.brk ∧ sf.physMemAvail = s0.physMemAvail ∧
        (∀ r : Reg, sf.readReg64 r = s0.readReg64 r) ∧
        MallocngProcPreserved s0 sf) emp) := by
  by_cases he : s0.readReg64 .x22 = s0.readReg64 .x0
  · rw [ite_eq_left he]
    exact raw_meta_brk_initial_accepted s0 hpc hrun he
  · rw [ite_eq_right he]
    exact raw_meta_brk_initial_rejected s0 hpc hrun he


/-- An accepted initial brk result executes the real comparison and
MAP_FIXED guard decommit through SVC, VM-wait, helper and RET to +508.
The exact caller cell, wrapper post and physical potential are retained. -/
theorem raw_meta_brk_initial_decommit [RlpRawPlaced] (s0 : State)
    (ctx addr newBrk tp : BitVec 64) (errnoVal : BitVec 32) (bs : List (BitVec 8))
    (hbs : bs.length = 4096) (hmin : 65536 ≤ addr.toNat)
    (ha : 4096 ∣ addr.toNat) (hfit : addr.toNat + 4096 ≤ 2^48)
    (hpc : s0.pc = rawPl25.base + 468#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (htp : s0.tpidrEl0 = tp)
    (hctx : s0.readReg64 .x1 = ctx) (hpage : s0.readReg64 .x24 = 4096#64)
    (hnew : s0.readReg64 .x22 = newBrk) (hresult : s0.readReg64 .x0 = newBrk)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl s0.mem) :
    SepWP (rawPC25.rebase rawPl25.base (fun _ => none)) (rawPl25.base + 508#64) s0
      (((ctx + 920#64) ↦₆₄ addr) ∗ stackFrame s0 64 ∗ ((tp - 0xa4#64) ↦₃₂ errnoVal) ∗
        (addr ↦ₛ bs) ∗ memMapped addr 4096)
      (fun sf Q => sf.sp = s0.sp ∧ physPlusRw sf = physPlusRw s0 ∧
        (Q ⊢ (rawAllocatorMmapDecommitSpec tp addr errnoVal bs 4096).post () s0 sf ∗
          ((ctx + 920#64) ↦₆₄ addr))) := by
  have hreq := raw_meta_brk_initial_accepted s0 hpc hrun (hnew.trans hresult.symm)
  rw [← emp_sepConj (((ctx + 920#64) ↦₆₄ addr) ∗ stackFrame s0 64 ∗
    ((tp - 0xa4#64) ↦₃₂ errnoVal) ∗ (addr ↦ₛ bs) ∗ memMapped addr 4096)]
  refine heapVecU8_seq_frame hreq ?_
  intro sm Q hpcm hrunm ⟨⟨hspm, hmem, hbrk, hphys, hregs, hproc⟩, hQ⟩
  apply SepWP.weaken_pre (sepConj_mono_left hQ)
  rw [emp_sepConj]
  have hspA : sm.spAligned = true := by simpa only [State.spAligned, hspm] using hsp
  have hc : alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl sm.mem := by rwa [hmem]
  have heq : physPlusRw sm = physPlusRw s0 := by simp only [physPlusRw, hmem, hphys]
  have htpM : sm.tpidrEl0 = tp := hproc.2.2.1.trans htp
  have hcall := raw_meta_mmap_decommit_complete sm ctx addr newBrk tp errnoVal bs
    hbs hmin ha hfit hpcm hrunm hspA htpM
    ((hregs .x1).trans hctx) ((hregs .x24).trans hpage) ((hregs .x22).trans hnew) hc
  have hpost (sf : State) :
      (rawAllocatorMmapDecommitSpec tp addr errnoVal bs 4096).post () sm sf =
      (rawAllocatorMmapDecommitSpec tp addr errnoVal bs 4096).post () s0 sf := by
    rcases hproc with ⟨hf, ht, hp, hb, ho, hs, ha⟩
    simp only [rawAllocatorMmapDecommitSpec, MallocngProcPreserved,
      hf, ht, hp, hb, ho, hs, ha, hmem, hphys, hbrk, stackFrame, hspm]
  simpa only [hspm, heq, hpost, stackFrame] using hcall

end CaseStudies.AlloyRlp.Proofs.Raw
