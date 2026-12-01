module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawBrkSaved
public import ProofLib.SepLogic.WPFrozen
public import CaseStudies.AlloyRlp.Proofs.HeaderRawVmUpgrade

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs
open VerifiedLibraries.Mallocng.Proofs.AllocMetaFullH

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- The guard-decommit request retains the registers needed by the common
metadata stores. Every argument is still derived from the real instructions. -/
theorem raw_meta_guard_request_saved [RlpRawPlaced] (s0 : State)
    (ctx addr newBrk : BitVec 64)
    (hpc : s0.pc = rawPl25.base + 476#64) (hrun : s0.status = .Running)
    (hctx : s0.readReg64 .x1 = ctx) (hpage : s0.readReg64 .x24 = 4096#64)
    (hnew : s0.readReg64 .x22 = newBrk) :
    SepWP (rawPC25.rebase rawPl25.base (fun _ => none)) rawPl33.base s0
      ((ctx + 920#64) ↦₆₄ addr)
      (sepPost (fun sf => sf.readReg64 .x0 = addr ∧
        sf.readReg64 .x1 = 4096#64 ∧ sf.readReg64 .x2 = 0#64 ∧
        sf.readReg64 .x3 = 0x32#64 ∧ sf.readReg32 .x4 = BitVec.allOnes 32 ∧
        sf.readReg64 .x5 = 0#64 ∧ sf.readReg64 .x20 = s0.readReg64 .x20 ∧
        sf.readReg64 .x21 = newBrk - 4096#64 ∧ sf.readReg64 .x22 = newBrk ∧
        sf.readReg64 .x24 = 4096#64 ∧ sf.readReg64 .lr = rawPl25.base + 508#64 ∧
        sf.sp = s0.sp ∧ sf.mem = s0.mem ∧ sf.physMemAvail = s0.physMemAvail ∧
        sf.brk = s0.brk ∧ MallocngProcPreserved s0 sf ∧ Cs25Preserved s0 sf)
        ((ctx + 920#64) ↦₆₄ addr)) := by
  unfold MallocngProcPreserved Cs25Preserved
  wp_steps
  wp_done

/-- Complete guard decommit, with the original guard and caller storage,
callee registers, exact physical credit and loaded image retained. -/
theorem raw_meta_guard_decommit_saved [RlpRawPlaced] (s0 : State)
    (ctx addr newBrk tp : BitVec 64) (errnoVal : BitVec 32) (bs : List (BitVec 8))
    (hbs : bs.length = 4096) (hmin : 65536 ≤ addr.toNat)
    (ha : 4096 ∣ addr.toNat) (hfit : addr.toNat + 4096 ≤ 2^48)
    (hpc : s0.pc = rawPl25.base + 476#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (htp : s0.tpidrEl0 = tp)
    (hctx : s0.readReg64 .x1 = ctx) (hpage : s0.readReg64 .x24 = 4096#64)
    (hnew : s0.readReg64 .x22 = newBrk)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl s0.mem) :
    SepWP (rawPC25.rebase rawPl25.base (fun _ => none)) (rawPl25.base + 508#64) s0
      (((ctx + 920#64) ↦₆₄ addr) ∗ stackFrame s0 64 ∗
        ((tp - 0xa4#64) ↦₃₂ errnoVal) ∗ (addr ↦ₛ bs) ∗ memMapped addr 4096)
      (sepPost (fun sf => sf.readReg64 .x20 = s0.readReg64 .x20 ∧
        sf.readReg64 .x21 = newBrk - 4096#64 ∧ sf.readReg64 .x22 = newBrk ∧
        sf.readReg64 .x24 = 4096#64 ∧ sf.sp = s0.sp ∧ sf.brk = s0.brk ∧
        sf.physMemAvail = s0.physMemAvail + 4096 ∧
        physPlusRw sf = physPlusRw s0 ∧ MallocngProcPreserved s0 sf ∧
        alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl sf.mem ∧
        (∀ a, sf.mem.perm a = some Perm.rw → s0.mem.perm a = some Perm.rw) ∧
        Cs25Preserved s0 sf ∧ MallocngMappedDelta 0 0 s0.mem sf.mem)
        (((ctx + 920#64) ↦₆₄ addr) ∗ stackFrame s0 64 ∗
          ((tp - 0xa4#64) ↦₃₂ errnoVal) ∗
          (addr ↦ₙ List.replicate 4096 0#8) ∗ memMapped addr 4096)) := by
  have hreq := raw_meta_guard_request_saved s0 ctx addr newBrk hpc hrun hctx hpage hnew
  refine heapVecU8_seq_frame hreq ?_
  intro sm Q hpcm hrunm
    ⟨⟨hx0, hx1, hx2, hx3, hx4, hx5, hx20, hx21, hx22, hx24, hlr,
      hspm, hmem, hphys, hbrk, hproc, hcsReq⟩, hQ⟩
  apply SepWP.weaken_pre (sepConj_mono_left hQ)
  rw [sepConj_comm ((ctx + 920#64) ↦₆₄ addr)]
  have hspA : sm.spAligned = true := by simpa only [State.spAligned, hspm] using hsp
  have hc : alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl sm.mem := by rwa [hmem]
  have htpM : sm.tpidrEl0 = tp := hproc.2.2.1.trans htp
  have hcall := raw_meta_mmap_decommit_call sm tp addr errnoVal bs hbs hmin ha hfit
    hpcm hrunm hspA htpM hx0 hx1
    (by simp only [State.readReg32, hx2]; rfl)
    (by simp only [State.readReg32, hx3]; rfl) hx4 hx5 hc
  rw [hlr] at hcall
  have hcall' := SepWP.mono_frozen
    (Φ := alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl)
    (fun _ _ h hf => h.of_keepsFrozen hf) hc hcall
    (fun sf T _ _ hclF hp => And.intro hclF hp)
  simp only [stackFrame, hspm] at hcall' ⊢
  refine heapVecU8_seq_frame hcall' ?_
  intro sf T hpcf hrunf ⟨hclF, hspf, hcs, hpot, hT⟩
  apply SepWP.weaken_pre (sepConj_mono_left hT)
  simp only [rawAllocatorMmapDecommitSpec, sepConj_assoc]
  apply SepWP.pure_elim
  rintro ⟨hprocF, hbrkF, _, hdeltaF, hpermF, hphysF⟩
  apply SepWP.done hpcf hrunf
  have hproc0 : MallocngProcPreserved s0 sf := by
    rcases hproc with ⟨hf, ht, hp, hb, ho, hs, ha⟩
    simpa only [MallocngProcPreserved, hf, ht, hp, hb, ho, hs, ha] using hprocF
  constructor
  · refine ⟨hcs.2.1.trans hx20, hcs.2.2.1.trans hx21,
      hcs.2.2.2.1.trans hx22, hcs.2.2.2.2.2.1.trans hx24,
      hspf, hbrkF.trans hbrk, by simpa only [hphys] using hphysF,
      ?_, hproc0, hclF, ?_, raw_meta_cs25_trans hcsReq (raw_meta_cs25_of_callee hcs),
      by simpa only [hmem] using hdeltaF⟩
    · simpa only [physPlusRw, hmem, hphys] using hpot
    · intro a hr
      rw [hmem] at hpermF
      exact raw_rw_subset_decommit s0.mem addr 4096 a (by rwa [← hpermF])
  · simp only [stackFrame, hspm]
    sep_frame

theorem raw_meta_brk_store_saved [RlpRawPlaced] (s0 : State)
    (ctx priorCount priorBrk newBrk : BitVec 64)
    (hpc : s0.pc = rawPl25.base + 508#64) (hrun : s0.status = .Running)
    (hctx : s0.readReg64 .x20 + lo12Of (rawPl25.ρ "__malloc_context") = ctx)
    (hpage : s0.readReg64 .x24 = 4096#64) (hnew : s0.readReg64 .x22 = newBrk)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl s0.mem) :
    SepWP (rawPC25.rebase rawPl25.base (fun _ => none)) (rawPl25.base + 672#64) s0
      (((ctx + 40#64) ↦₆₄ priorCount) ∗ ((ctx + 920#64) ↦₆₄ priorBrk))
      (sepPost (fun sf => sf.readReg64 .x1 = ctx ∧ sf.readReg64 .x0 = 1#64 ∧
        sf.readReg64 .x20 = s0.readReg64 .x20 ∧
        sf.readReg64 .x21 = s0.readReg64 .x21 ∧ sf.readReg64 .x22 = newBrk ∧
        sf.readReg64 .x24 = 4096#64 ∧ sf.sp = s0.sp ∧ sf.brk = s0.brk ∧
        sf.mem.perm = s0.mem.perm ∧ sf.physMemAvail = s0.physMemAvail ∧
        physPlusRw sf = physPlusRw s0 ∧ MallocngProcPreserved s0 sf ∧
        alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl sf.mem ∧ Cs25Preserved s0 sf)
        (((ctx + 40#64) ↦₆₄ 1#64) ∗ ((ctx + 920#64) ↦₆₄ newBrk))) := by
  have hf508 := raw_meta_add_508_fetch rawPl25.base (fun _ => none)
  wp_step; wp_step
  wp_str64_cl m1 hm1 hcl hcl1
  wp_str64_cl m2 hm2 hcl1 hcl2
  wp_step
  have hperm : m2.perm = s0.mem.perm := hm2.trans hm1
  have hphysical : rwBytes m2 = rwBytes s0.mem := rwBytes_congr (fun a => congrFun hperm a)
  apply SepWP.done (by simp [arm64_norm]) (by simp [arm64_norm, hrun])
  constructor
  · simp [arm64_norm, hpage, hnew, hperm, physPlusRw, hphysical, MallocngProcPreserved, Cs25Preserved, hcl2]
  · sep_frame


theorem raw_meta_brk_initial_accepted_saved [RlpRawPlaced] (s0 : State)
    (hpc : s0.pc = rawPl25.base + 468#64) (hrun : s0.status = .Running)
    (he : s0.readReg64 .x22 = s0.readReg64 .x0) :
    SepWP (rawPC25.rebase rawPl25.base (fun _ => none))
      (rawPl25.base + 476#64) s0 emp
      (sepPost (fun sf => sf.sp = s0.sp ∧ sf.mem = s0.mem ∧
        sf.brk = s0.brk ∧ sf.physMemAvail = s0.physMemAvail ∧
        (∀ r : Reg, sf.readReg64 r = s0.readReg64 r) ∧
        MallocngProcPreserved s0 sf ∧ Cs25Preserved s0 sf) emp) := by
  have hz : s0.readReg64 .x22 - s0.readReg64 .x0 = 0#64 := by rw [he]; bv_arith
  unfold MallocngProcPreserved Cs25Preserved
  wp_step; wp_step
  apply SepWP.done (by simp [arm64_norm]) (by simp [arm64_norm, hrun])
  constructor
  · simp [arm64_norm]
  · exact Entails.refl _

/-- Collision rejection follows the actual backward branch to mmap setup. -/
theorem raw_meta_brk_initial_rejected_saved [RlpRawPlaced] (s0 : State)
    (hpc : s0.pc = rawPl25.base + 468#64) (hrun : s0.status = .Running)
    (he : s0.readReg64 .x22 ≠ s0.readReg64 .x0) :
    SepWP (rawPC25.rebase rawPl25.base (fun _ => none))
      (rawPl25.base + 304#64) s0 emp
      (sepPost (fun sf => sf.sp = s0.sp ∧ sf.mem = s0.mem ∧
        sf.brk = s0.brk ∧ sf.physMemAvail = s0.physMemAvail ∧
        (∀ r : Reg, sf.readReg64 r = s0.readReg64 r) ∧
        MallocngProcPreserved s0 sf ∧ Cs25Preserved s0 sf) emp) := by
  have hz : s0.readReg64 .x22 - s0.readReg64 .x0 ≠ 0#64 := by
    intro hz
    apply he
    bv_arith
  unfold MallocngProcPreserved Cs25Preserved
  wp_step; wp_step
  apply SepWP.done (by simp [arm64_norm, he]) (by simp [arm64_norm, hrun])
  constructor
  · simp [arm64_norm]
  · exact Entails.refl _

end CaseStudies.AlloyRlp.Proofs.Raw
