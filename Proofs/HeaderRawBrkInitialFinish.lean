module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawBrkFinalize
public import ProofLib.SepLogic.WPFrozen
public import CaseStudies.AlloyRlp.Proofs.HeaderRawVmUpgrade

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- The guard-decommit request retains the registers needed by the common
metadata stores. Every argument is still derived from the real instructions. -/
theorem raw_meta_guard_request [RlpRawPlaced] (s0 : State)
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
        sf.brk = s0.brk ∧ MallocngProcPreserved s0 sf)
        ((ctx + 920#64) ↦₆₄ addr)) := by
  unfold MallocngProcPreserved
  wp_steps
  wp_done

/-- Complete guard decommit, with the original guard and caller storage,
callee registers, exact physical credit and loaded image retained. -/
theorem raw_meta_guard_decommit [RlpRawPlaced] (s0 : State)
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
        (∀ a, sf.mem.perm a = some Perm.rw → s0.mem.perm a = some Perm.rw))
        (((ctx + 920#64) ↦₆₄ addr) ∗ stackFrame s0 64 ∗
          ((tp - 0xa4#64) ↦₃₂ errnoVal) ∗
          (addr ↦ₙ List.replicate 4096 0#8) ∗ memMapped addr 4096)) := by
  have hreq := raw_meta_guard_request s0 ctx addr newBrk hpc hrun hctx hpage hnew
  refine heapVecU8_seq_frame hreq ?_
  intro sm Q hpcm hrunm
    ⟨⟨hx0, hx1, hx2, hx3, hx4, hx5, hx20, hx21, hx22, hx24, hlr,
      hspm, hmem, hphys, hbrk, hproc⟩, hQ⟩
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
  rintro ⟨hprocF, hbrkF, _, _, hpermF, hphysF⟩
  apply SepWP.done hpcf hrunf
  have hproc0 : MallocngProcPreserved s0 sf := by
    rcases hproc with ⟨hf, ht, hp, hb, ho, hs, ha⟩
    simpa only [MallocngProcPreserved, hf, ht, hp, hb, ho, hs, ha] using hprocF
  constructor
  · refine ⟨hcs.2.1.trans hx20, hcs.2.2.1.trans hx21,
      hcs.2.2.2.1.trans hx22, hcs.2.2.2.2.2.1.trans hx24,
      hspf, hbrkF.trans hbrk, by simpa only [hphys] using hphysF,
      ?_, hproc0, hclF, ?_⟩
    · simpa only [physPlusRw, hmem, hphys] using hpot
    · intro a hr
      rw [hmem] at hpermF
      exact raw_rw_subset_decommit s0.mem addr 4096 a (by rwa [← hpermF])
  · simp only [stackFrame, hspm]
    sep_frame

/-- The accepted initial-growth continuation decommits the guard page
and executes both common context stores through +672. The exact guard
reservation, physical credit and caller storage survive all real calls. -/
theorem raw_meta_guard_finish [RlpRawPlaced] (s0 : State)
    (ctx priorCount addr newBrk tp : BitVec 64) (errnoVal : BitVec 32)
    (bs : List (BitVec 8))
    (hbs : bs.length = 4096) (hmin : 65536 ≤ addr.toNat)
    (ha : 4096 ∣ addr.toNat) (hfit : addr.toNat + 4096 ≤ 2^48)
    (hpc : s0.pc = rawPl25.base + 476#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (htp : s0.tpidrEl0 = tp)
    (hctx : s0.readReg64 .x1 = ctx)
    (hctxPage : s0.readReg64 .x20 + lo12Of (rawPl25.ρ "__malloc_context") = ctx)
    (hpage : s0.readReg64 .x24 = 4096#64) (hnew : s0.readReg64 .x22 = newBrk)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl s0.mem) :
    SepWP (rawPC25.rebase rawPl25.base (fun _ => none)) (rawPl25.base + 672#64) s0
      ((((ctx + 920#64) ↦₆₄ addr) ∗ stackFrame s0 64 ∗
        ((tp - 0xa4#64) ↦₃₂ errnoVal) ∗ (addr ↦ₛ bs) ∗ memMapped addr 4096) ∗
        ((ctx + 40#64) ↦₆₄ priorCount))
      (sepPost (fun sf => sf.readReg64 .x1 = ctx ∧ sf.readReg64 .x0 = 1#64 ∧
        sf.readReg64 .x20 = s0.readReg64 .x20 ∧
        sf.readReg64 .x21 = newBrk - 4096#64 ∧ sf.readReg64 .x22 = newBrk ∧
        sf.readReg64 .x24 = 4096#64 ∧ sf.sp = s0.sp ∧ sf.brk = s0.brk ∧
        sf.physMemAvail = s0.physMemAvail + 4096 ∧
        physPlusRw sf = physPlusRw s0 ∧ MallocngProcPreserved s0 sf ∧
        alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl sf.mem ∧
        (∀ a, sf.mem.perm a = some Perm.rw → s0.mem.perm a = some Perm.rw))
        ((((ctx + 40#64) ↦₆₄ 1#64) ∗ ((ctx + 920#64) ↦₆₄ newBrk)) ∗
          stackFrame s0 64 ∗ ((tp - 0xa4#64) ↦₃₂ errnoVal) ∗
          (addr ↦ₙ List.replicate 4096 0#8) ∗ memMapped addr 4096)) := by
  have hcall := raw_meta_guard_decommit s0 ctx addr newBrk tp errnoVal bs
    hbs hmin ha hfit hpc hrun hsp htp hctx hpage hnew hcl
  refine heapVecU8_seq_frame hcall ?_
  intro sm Q hpcm hrunm
    ⟨⟨hx20, hx21, hx22, hx24, hspm, hbrk, hphys, hpot, hproc, hclM, hsubset⟩, hQ⟩
  apply SepWP.weaken_pre (Entails.trans (sepConj_mono_left hQ) (by
    exact (show (((ctx + 920#64) ↦₆₄ addr) ∗ stackFrame s0 64 ∗
      ((tp - 0xa4#64) ↦₃₂ errnoVal) ∗ (addr ↦ₙ List.replicate 4096 0#8) ∗
      memMapped addr 4096) ∗ ((ctx + 40#64) ↦₆₄ priorCount) ⊢
      (((ctx + 40#64) ↦₆₄ priorCount) ∗ ((ctx + 920#64) ↦₆₄ addr)) ∗
        (stackFrame s0 64 ∗ ((tp - 0xa4#64) ↦₃₂ errnoVal) ∗
          (addr ↦ₙ List.replicate 4096 0#8) ∗ memMapped addr 4096) from by sep_frame)))
  have hctxM : sm.readReg64 .x20 + lo12Of (rawPl25.ρ "__malloc_context") = ctx := by
    rw [hx20]; exact hctxPage
  have hstore := raw_meta_brk_store_complete sm ctx priorCount addr newBrk
    hpcm hrunm hctxM hx24 hx22 hclM
  refine heapVecU8_seq_frame hstore ?_
  intro sf T hpcf hrunf
    ⟨⟨hx1F, hx0F, hx20F, hx21F, hx22F, hx24F, hspF, hbrkF, hpermF, hphysF,
      hpotF, hprocF, hclF⟩, hT⟩
  have hproc0 : MallocngProcPreserved s0 sf := by
    rcases hproc with ⟨hf, ht, hp, hb, ho, hs, ha⟩
    simpa only [MallocngProcPreserved, hf, ht, hp, hb, ho, hs, ha] using hprocF
  apply SepWP.done hpcf hrunf
  exact ⟨⟨hx1F, hx0F, hx20F.trans hx20, hx21F.trans hx21, hx22F, hx24F,
    hspF.trans hspm, hbrkF.trans hbrk, hphysF.trans hphys,
    hpotF.trans hpot, hproc0, hclF,
    fun a hr => hsubset a (by rwa [← hpermF])⟩, sepConj_mono_left hT⟩

/-- The actual result comparison is included before guard decommit and
successful context stores, with complete ownership and physical accounting. -/
theorem raw_meta_brk_initial_accepted_finish [RlpRawPlaced] (s0 : State)
    (ctx priorCount addr newBrk tp : BitVec 64) (errnoVal : BitVec 32)
    (bs : List (BitVec 8))
    (hbs : bs.length = 4096) (hmin : 65536 ≤ addr.toNat)
    (ha : 4096 ∣ addr.toNat) (hfit : addr.toNat + 4096 ≤ 2^48)
    (hpc : s0.pc = rawPl25.base + 468#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (htp : s0.tpidrEl0 = tp)
    (hctx : s0.readReg64 .x1 = ctx)
    (hctxPage : s0.readReg64 .x20 + lo12Of (rawPl25.ρ "__malloc_context") = ctx)
    (hpage : s0.readReg64 .x24 = 4096#64) (hnew : s0.readReg64 .x22 = newBrk)
    (hresult : s0.readReg64 .x0 = newBrk)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl s0.mem) :
    SepWP (rawPC25.rebase rawPl25.base (fun _ => none)) (rawPl25.base + 672#64) s0
      ((((ctx + 920#64) ↦₆₄ addr) ∗ stackFrame s0 64 ∗
        ((tp - 0xa4#64) ↦₃₂ errnoVal) ∗ (addr ↦ₛ bs) ∗ memMapped addr 4096) ∗
        ((ctx + 40#64) ↦₆₄ priorCount))
      (sepPost (fun sf => sf.readReg64 .x1 = ctx ∧ sf.readReg64 .x0 = 1#64 ∧
        sf.readReg64 .x20 = s0.readReg64 .x20 ∧
        sf.readReg64 .x21 = newBrk - 4096#64 ∧ sf.readReg64 .x22 = newBrk ∧
        sf.readReg64 .x24 = 4096#64 ∧ sf.sp = s0.sp ∧ sf.brk = s0.brk ∧
        sf.physMemAvail = s0.physMemAvail + 4096 ∧
        physPlusRw sf = physPlusRw s0 ∧ MallocngProcPreserved s0 sf ∧
        alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl sf.mem ∧
        (∀ a, sf.mem.perm a = some Perm.rw → s0.mem.perm a = some Perm.rw))
        ((((ctx + 40#64) ↦₆₄ 1#64) ∗ ((ctx + 920#64) ↦₆₄ newBrk)) ∗
          stackFrame s0 64 ∗ ((tp - 0xa4#64) ↦₃₂ errnoVal) ∗
          (addr ↦ₙ List.replicate 4096 0#8) ∗ memMapped addr 4096)) := by
  have hreq := raw_meta_brk_initial_accepted s0 hpc hrun (hnew.trans hresult.symm)
  rw [← emp_sepConj ((((ctx + 920#64) ↦₆₄ addr) ∗ stackFrame s0 64 ∗
    ((tp - 0xa4#64) ↦₃₂ errnoVal) ∗ (addr ↦ₛ bs) ∗ memMapped addr 4096) ∗
    ((ctx + 40#64) ↦₆₄ priorCount))]
  refine heapVecU8_seq_frame hreq ?_
  intro sm Q hpcm hrunm ⟨⟨hspm, hmem, hbrk, hphys, hregs, hproc⟩, hQ⟩
  apply SepWP.weaken_pre (sepConj_mono_left hQ)
  rw [emp_sepConj]
  have hspA : sm.spAligned = true := by simpa only [State.spAligned, hspm] using hsp
  have htpM : sm.tpidrEl0 = tp := hproc.2.2.1.trans htp
  have hctxM : sm.readReg64 .x20 + lo12Of (rawPl25.ρ "__malloc_context") = ctx := by
    rw [hregs .x20]; exact hctxPage
  have hc : alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl sm.mem := by rwa [hmem]
  have hcall := raw_meta_guard_finish sm ctx priorCount addr newBrk tp errnoVal bs
    hbs hmin ha hfit hpcm hrunm hspA htpM ((hregs .x1).trans hctx) hctxM
    ((hregs .x24).trans hpage) ((hregs .x22).trans hnew) hc
  have heq : physPlusRw sm = physPlusRw s0 := by simp only [physPlusRw, hmem, hphys]
  have hprocEq (sf : State) : MallocngProcPreserved sm sf = MallocngProcPreserved s0 sf := by
    rcases hproc with ⟨hf, ht, hp, hb, ho, hs, ha⟩
    simp only [MallocngProcPreserved, hf, ht, hp, hb, ho, hs, ha]
  simpa only [hspm, hbrk, hphys, hregs, hprocEq, heq, hmem, stackFrame] using hcall

end CaseStudies.AlloyRlp.Proofs.Raw
