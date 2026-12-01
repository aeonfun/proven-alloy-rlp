module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawMallocSmallPrefix

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

set_option maxHeartbeats 8000000
set_option Elab.async false

/-- The real72-byte saved-register frame plus the untouched8-byte word. -/
theorem raw_malloc_saved_regs (entry : State) :
    MallocImplSavedRegs entry (entry.sp - 80#64) =
      rawMallocSavedRegs (entry.sp - 80#64) entry ∗ memRegion (entry.sp - 8#64) 8 := by
  unfold MallocImplSavedRegs rawMallocSavedRegs
  rw [memRegion_eight]
  have he : entry.sp - 80#64 + 72#64 = entry.sp - 8#64 := by bv_arith
  rw [he]
  ac_rfl

/-- Resources after small malloc's actual prologue and lock test. -/
def rawMallocSmallStorage [RlpRawPlaced] (entry : State) (st : MallocngSt)
    (bud : MallocngBudget) (γ : GhostName) (tp : BitVec 64) : SepProp :=
  MallocImplSavedRegs entry (entry.sp - 80#64) ∗ stackFrameAt (entry.sp - 80#64) 624 ∗
  MallocngRoTablesA (rawAllocatorAddrs rawMpl) ∗
  MallocngCoreStInflightA 0 γ (rawAllocatorAddrs rawMpl) entry.brkStart entry.brk bud.liveCost bud.peakCost st ∗
  MallocngRuntime (rawAllocatorAddrs rawMpl) tp

/-- Actual original malloc entry through complete size-class computation
and lock test, for every small/medium request. All heap and stack resources,
original physical budget and exact frame pointer survive. -/
theorem raw_malloc_small_class [RlpRawPlaced] (s0 : State) (st : MallocngSt)
    (bud : MallocngBudget) (γ : GhostName) (tp req : BitVec 64)
    (hsmall : req.toNat ≤ 131051)
    (hx0 : s0.readReg64 .x0 = req)
    (hpc : s0.pc = rawPl27.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl s0.mem) :
    SepWP (rawPC27.rebase rawPl27.base (fun _ => none)) (rawPl27.base + 220#64) s0
      (MallocngCoreStInflightA 0 γ (rawAllocatorAddrs rawMpl)
        s0.brkStart s0.brk bud.liveCost bud.peakCost st ∗
        MallocngRuntime (rawAllocatorAddrs rawMpl) tp ∗ stackFrame s0 704 ∗
        MallocngRoTablesA (rawAllocatorAddrs rawMpl))
      (sepPost (fun sf => sf.sp = s0.sp - 80#64 ∧ sf.brk = s0.brk ∧ sf.mem.perm = s0.mem.perm ∧
        MallocngProcPreserved s0 sf ∧
        RawMallocEnframePreserved s0 sf (s0.sp - 80#64) s0.physMemAvail ∧
        sf.readReg64 .x19 = BitVec.ofNat 64 (sizeToClassUnits ((req.toNat + 3) / 16)) ∧
        sf.readReg64 .x20 = req ∧
        sf.readReg64 .x21 = BitVec.ofNat 64 (sizeToClassUnits ((req.toNat + 3) / 16)) ∧
        sf.readReg64 .x24 = pageOf (rawAllocatorAddrs rawMpl).lock ∧
        physPlusRw sf = physPlusRw s0 ∧
        HeapRwUpgrade s0.mem sf.mem [] ∧ alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl sf.mem)
        (rawMallocSmallStorage s0 st bud γ tp)) := by
  let core := MallocngCoreStInflightA 0 γ (rawAllocatorAddrs rawMpl)
    s0.brkStart s0.brk bud.liveCost bud.peakCost st
  let rt := MallocngRuntime (rawAllocatorAddrs rawMpl) tp
  let ro := MallocngRoTablesA (rawAllocatorAddrs rawMpl)
  refine SepWP.weaken_pre ?_ (heapVecU8_seq_frame
    (raw_malloc_small_prologue s0 req hsmall hx0 hpc hrun hsp hcl)
    (F := core ∗ rt ∗ memRegion (s0.sp - 704#64) 624 ∗ ro) ?_)
  · rw [show stackFrame s0 704 = memRegion (s0.sp - 704#64) 624 ∗ stackFrame s0 80 from
      memRegion_split_sub s0.sp 704 624 80]
    dsimp only [core, rt, ro]
    sep_entail
  intro sp Q hpcr hrunr ⟨⟨hspr, hfpr, h20r, h26r, h27r, h28r, hvr,
    hprocr, hbrkr, hpermr, hphysr, hpotr, hclr⟩, hQ⟩
  apply SepWP.weaken_pre (sepConj_mono_left hQ)
  let F := (rawMallocSavedRegs (s0.sp - 80#64) s0 ∗ memRegion (s0.sp - 8#64) 8) ∗
    core ∗ memRegion (s0.sp - 704#64) 624
  have hc := raw_malloc_sizeToClass_lock_step (s0 := s0) (s := sp) (F := F) (tp := tp) (req := req.toNat)
    (framePtr := s0.sp - 80#64) (phys := s0.physMemAvail) hsmall rfl hpcr hrunr hspr hprocr
    ⟨⟨h26r, h27r, h28r, hvr⟩, hfpr, hphysr⟩ (by simpa using h20r)
  have hc' := SepWP.mono_frozen
    (post' := fun sf Q => alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl sf.mem ∧
      (sf.sp = s0.sp - 80#64 ∧ sf.brk = sp.brk ∧ sf.mem.perm = sp.mem.perm ∧
        MallocngProcPreserved s0 sf ∧ RawMallocEnframePreserved s0 sf (s0.sp - 80#64) s0.physMemAvail ∧
        sf.readReg64 .x19 = BitVec.ofNat 64 (sizeToClassUnits ((req.toNat + 3) / 16)) ∧
        sf.readReg64 .x20 = req ∧
        sf.readReg64 .x21 = BitVec.ofNat 64 (sizeToClassUnits ((req.toNat + 3) / 16)) ∧
        sf.readReg64 .x24 = pageOf (rawAllocatorAddrs rawMpl).lock) ∧
      (Q ⊢ ro ∗ rt ∗ F))
    (Φ := alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl)
    (fun _ _ h hf => h.of_keepsFrozen hf) hclr hc
    (fun sf Q _ _ hc hp => by simpa [ro, rt] using And.intro hc hp)
  refine SepWP.weaken_pre ?_ (SepWP.mono hc' ?_)
  · dsimp only [F, core, rt, ro]
    sep_entail
  intro sf Qf _ _ ⟨hclF, ⟨hspF, hbrkF, hpF, hprocF, hcsF, h19F, h20F, h21F, h24F⟩, hQf⟩
  have hpermF := hpF.trans hpermr
  have hrw := rwBytes_congr (fun a => congrFun hpermF a)
  refine ⟨⟨hspF, hbrkF.trans hbrkr, hpermF, hprocF, hcsF, h19F, h20F, h21F, h24F,
    by simp only [physPlusRw, hcsF.2.2, hrw],
    heapRwUpgrade_of_perm _ _ [] (fun a => congrFun hpermF a), hclF⟩, Entails.trans hQf ?_⟩
  unfold rawMallocSmallStorage
  rw [raw_malloc_saved_regs]
  have hScratch : stackFrameAt (s0.sp - 80#64) 624 = memRegion (s0.sp - 704#64) 624 := by
    rw [stackFrameAt_eq_memRegion _ _ (by decide)]
    congr 1
    bv_arith
  rw [hScratch]
  dsimp only [F, core, rt, ro]
  sep_entail

end CaseStudies.AlloyRlp.Proofs.Raw
