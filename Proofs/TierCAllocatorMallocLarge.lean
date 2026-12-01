module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorMallocLargeEntry

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 2000000
set_option Elab.async false

/-- The large-request path from the real original malloc entry through full
RET. Prologue and all allocator/non-allocator blocks are actual code. The
original reviewed allowance funds raw mapping and every metadata path; no
independent saved frame, allocation success or allocator premise is supplied. -/
theorem tierCAllocatorVm_malloc_large [RlpTierCHeapPlaced]
    (h : HeapContext) (n : TierCFundingProfile) (sInit s0 : State)
    (γ : GhostName) (tp brkStart : BitVec 64)
    (b : MallocngBudget) (ivs : List (BitVec 64 × Nat)) (st : MallocngSt)
    (req : Nat)
    (hgt : 131051 < req) (hreq : req ≤ tierCFundingMaxRequest n)
    (hx0 : (s0.readReg64 .x0).toNat = req)
    (hw : MallocngWFInflight 0 (nestedMpl.base 20) brkStart s0.brk b.liveCost b.peakCost st)
    (hi : MallocngCountIvsWF b ivs st)
    (htp : s0.tpidrEl0 = tp) (hbrkS : s0.brkStart = brkStart)
    (hpc : s0.pc = tierCMallocEntryPl27.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem)
    (hf : TierCFundingResourcesFit h n sInit)
    (hcost : b.peakCost ≤ tierCFundingPeakCost h n) (hcount : b.peakCount ≤ tierCFundingPeakCount h n)
    (hsum : (ivs.map Prod.snd).sum ≤ tierCFundingFootprint h n)
    (hconserve : physPlusRw s0 = physPlusRw sInit)
    (hcover : HeapRwCover sInit.mem s0.mem ivs)
    (hmapped : ∀ a, (s0.mem.perm a).mapped = true → MallocngInIntervals (h.staticIvs ++ ivs) a) :
    let A := tierCEnframeStoreAddrs
    SepWP (tierCMallocEntryPC27.rebase tierCMallocEntryPl27.base (fun _ => none))
      (s0.readReg64 .lr) s0
      (stackFrame s0 704 ∗ MallocngRoTablesA A ∗
        MallocngCoreStInflightA 0 γ A brkStart s0.brk b.liveCost b.peakCost st ∗ MallocngRuntime A tp)
      (fun sf Q => sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧
        MallocngProcPreserved s0 sf ∧ physPlusRw sf = physPlusRw sInit ∧
        HeapRwUpgrade s0.mem sf.mem ivs ∧ tierCFundingStepReserve h n ≤ sf.physMemAvail ∧
        (Q ⊢ tierCAllocatorMallocSuccessBody γ tp brkStart b ivs req s0 sf)) := by
  dsimp only
  let A := tierCEnframeStoreAddrs
  have he := tierCAllocatorVm_malloc_large_entry s0 req hgt (Nat.le_trans hreq hf.1) hx0 hpc hrun hsp
  apply MultiPlacedLib.seq_codeLoaded (mid := tierCMallocEntryPl27.base + 480#64) hcl
  refine heapVecU8_seq_frame he
    (F := MallocngRoTablesA A ∗
      MallocngCoreStInflightA 0 γ A brkStart s0.brk b.liveCost b.peakCost st ∗ MallocngRuntime A tp) ?_
  intro sm Q hpcm hrunm ⟨hspm, hbrkm, hpermm, hphysm, hprocm, hcsm, h20m, hem⟩
  apply SepWP.done hpcm hrunm
  intro hclm
  apply SepWP.weaken_pre (sepConj_mono_left hem)
  have hwm : MallocngWFInflight 0 (nestedMpl.base 20) brkStart sm.brk b.liveCost b.peakCost st := hbrkm ▸ hw
  have hspm' : sm.spAligned = true := by
    simp only [State.spAligned, hspm]
    exact sp_sub_80_aligned (by simpa only [State.spAligned, beq_iff_eq] using hsp)
  have hconsm : physPlusRw sm = physPlusRw sInit := by
    unfold physPlusRw at hconserve ⊢
    rw [hphysm, rwBytes_congr (congrFun hpermm)]
    exact hconserve
  have hcoverm : HeapRwCover sInit.mem sm.mem ivs := by
    intro a ha
    exact hcover a (by rw [← hpermm]; exact ha)
  have hmapm : ∀ a, (sm.mem.perm a).mapped = true → MallocngInIntervals (h.staticIvs ++ ivs) a := by
    intro a ha
    exact hmapped a (by rw [← hpermm]; exact ha)
  have hcall := tierCAllocatorVm_malloc_large_complete h n sInit s0 sm γ tp brkStart b ivs st req
    hgt hreq h20m hwm hi htp hbrkS hspm hsp hprocm hcsm hpermm hpcm hrunm hspm' hclm
    hf hcost hcount hsum hconsm hcoverm hmapm
  refine SepWP.weaken_pre (by rw [hbrkm]; sep_entail) (SepWP.mono hcall ?_ (by wp_close_oom_default))
  intro sf Qf _ _ ⟨hspf, hcsf, hprocf, hconsf, hup, hstep, hef⟩
  refine ⟨hspf, hcsf, hprocf, hconsf, ?_, hstep, hef⟩
  intro a hm hrw
  rcases hup a (by rw [hpermm]; exact hm) hrw with h | hi
  · exact Or.inl (by rw [← hpermm]; exact h)
  · exact Or.inr hi

end CaseStudies.AlloyRlp.Proofs
