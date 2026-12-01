module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorMallocLargePrepare
public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorMallocLargeInit

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 2000000
set_option Elab.async false

/-- Full actual mapping/sequence/metadata execution. The reached preparation
state retains exact map permissions for later group absorption; the metadata
result retains its whole concrete successor and every caller resource. -/
def tierCAllocatorMallocLargeMetaPost [RlpTierCHeapPlaced]
    (h : HeapContext) (n : TierCFundingProfile) (sInit s0 : State)
    (inflight : Nat) (γ : GhostName) (brkStart : BitVec 64)
    (b : MallocngBudget) (ivs : List (BitVec 64 × Nat)) (st : MallocngSt)
    (req : Nat) (errno : BitVec 32) (sf : State) (Q : SepProp) : Prop :=
  let len := pageAlignUp (req + 20)
  ∃ (prepared : State) (mb : BitVec 64) (ivsf pending : List (BitVec 64 × Nat)) (Qmeta : SepProp),
    prepared.sp = s0.sp ∧ MallocngProcPreserved s0 prepared ∧ prepared.brk = s0.brk ∧
    MallocImplUntouchedCS s0 prepared ∧ prepared.readReg64 .x19 = mb ∧
    prepared.readReg64 .x20 = BitVec.ofNat 64 req ∧
    prepared.readReg64 .x24 = pageOf (nestedMpl.ρ "__malloc_lock") ∧
    prepared.readReg64 .x25 = pageOf (nestedMpl.ρ "__malloc_context") ∧
    mb ≠ 0#64 ∧ mb ≠ BitVec.allOnes 64 ∧ 4096 ∣ mb.toNat ∧ mb.toNat + len ≤ 2^48 ∧
    prepared.mem.perm = (s0.mem.mapZero mb len).perm ∧
    tierCAllocatorMetaInitializedPost
      ((prepared.writeReg64 .lr (tierCMallocMetaPl27.base + 580#64)).setPC tierCMetaExhaustedPl25.base)
      inflight γ brkStart b ivs (tierCAllocatorAfterSeq st) errno ivsf sf Qmeta ∧
    pending.length ≤ 1 ∧ (pending.map Prod.snd).sum ≤ len ∧
    physPlusRw sf = physPlusRw sInit ∧ HeapRwCover sInit.mem sf.mem (ivsf ++ pending) ∧
    (∀ a, (sf.mem.perm a).mapped = true →
      MallocngInIntervals (h.staticIvs ++ (ivsf ++ pending)) a) ∧
    tierCFundingStepReserve h n ≤ sf.physMemAvail ∧
    (Q ⊢ Qmeta ∗ (mb ↦ₛ List.replicate len 0#8) ∗ memMapped mb len ∗
      ((nestedMpl.ρ "__libc" + 3#64) ↦₈ 0#8))

/-- Original large branch through the actual metadata BL and complete RET.
All local syscall obligations follow from the unchanged reviewed resources;
the raw pending mapping is framed, never assumed to be an allocator root. -/
theorem tierCAllocatorVm_malloc_large_meta [RlpTierCHeapPlaced]
    (h : HeapContext) (n : TierCFundingProfile) (sInit s0 : State)
    (inflight : Nat) (γ : GhostName) (brkStart : BitVec 64)
    (b : MallocngBudget) (ivs : List (BitVec 64 × Nat)) (st : MallocngSt)
    (req : Nat) (errno : BitVec 32)
    (hreq : req ≤ tierCFundingMaxRequest n) (hx20 : (s0.readReg64 .x20).toNat = req)
    (hw : MallocngWFInflight inflight (nestedMpl.base 20) brkStart s0.brk b.liveCost b.peakCost st)
    (hi : MallocngCountIvsWF b ivs st) (hinflight : inflight ≤ 7)
    (hbrkStart : s0.brkStart = brkStart)
    (hpc : s0.pc = tierCLargePl27.base + 480#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem)
    (hf : TierCFundingResourcesFit h n sInit)
    (hcost : b.peakCost ≤ tierCFundingPeakCost h n) (hcount : b.peakCount ≤ tierCFundingPeakCount h n)
    (hsum : (ivs.map Prod.snd).sum ≤ tierCFundingFootprint h n)
    (hconserve : physPlusRw s0 = physPlusRw sInit)
    (hcover : HeapRwCover sInit.mem s0.mem ivs)
    (hmapped : ∀ a, (s0.mem.perm a).mapped = true → MallocngInIntervals (h.staticIvs ++ ivs) a) :
    let A := mallocngAddrsOfPlacement
      (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
    SepWP (tierCLargePC27.rebase tierCLargePl27.base (fun _ => none))
      (tierCLargePl27.base + 580#64) s0
      (stackFrame s0 144 ∗ ((s0.tpidrEl0 - 0xa4#64) ↦₃₂ errno) ∗
        MallocngCoreStInflightA inflight γ A brkStart s0.brk b.liveCost b.peakCost st ∗
        ((nestedMpl.ρ "__libc" + 3#64) ↦₈ 0#8) ∗
        ((nestedMpl.ρ "__libc" + 48#64) ↦₆₄ 4096#64))
      (tierCAllocatorMallocLargeMetaPost h n sInit s0 inflight γ brkStart b ivs st req errno) := by
  dsimp only
  have hprep := tierCAllocatorVm_malloc_large_prepare h n sInit s0 inflight γ brkStart
    b ivs st req errno hreq hx20 hw hi hpc hrun hsp hcl hf hcost hcount hsum hconserve hcover hmapped
  apply MultiPlacedLib.seq_codeLoaded (mid := tierCLargePl27.base + 576#64) hcl
  refine SepWP.seq hprep ?_
  intro sm Q hpcm hrunm hp
  apply SepWP.done hpcm hrunm
  intro hclm
  rcases hp with ⟨mb, hspm, hprocm, hbrkm, hcsm, h19, h20, h24, h25,
    hne, hneg, hal, hfit, _hdisj, hdelta, hperm, _hphys, hcons, hup, _hr, _hl, he⟩
  apply SepWP.weaken_pre he
  have hwm := tierCAllocatorAfterSeq_wf hw
  rw [← hbrkm] at hwm
  have hspm' : sm.spAligned = true := by simpa only [State.spAligned, hspm] using hsp
  have hbrkS : sm.brkStart = brkStart := hprocm.2.2.2.1.trans hbrkStart
  have hcall := tierCAllocatorVm_malloc_meta_pending_call h n sInit s0 sm inflight γ brkStart
    b ivs (tierCAllocatorAfterSeq st) errno hwm (tierCAllocatorAfterSeq_count hi) hinflight hbrkS
    hpcm hrunm hspm' hclm hf hcost hcount hsum 1 (pageAlignUp (req + 20)) hcons hcover hmapped
    hup hdelta (by decide) (tierCAllocatorMallocLarge_map_bound h n req hreq)
  have hcall' := SepWP.of_sameHooks
    (P := tierCLargePC27.rebase tierCLargePl27.base (fun _ => none))
    (Q := tierCMallocMetaPC27.rebase tierCMallocMetaPl27.base (fun _ => none))
    (by intro pc; simp only [tierCLargePC27, tierCMallocMetaPC27,
      PlacedLib.externAt?_program_rebase_none]) rfl
    ((hclm 27 (by decide)).of_base_code rfl rfl) hcall
  refine SepWP.weaken_pre ?_ (heapVecU8_seq_frame hcall'
    (F := (mb ↦ₛ List.replicate (pageAlignUp (req + 20)) 0#8) ∗
      memMapped mb (pageAlignUp (req + 20)) ∗ ((nestedMpl.ρ "__libc" + 3#64) ↦₈ 0#8)) ?_)
  · simp only [stackFrame, hspm, hprocm.2.2.1]
    sep_entail
  · intro sf Qf hpcf hrunf ⟨ivsf, pending, hpost, hplen, hpsum, hconsf, hcovf, hmapf, hstep⟩
    apply SepWP.done hpcf hrunf
    exact ⟨sm, mb, ivsf, pending, Qf, hspm, hprocm, hbrkm, hcsm, h19, h20, h24, h25,
      hne, hneg, hal, hfit, hperm, hpost, hplen, hpsum, hconsf, hcovf, hmapf, hstep, Entails.refl _⟩

end CaseStudies.AlloyRlp.Proofs
