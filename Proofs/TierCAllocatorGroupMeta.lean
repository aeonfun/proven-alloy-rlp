module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorGroupPrepare

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 2000000
set_option Elab.async false

/-- Saved words and immutable table returned by the actual group prefix. -/
def tierCAllocatorGroupPreparedFrame [RlpTierCHeapPlaced] (s0 : State) : SepProp :=
  ((s0.sp + 16#64) ↦₆₄ s0.readReg64 .x19) ∗ ((s0.sp + 24#64) ↦₆₄ s0.readReg64 .x20) ∗
  ((s0.sp + 80#64) ↦₆₄ s0.readReg64 .x27) ∗ ((s0.sp + 88#64) ↦₆₄ s0.readReg64 .x28) ∗
  (tierCEnframeStoreAddrs.sizeClasses ↦ᵣ sizeClassBytes)

/-- Exact prepared stack/process/vector/request/table state retained for
joining the real metadata/count prefix with the enclosing allocator. -/
def TierCAllocatorGroupPreparedState [RlpTierCHeapPlaced] (s0 prepared : State) : Prop :=
  prepared.sp = s0.sp ∧ MallocngProcPreserved s0 prepared ∧
  calleeSavedVRegs prepared = calleeSavedVRegs s0 ∧
  prepared.readReg64 .x25 = s0.readReg64 .x25 ∧
  prepared.readReg64 .x26 = pageOf tierCEnframeStoreAddrs.sizeClasses ∧
  prepared.mem.perm = s0.mem.perm

/-- The actual group prefix and metadata call, including every original
metadata path and full metadata RET. Original reviewed resources fund the
call. The whole concrete successor/current cover, scratch, saved words and
actual class/stride registers are retained without an allocator premise. -/
theorem tierCAllocatorVm_group_prepare_meta [RlpTierCHeapPlaced]
    (h : HeapContext) (n : TierCFundingProfile) (sInit s0 : State)
    (inflight : Nat) (γ : GhostName) (brkStart : BitVec 64)
    (b : MallocngBudget) (ivs : List (BitVec 64 × Nat)) (st : MallocngSt) (errno : BitVec 32)
    (sc : Nat) (u19 u20 u27 u28 : BitVec 64)
    (hsc : sc < 48) (h23 : s0.readReg64 .x23 = BitVec.ofNat 64 sc)
    (hw : MallocngWFInflight inflight (nestedMpl.base 20) brkStart s0.brk b.liveCost b.peakCost st)
    (hi : MallocngCountIvsWF b ivs st) (hinflight : inflight ≤ 7)
    (hbrkStart : s0.brkStart = brkStart)
    (hpc : s0.pc = tierCGroupPrepPl26.base + 632#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem)
    (hf : TierCFundingResourcesFit h n sInit)
    (hcost : b.peakCost ≤ tierCFundingPeakCost h n) (hcount : b.peakCount ≤ tierCFundingPeakCount h n)
    (hsum : (ivs.map Prod.snd).sum ≤ tierCFundingFootprint h n)
    (hconserve : physPlusRw s0 = physPlusRw sInit)
    (hcover : HeapRwCover sInit.mem s0.mem ivs)
    (hmapped : ∀ a, (s0.mem.perm a).mapped = true → MallocngInIntervals (h.staticIvs ++ ivs) a) :
    let A := tierCEnframeStoreAddrs
    SepWP (tierCGroupPrepPC26.rebase tierCGroupPrepPl26.base (fun _ => none))
      (tierCGroupPrepPl26.base + 664#64) s0
      ((((s0.sp + 16#64) ↦₆₄ u19) ∗ ((s0.sp + 24#64) ↦₆₄ u20) ∗
        ((s0.sp + 80#64) ↦₆₄ u27) ∗ ((s0.sp + 88#64) ↦₆₄ u28) ∗
        (A.sizeClasses ↦ᵣ sizeClassBytes)) ∗
       (stackFrame s0 144 ∗ MallocngCoreStInflightA inflight γ A brkStart s0.brk b.liveCost b.peakCost st ∗
        ((nestedMpl.ρ "__libc" + 48#64) ↦₆₄ 4096#64) ∗ ((s0.tpidrEl0 - 0xa4#64) ↦₃₂ errno)))
      (fun sf Q => ∃ (prepared : State) (ivsf : List (BitVec 64 × Nat)) (Qmeta : SepProp),
        prepared.sp = s0.sp ∧ prepared.mem.perm = s0.mem.perm ∧
        MallocngProcPreserved s0 prepared ∧
        prepared.readReg64 .x19 = s0.readReg64 .x19 ∧ prepared.readReg64 .x20 = s0.readReg64 .x20 ∧
        prepared.readReg64 .x21 = s0.readReg64 .x21 ∧ prepared.readReg64 .x22 = s0.readReg64 .x22 ∧
        prepared.readReg64 .x23 = BitVec.ofNat 64 sc ∧ prepared.readReg64 .x25 = s0.readReg64 .x25 ∧
        prepared.readReg64 .x28 = s0.readReg64 .x28 ∧
        prepared.readReg64 .x24 = BitVec.ofNat 64 (slotStride sc) ∧
        prepared.readReg64 .x27 = BitVec.ofNat 64 (slotStride sc) ∧
        prepared.readReg64 .x26 = pageOf A.sizeClasses ∧
        calleeSavedVRegs prepared = calleeSavedVRegs s0 ∧
        tierCAllocatorMetaInitializedPost
          ((prepared.writeReg64 .lr (tierCMallocMetaPl26.base + 664#64)).setPC tierCMetaExhaustedPl25.base)
          inflight γ brkStart b ivs st errno ivsf sf Qmeta ∧
        physPlusRw sf = physPlusRw sInit ∧ HeapRwCover sInit.mem sf.mem ivsf ∧
        (∀ a, (sf.mem.perm a).mapped = true → MallocngInIntervals (h.staticIvs ++ ivsf) a) ∧
        tierCFundingStepReserve h n ≤ sf.physMemAvail ∧
        (Q ⊢ Qmeta ∗ tierCAllocatorGroupPreparedFrame s0)) := by
  dsimp only
  have hp := tierCAllocatorVm_group_prepare s0 sc u19 u20 u27 u28 hsc h23 hpc hrun hsp
  apply MultiPlacedLib.seq_codeLoaded (mid := tierCGroupPrepPl26.base + 660#64) hcl
  refine heapVecU8_seq_frame hp
    (F := stackFrame s0 144 ∗ MallocngCoreStInflightA inflight γ tierCEnframeStoreAddrs brkStart s0.brk b.liveCost b.peakCost st ∗
      ((nestedMpl.ρ "__libc" + 48#64) ↦₆₄ 4096#64) ∗ ((s0.tpidrEl0 - 0xa4#64) ↦₃₂ errno)) ?_
  intro sm Q hpcm hrunm ⟨⟨hspm, hbrkm, hpermm, hphysm, hprocm,
    h19m, h20m, h21m, h22m, h23m, h25m, h28m, _hlrm, h24m, h27m, h26m, hvrm⟩, hem⟩
  apply SepWP.weaken_pre (sepConj_mono_left hem)
  apply SepWP.done hpcm hrunm
  intro hclm
  have hwm : MallocngWFInflight inflight (nestedMpl.base 20) brkStart sm.brk b.liveCost b.peakCost st := hbrkm.symm ▸ hw
  have hbrkSm : sm.brkStart = brkStart := hprocm.2.2.2.1.trans hbrkStart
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
  have hcall := tierCAllocatorVm_group_meta_call h n sInit sm inflight γ brkStart b ivs st errno
    hwm hi hinflight hbrkSm hpcm hrunm (by simpa only [State.spAligned, hspm] using hsp)
    hclm hf hcost hcount hsum hconsm hcoverm hmapm
  have hcall' := SepWP.of_sameHooks
    (P := tierCGroupPrepPC26.rebase tierCGroupPrepPl26.base (fun _ => none))
    (Q := tierCMallocMetaPC26.rebase tierCMallocMetaPl26.base (fun _ => none))
    (by intro pc; simp only [tierCGroupPrepPC26, tierCMallocMetaPC26, PlacedLib.externAt?_program_rebase_none]) rfl
    ((hclm 26 (by decide)).of_base_code rfl rfl) hcall
  refine SepWP.weaken_pre ?_ (heapVecU8_seq_frame hcall' (F := tierCAllocatorGroupPreparedFrame s0) ?_)
  · simp only [stackFrame, hspm, hbrkm, hprocm.2.2.1, tierCAllocatorGroupPreparedFrame]
    sep_entail
  · intro sf Qf hpcf hrunf ⟨ivsf, hpost, hconsf, hcovf, hmapf, hstep⟩
    apply SepWP.done hpcf hrunf
    exact ⟨sm, ivsf, Qf, hspm, hpermm, hprocm, h19m, h20m, h21m, h22m, h23m.trans h23,
      h25m, h28m, h24m, h27m, h26m, hvrm, hpost, hconsf, hcovf, hmapf, hstep, Entails.refl _⟩

end CaseStudies.AlloyRlp.Proofs
