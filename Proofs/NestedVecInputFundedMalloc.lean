module

public import CaseStudies.AlloyRlp.Proofs.NestedVecInputCopy
public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorFundedCall
public import CaseStudies.AlloyRlp.Proofs.HeapVecU8AllocatorGrow

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Actual funded child malloc, readonly copy and descriptor stores with exact successor resources. -/
theorem nestedInput_child_funded_malloc_store [RlpTierCHeapPlaced]
    (h : HeapContext) (n : TierCFundingProfile) (sInit : State) (γ : GhostName)
    (s0 : State) (values : List UInt8) (input record cursor tp brkStart : BitVec 64)
    (remaining : Nat) (b : MallocngBudget) (ivs : List (BitVec 64 × Nat))
    (hb : values.length < 2^64) (hreq : values.length ≤ tierCFundingMaxRequest n)
    (hpos : 0 < remaining) (hrem : remaining < 2^64)
    (hpc : s0.pc = nestedMpl.base 22) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hx0 : s0.readReg64 .x0 = BitVec.ofNat 64 values.length)
    (hx23 : s0.readReg64 .x23 = BitVec.ofNat 64 values.length)
    (hx25 : s0.readReg64 .x25 = input)
    (hx26 : s0.readReg64 .x26 = BitVec.ofNat 64 remaining)
    (hx27 : s0.readReg64 .x27 = record + 16#64)
    (hx28 : s0.readReg64 .x28 = cursor)
    (hlr : s0.readReg64 .lr = nestedPl9.base + 164#64)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem)
    (hf : TierCFundingResourcesFit h n sInit)
    (hcost : b.peakCost ≤ tierCFundingPeakCost h n) (hcount : b.peakCount ≤ tierCFundingPeakCount h n)
    (hconserve : physPlusRw s0 = physPlusRw sInit)
    (hcover : HeapRwCover sInit.mem s0.mem ivs)
    (hmapped : ∀ a, (s0.mem.perm a).mapped = true → MallocngInIntervals (h.staticIvs ++ ivs) a) :
    let A := mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
    SepWP (nestedPC9.rebase nestedPl9.base (fun _ => none))
      (nestedPl9.base + (if remaining = 1 then 232#64 else 136#64)) s0
      ((MallocngEnv mallocngIface γ A tp brkStart b ivs s0 ∗ stackFrameAt s0.sp mallocngStackBytes) ∗
        inputBytes input values ∗ memRegion record 24)
      (fun sf Q => sf.readReg64 .x26 = BitVec.ofNat 64 (remaining - 1) ∧
        sf.readReg64 .x27 = record + 40#64 ∧ sf.readReg64 .x28 = cursor + 16#64 ∧
        nestedInputLoopStable s0 sf ∧
        physPlusRw sf = physPlusRw sInit ∧ tierCFundingStepReserve h n ≤ sf.physMemAvail ∧
        ∃ roots : List (BitVec 64 × Nat), HeapRwCover sInit.mem sf.mem roots ∧
          (∀ a, (sf.mem.perm a).mapped = true → MallocngInIntervals (h.staticIvs ++ roots) a) ∧
          MallocngNoOrphanMappings ivs roots s0.mem sf.mem ∧
        ∃ data : BitVec 64, data ≠ 0#64 ∧ 16 ∣ data.toNat ∧ data.toNat + values.length < 2^64 ∧
          (Q ⊢ mallocngIface.Block γ data values.length ∗ pointsToBytes data (values.map UInt8.toBitVec) ∗
            inputBytes input values ∗ (record ↦₆₄ BitVec.ofNat 64 values.length) ∗
            ((record + 8#64) ↦₆₄ data) ∗ ((record + 16#64) ↦₆₄ BitVec.ofNat 64 values.length) ∗
            MallocngEnv mallocngIface γ A tp brkStart (mallocngAllocBudget true values.length b) roots sf ∗
            stackFrameAt s0.sp mallocngStackBytes))
      (fun _ => ⌜False⌝) := by
  dsimp only
  have hreqNat : (BitVec.ofNat 64 values.length).toNat = values.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb]
  have hcall := tierCAllocator_malloc_funded_call
    (nestedPC9.rebase nestedPl9.base (fun _ => none))
    (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _) rfl
    h n sInit s0 γ tp brkStart b ivs values.length hreq (by rw [hx0]; exact hreqNat)
    hpc hrun hsp hcl hf hcost hcount hconserve hcover hmapped
  rw [hlr] at hcall
  apply MultiPlacedLib.seq_codeLoaded (mid := nestedPl9.base + 164#64) hcl
  refine heapVecU8_seq_frame hcall ?_
  intro sm Q hpcm hrunm hm
  rcases hm with ⟨roots, hspm, hcsm, hprocm, hconm, hresm, hcovm, hmapm, hQ⟩
  apply SepWP.weaken_pre (sepConj_mono_left hQ)
  simp only [sepConj_assoc]
  apply SepWP.pure_elim
  rintro ⟨⟨hdata, halign, hwrap48, _⟩, hno⟩
  have hwrap : (sm.readReg64 .x0).toNat + values.length < 2^64 := by omega
  apply SepWP.done hpcm hrunm
  intro hclm
  have h23m : sm.readReg64 .x23 = BitVec.ofNat 64 values.length := by
    unfold CalleeSavedPreserved at hcsm; simp_all
  have h25m : sm.readReg64 .x25 = input := by
    unfold CalleeSavedPreserved at hcsm; simp_all
  have h26m : sm.readReg64 .x26 = BitVec.ofNat 64 remaining := by
    unfold CalleeSavedPreserved at hcsm; simp_all
  have h27m : sm.readReg64 .x27 = record + 16#64 := by
    unfold CalleeSavedPreserved at hcsm; simp_all
  have h28m : sm.readReg64 .x28 = cursor := by
    unfold CalleeSavedPreserved at hcsm; simp_all
  have htail := nestedInput_copy_store sm values input (sm.readReg64 .x0) record cursor remaining
    hb hdata hpos hrem hpcm hrunm (by simpa only [State.spAligned, hspm] using hsp)
    rfl h23m h25m h26m h27m h28m hclm
  refine SepWP.mono (SepWP.weaken_pre (by sep_entail) (SepWP.frame_sepPost htail
    (F := mallocngIface.Block γ (sm.readReg64 .x0) values.length ∗
      MallocngEnv mallocngIface γ (mallocngAddrsOfPlacement
        (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))) tp brkStart
        (mallocngAllocBudget true values.length b) roots sm ∗
      stackFrameAt s0.sp mallocngStackBytes))) ?_ (by wp_close_oom_default)
  intro sf R hpcf hrunf hf
  rcases hf with ⟨⟨hvm, h26f, h27f, h28f, hstablef⟩, hR⟩
  have hprocf : MallocngProcPreserved sm sf := hstablef.2.2.2.2.2.2.2
  have hstable : nestedInputLoopStable s0 sf := by
    unfold nestedInputLoopStable CalleeSavedPreserved MallocngProcPreserved at *
    simp_all
  refine ⟨h26f, h27f, h28f, hstable,
    (by unfold physPlusRw; rw [hvm.2.2.2.2.1, rwBytes_congr (congrFun hvm.2.1)]; exact hconm),
    (by
      have hr : tierCFundingStepReserve h n ≤ sm.physMemAvail := hresm
      simpa only [hvm.2.2.2.2.1] using hr), roots,
    heapRwCover_of_perm _ _ _ roots hcovm (congrFun hvm.2.1),
    (by simpa only [hvm.2.1] using hmapm),
    (by simpa only [MallocngNoOrphanMappings, hvm.2.1] using hno),
    sm.readReg64 .x0, hdata, halign, hwrap, Entails.trans hR ?_⟩
  rw [← heapVecU8_env_prefix mallocngIface γ tierCEnframeStoreAddrs tp brkStart
    (mallocngAllocBudget true values.length b) roots sm sf hprocf hvm.2.2.1]
  sep_entail

end CaseStudies.AlloyRlp.Proofs
