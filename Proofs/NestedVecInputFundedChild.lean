module

public import CaseStudies.AlloyRlp.Proofs.NestedVecInputFundedMalloc
public import CaseStudies.AlloyRlp.Proofs.HeapVecU8GrowingLoop

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Complete nonempty child iteration with actual funded malloc and exact resources. -/
theorem nestedInput_funded_child [RlpTierCHeapPlaced]
    (h : HeapContext) (n : TierCFundingProfile) (sInit : State) (γ : GhostName)
    (s0 : State) (values : List UInt8) (input borrowed record tp brkStart : BitVec 64)
    (remaining : Nat) (b : MallocngBudget) (ivs : List (BitVec 64 × Nat))
    (hne : values ≠ []) (hb : values.length < 2^63)
    (hreq : values.length ≤ tierCFundingMaxRequest n)
    (hpos : 0 < remaining) (hrem : remaining < 2^64)
    (hpc : s0.pc = nestedPl9.base + 136#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hx26 : s0.readReg64 .x26 = BitVec.ofNat 64 remaining)
    (hx27 : s0.readReg64 .x27 = record + 16#64)
    (hx28 : s0.readReg64 .x28 = borrowed + 8#64)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem)
    (hf : TierCFundingResourcesFit h n sInit)
    (hcost : b.peakCost ≤ tierCFundingPeakCost h n) (hcount : b.peakCount ≤ tierCFundingPeakCount h n)
    (hconserve : physPlusRw s0 = physPlusRw sInit)
    (hcover : HeapRwCover sInit.mem s0.mem ivs)
    (hmapped : ∀ a, (s0.mem.perm a).mapped = true → MallocngInIntervals (h.staticIvs ++ ivs) a) :
    let A := mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
    let source := pointsTo64RO borrowed input ∗
      pointsTo64RO (borrowed + 8#64) (BitVec.ofNat 64 values.length)
    SepWP (nestedPC9.rebase nestedPl9.base (fun _ => none))
      (nestedPl9.base + (if remaining = 1 then 232#64 else 136#64)) s0
      (source ∗ inputBytes input values ∗ memRegion record 24 ∗
        MallocngEnv mallocngIface γ A tp brkStart b ivs s0 ∗ stackFrameAt s0.sp mallocngStackBytes)
      (fun sf Q => sf.readReg64 .x26 = BitVec.ofNat 64 (remaining - 1) ∧
        sf.readReg64 .x27 = record + 40#64 ∧ sf.readReg64 .x28 = borrowed + 24#64 ∧
        nestedInputLoopStable s0 sf ∧
        physPlusRw sf = physPlusRw sInit ∧
        ∃ roots : List (BitVec 64 × Nat), HeapRwCover sInit.mem sf.mem roots ∧
          (∀ a, (sf.mem.perm a).mapped = true → MallocngInIntervals (h.staticIvs ++ roots) a) ∧
          MallocngNoOrphanMappings ivs roots s0.mem sf.mem ∧
        ∃ data : BitVec 64, data ≠ 0#64 ∧ 16 ∣ data.toNat ∧ data.toNat + values.length < 2^64 ∧
          (Q ⊢ source ∗ mallocngIface.Block γ data values.length ∗ pointsToBytes data (values.map UInt8.toBitVec) ∗
            inputBytes input values ∗ (record ↦₆₄ BitVec.ofNat 64 values.length) ∗
            ((record + 8#64) ↦₆₄ data) ∗ ((record + 16#64) ↦₆₄ BitVec.ofNat 64 values.length) ∗
            MallocngEnv mallocngIface γ A tp brkStart (mallocngAllocBudget true values.length b) roots sf ∗
            stackFrameAt s0.sp mallocngStackBytes))
      (fun _ => ⌜False⌝) := by
  dsimp only
  have hlen := List.length_pos_iff.mpr hne
  have hpref := SepWP.lift_noSyscalls
    (prog := nestedPC9.rebase nestedPl9.base (fun _ => none))
    (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _)
    (pure_nestedInput_child_enter s0 borrowed input values.length hlen hb hpc hrun hsp hx28 hcl)
  have hpref' : SepWP _ _ _ _
      (sepPost (fun sm => Steps (nestedPC9.rebase nestedPl9.base (fun _ => none)) s0 sm ∧
        ProofLib.NonSyscallPreserved s0 sm ∧
        sm.readReg64 .x0 = BitVec.ofNat 64 values.length ∧
        sm.readReg64 .lr = nestedPl9.base + 164#64 ∧
        sm.readReg64 .x23 = BitVec.ofNat 64 values.length ∧ sm.readReg64 .x25 = input ∧
        sm.readReg64 .x26 = s0.readReg64 .x26 ∧
        sm.readReg64 .x27 = s0.readReg64 .x27 ∧ sm.readReg64 .x28 = borrowed + 8#64 ∧
        nestedInputLoopStable s0 sm)
        (pointsTo64RO borrowed input ∗ pointsTo64RO (borrowed + 8#64) (BitVec.ofNat 64 values.length)))
      (fun _ => ⌜False⌝) :=
    SepWP.mono (heapVecU8_with_steps hpref) (fun _ _ _ _ hp => ⟨⟨hp.1, hp.2.1, hp.2.2.1⟩, hp.2.2.2⟩) (by wp_close_oom_default)
  apply MultiPlacedLib.seq_codeLoaded (mid := nestedMpl.base 22) hcl
  refine SepWP.bind_sepPost hpref'
    (F := inputBytes input values ∗ memRegion record 24 ∗
      MallocngEnv mallocngIface γ (mallocngAddrsOfPlacement
        (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))) tp brkStart b ivs s0 ∗
      stackFrameAt s0.sp mallocngStackBytes) (by sep_entail) ?_
  intro sm hpcm hrunm hm
  rcases hm with ⟨hsteps, hvm, h0m, hlrm, h23m, h25m, h26m, h27m, h28m, hstablem⟩
  have hprocm : MallocngProcPreserved s0 sm := hstablem.2.2.2.2.2.2.2
  apply SepWP.done hpcm hrunm
  intro hclm
  have htail := nestedInput_child_funded_malloc_store h n sInit γ sm values input record (borrowed + 8#64)
    tp brkStart remaining b ivs (by omega) hreq hpos hrem hpcm hrunm
    (by simpa only [State.spAligned, hstablem.1] using hsp)
    h0m h23m h25m (h26m.trans hx26) (h27m.trans hx27) h28m hlrm hclm hf hcost hcount
    (by unfold physPlusRw; rw [hvm.2.2.2.2.1, rwBytes_congr (congrFun hvm.2.1)]; exact hconserve)
    (heapRwCover_of_perm _ _ _ ivs hcover (congrFun hvm.2.1))
    (by simpa only [hvm.2.1] using hmapped)
  dsimp only at htail
  refine SepWP.mono (SepWP.weaken_pre ?_ (heapVecU8_frame htail
    (F := pointsTo64RO borrowed input ∗
      pointsTo64RO (borrowed + 8#64) (BitVec.ofNat 64 values.length)))) ?_ ?_
  · rw [hstablem.1, ← heapVecU8_env_prefix mallocngIface γ _ tp brkStart b ivs s0 sm hprocm hvm.2.2.1]
    sep_entail
  · intro sf Q hpcf hrunf hf
    rcases hf with ⟨Q', ⟨h26f, h27f, h28f, hstablef, hcon, _, roots, hcov, hmap, hno, data, hdata, halign, hwrap, hQ'⟩, hQ⟩
    have hstable : nestedInputLoopStable s0 sf := by
      unfold nestedInputLoopStable MallocngProcPreserved at *
      simp_all
    refine ⟨h26f, h27f, by rw [h28f]; bv_arith, hstable, hcon, roots, hcov, hmap,
      (by simpa only [MallocngNoOrphanMappings, hvm.2.1] using hno), data, hdata, halign, hwrap, ?_⟩
    rw [hstablem.1] at hQ'
    apply Entails.trans hQ
    apply Entails.trans (sepConj_mono_left hQ')
    sep_entail
  · intro sf R hs ho
    exact ho

end CaseStudies.AlloyRlp.Proofs
