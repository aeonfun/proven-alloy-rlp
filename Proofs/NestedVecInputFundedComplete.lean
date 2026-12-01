module

public import CaseStudies.AlloyRlp.Proofs.NestedVecInputFundedAllocated

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Complete original owned-copy helper with all funded outer/child mallocs and exact resource return. -/
theorem nestedInput_funded_complete_nonempty [RlpTierCHeapPlaced]
    (h : HeapContext) (n : TierCFundingProfile) (sInit : State) (γ : GhostName)
    (s0 : State) (children : List (List UInt8 × BitVec 64))
    (out borrowed tp brkStart : BitVec 64) (b : MallocngBudget)
    (ivs : List (BitVec 64 × Nat)) (hne : children ≠ []) (hb : 24 * children.length < 2^63)
    (hreq : 24 * children.length ≤ tierCFundingMaxRequest n)
    (hchildren : ∀ child ∈ children,
      child.1.length < 2^63 ∧ child.1.length ≤ tierCFundingMaxRequest n)
    (hpc : s0.pc = nestedPl9.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hx0 : s0.readReg64 .x0 = out) (hx1 : s0.readReg64 .x1 = borrowed)
    (hx2 : s0.readReg64 .x2 = BitVec.ofNat 64 children.length)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem)
    (hf : TierCFundingResourcesFit h n sInit)
    (hcost : (nestedInputBudget (children.map Prod.fst)
      (mallocngAllocBudget true (24 * children.length) b)).peakCost ≤ tierCFundingPeakCost h n)
    (hcount : (nestedInputBudget (children.map Prod.fst)
      (mallocngAllocBudget true (24 * children.length) b)).peakCount ≤ tierCFundingPeakCount h n)
    (hconserve : physPlusRw s0 = physPlusRw sInit)
    (hcover : HeapRwCover sInit.mem s0.mem ivs)
    (hmapped : ∀ a, (s0.mem.perm a).mapped = true → MallocngInIntervals (h.staticIvs ++ ivs) a) :
    let A := mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
    let b' := nestedInputBudget (children.map Prod.fst)
      (mallocngAllocBudget true (24 * children.length) b)
    SepWP (nestedPC9.rebase nestedPl9.base (fun _ => none)) (s0.readReg64 .lr) s0
      (memRegion (s0.sp - 96#64) 96 ∗ nestedInputBorrowed borrowed children ∗ memRegion out 24 ∗
        MallocngEnv mallocngIface γ A tp brkStart b ivs s0 ∗ stackFrameAt (s0.sp - 96#64) mallocngStackBytes)
      (fun sf Q => sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧ MallocngProcPreserved s0 sf ∧
        physPlusRw sf = physPlusRw sInit ∧
        ∃ roots : List (BitVec 64 × Nat), HeapRwCover sInit.mem sf.mem roots ∧
          (∀ a, (sf.mem.perm a).mapped = true → MallocngInIntervals (h.staticIvs ++ roots) a) ∧
          MallocngNoOrphanMappings ivs roots s0.mem sf.mem ∧
        ∃ (data : BitVec 64) (copies : List (List UInt8 × BitVec 64)),
          data ≠ 0#64 ∧ 16 ∣ data.toNat ∧ data.toNat + 24 * children.length < 2^64 ∧
          copies.map Prod.fst = children.map Prod.fst ∧
          (Q ⊢ nestedInputBorrowed borrowed children ∗ nestedInputCopied mallocngIface γ data copies ∗
            (out ↦₆₄ BitVec.ofNat 64 children.length) ∗ ((out + 8#64) ↦₆₄ data) ∗
            ((out + 16#64) ↦₆₄ BitVec.ofNat 64 children.length) ∗ memRegion (s0.sp - 96#64) 96 ∗
            mallocngIface.Block γ data (24 * children.length) ∗
            MallocngEnv mallocngIface γ A tp brkStart b' roots sf ∗
            stackFrameAt (s0.sp - 96#64) mallocngStackBytes))
      (fun _ => ⌜False⌝) := by
  dsimp only
  have hpref := SepWP.lift_noSyscalls
    (prog := nestedPC9.rebase nestedPl9.base (fun _ => none))
    (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _)
    (pure_nestedInput_outer_enter s0 out borrowed children.length (List.length_pos_iff.mpr hne)
      hb hpc hrun hsp hx0 hx1 hx2 hcl)
  have hpref' : SepWP _ _ _ _
      (sepPost (fun sm => Steps (nestedPC9.rebase nestedPl9.base (fun _ => none)) s0 sm ∧
        ProofLib.NonSyscallPreserved s0 sm ∧
        sm.sp = s0.sp - 96#64 ∧ sm.readReg64 .fp = s0.sp - 96#64 ∧
        sm.readReg64 .lr = nestedPl9.base + 92#64 ∧
        sm.readReg64 .x0 = BitVec.ofNat 64 (24 * children.length) ∧
        sm.readReg64 .x19 = BitVec.ofNat 64 children.length ∧ sm.readReg64 .x20 = out ∧
        sm.readReg64 .x22 = BitVec.ofNat 64 (24 * children.length) ∧ sm.readReg64 .x23 = borrowed ∧
        calleeSavedVRegs sm = calleeSavedVRegs s0 ∧ MallocngProcPreserved s0 sm)
        (nestedInputSaved (s0.sp - 96#64) s0))
      (fun _ => ⌜False⌝) :=
    SepWP.mono (heapVecU8_with_steps hpref)
      (fun _ _ _ _ hp => ⟨⟨hp.1, hp.2.1, hp.2.2.1⟩, hp.2.2.2⟩) (by wp_close_oom_default)
  apply MultiPlacedLib.seq_codeLoaded (mid := nestedMpl.base 22) hcl
  refine SepWP.bind_sepPost hpref'
    (F := nestedInputBorrowed borrowed children ∗ memRegion out 24 ∗
      MallocngEnv mallocngIface γ (mallocngAddrsOfPlacement
        (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))) tp brkStart b ivs s0 ∗
      stackFrameAt (s0.sp - 96#64) mallocngStackBytes) (by sep_entail) ?_
  intro sm hpcm hrunm hm
  rcases hm with ⟨hsteps, hvm, hspm, _, hlrm, h0m, h19m, h20m, _, h23m, hvmregs, hprocm⟩
  apply SepWP.done hpcm hrunm
  intro hclm
  have htail := nestedInput_funded_malloc_return h n sInit γ s0 sm children out borrowed tp brkStart b ivs
    hne (by omega) hreq hchildren hpcm hrunm
    (by have hs := hsp
        simp only [State.spAligned, beq_iff_eq] at hs ⊢
        rw [hspm]
        bv_arith)
    h0m h19m h20m h23m hlrm hvmregs hclm hf hcost hcount
    (by unfold physPlusRw; rw [hvm.2.2.2.2.1, rwBytes_congr (congrFun hvm.2.1)]; exact hconserve)
    (heapRwCover_of_perm _ _ _ ivs hcover (congrFun hvm.2.1))
    (by simpa only [hvm.2.1] using hmapped)
  dsimp only at htail
  refine SepWP.mono (SepWP.weaken_pre ?_ htail) ?_ ?_
  · rw [hspm, ← heapVecU8_env_prefix mallocngIface γ _ tp brkStart b ivs s0 sm hprocm hvm.2.2.1]
    sep_entail
  · intro sf Q hpcf hrunf hf
    rcases hf with ⟨hspf, hcsf, hprocf, hconf, roots, hcovf, hmapf, hnof, data, copies, hdata, halign, hwrap, hcopies, hQ⟩
    have hproc : MallocngProcPreserved s0 sf := by
      unfold MallocngProcPreserved at *
      simp_all
    refine ⟨by rw [hspf, hspm]; bv_arith, hcsf, hproc, hconf, roots, hcovf, hmapf,
      (by simpa only [MallocngNoOrphanMappings, hvm.2.1] using hnof), data, copies, hdata, halign, hwrap, hcopies, ?_⟩
    simpa only [hspm] using hQ
  · intro sf R hs ho
    exact ho

end CaseStudies.AlloyRlp.Proofs
