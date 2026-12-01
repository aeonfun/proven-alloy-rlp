module

public import CaseStudies.AlloyRlp.Proofs.NestedChildFundedGrowPush

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- One complete successful scalar iteration at full capacity: actual
canonical decode, cursor advance, first malloc or repeated realloc, pending
byte insertion and branch to the next item or success result. -/
theorem nestedChild_item_grow_push_funded [RlpTierCHeapPlaced]
    (h : HeapContext) (n : Nat) (sInit : State) (γ : GhostName)
    (s0 : State) (value : UInt8) (cursor oldData tp brkStart : BitVec 64)
    (capacity : Nat) (bs : List (BitVec 8)) (rest : List UInt8)
    (b : MallocngBudget) (ivs : List (BitVec 64 × Nat))
    (hcapacity : capacity ≤ n) (hlen : bs.length = capacity)
    (hWf : capacity ≠ 0 → (MallocngTightInitBlock γ 16).pureWf oldData (capacity, bs))
    (hb : (heapU8Wire value ++ rest).length < 2^64)
    (hpc : s0.pc = nestedChildPl10.base + 400#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hx22 : s0.readReg64 .x22 = BitVec.ofNat 64 capacity)
    (hx8 : s0.readReg64 .x8 = BitVec.ofNat 64 (heapU8Wire value ++ rest).length)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem)
    (hfit : TierCNestedDecodeResourcesFit h n sInit)
    (hcost : b.peakCost ≤ tierCPeakCost h n) (hcount : b.peakCount ≤ tierCPeakCount h n)
    (hconserve : physPlusRw s0 = physPlusRw sInit)
    (hcover : HeapRwCover sInit.mem s0.mem ivs)
    (hmapped : ∀ a, (s0.mem.perm a).mapped = true → MallocngInIntervals (h.staticIvs ++ ivs) a) :
    let A := mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
    let newCapacity := max (2 * capacity) 8
    SepWP (nestedChildPC10.rebase nestedChildPl10.base (fun _ => none))
      (nestedChildPl10.base + (if rest.length = 0 then 596#64 else 400#64)) s0
      (heapU8LoopLocals s0.sp cursor oldData capacity capacity (heapU8Wire value ++ rest).length ∗
        pointsToBytesRO cursor ((heapU8Wire value ++ rest).map UInt8.toBitVec) ∗
        memRegion (s0.sp - 64#64) 64 ∗ memRegion (s0.sp - 96#64) 32 ∗
        (if capacity = 0 then emp else (MallocngTightInitBlock γ 16).interp oldData (capacity, bs)) ∗
        MallocngEnv mallocngIface γ A tp brkStart b ivs s0 ∗
        stackFrameAt (s0.sp - 96#64) mallocngStackBytes)
      (fun sf Q => sf.readReg64 .x8 = BitVec.ofNat 64 rest.length ∧
        sf.readReg64 .x22 = BitVec.ofNat 64 (capacity + 1) ∧
        sf.readReg64 .x0 = s0.readReg64 .x21 ∧ nestedChildLoopStable s0 sf ∧
        physPlusRw sf = physPlusRw sInit ∧ tierCStepReserve h n ≤ sf.physMemAvail ∧
        ∃ roots : List (BitVec 64 × Nat), HeapRwCover sInit.mem sf.mem roots ∧
          (∀ a, (sf.mem.perm a).mapped = true → MallocngInIntervals (h.staticIvs ++ roots) a) ∧
          MallocngNoOrphanMappings ivs roots s0.mem sf.mem ∧
        ∃ data : BitVec 64, (MallocngTightInitBlock γ 16).pureWf data (newCapacity, bs ++ [value.toBitVec]) ∧
          (Q ⊢ heapU8LoopLocals s0.sp (cursor + BitVec.ofNat 64 (heapU8Wire value).length)
            data newCapacity (capacity + 1) rest.length ∗
            pointsToBytesRO cursor ((heapU8Wire value ++ rest).map UInt8.toBitVec) ∗
            memRegion (s0.sp - 64#64) 64 ∗ memRegion (s0.sp - 96#64) 32 ∗
            (MallocngTightInitBlock γ 16).interp data (newCapacity, bs ++ [value.toBitVec]) ∗
            MallocngEnv mallocngIface γ A tp brkStart (nestedChildGrowBudget capacity bs b) roots sf ∗
            stackFrameAt (s0.sp - 96#64) mallocngStackBytes))
      := by
  dsimp only
  have hrest : rest.length < 2^64 := by simp only [List.length_append] at hb; omega
  have hp := SepWP.lift_noSyscalls
    (prog := nestedChildPC10.rebase nestedChildPl10.base (fun _ => none))
    (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _)
    (pure_nestedChild_item_grow value rest cursor oldData capacity s0 hb hpc hrun hsp hx8 hx22)
  have hp' : SepWP _ _ _ _
      (sepPost (fun sm => Steps (nestedChildPC10.rebase nestedChildPl10.base (fun _ => none)) s0 sm ∧
        ProofLib.NonSyscallPreserved s0 sm ∧
        sm.readReg64 .x8 = BitVec.ofNat 64 capacity ∧
        sm.readReg64 .x22 = BitVec.ofNat 64 capacity ∧
        sm.readReg64 .x20 = BitVec.ofNat 64 value.toNat ∧ nestedChildItemStable s0 sm)
        (heapU8LoopLocals s0.sp (cursor + BitVec.ofNat 64 (heapU8Wire value).length)
          oldData capacity capacity rest.length ∗
          pointsToBytesRO cursor ((heapU8Wire value ++ rest).map UInt8.toBitVec))) :=
    SepWP.mono (heapVecU8_with_steps hp) (fun _ _ _ _ h => ⟨⟨h.1, h.2.1, h.2.2.1⟩, h.2.2.2⟩)
  apply MultiPlacedLib.seq_codeLoaded (mid := nestedChildPl10.base + 364#64) hcl
  refine SepWP.bind_sepPost (SepWP.mono hp' (fun _ _ _ _ hp => hp))
    (F := memRegion (s0.sp - 64#64) 64 ∗ memRegion (s0.sp - 96#64) 32 ∗
      (if capacity = 0 then emp else (MallocngTightInitBlock γ 16).interp oldData (capacity, bs)) ∗
      MallocngEnv mallocngIface γ (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement
        (tierCAllocatorPlacement nestedMpl))) tp brkStart b ivs s0 ∗
      stackFrameAt (s0.sp - 96#64) mallocngStackBytes) (by sep_entail) ?_
  intro sm hpcm hrunm hm
  rcases hm with ⟨hsteps, hvm, h8m, h22m, h20m, hstablem⟩
  have hloopm := nestedChildLoopStable_of_item hstablem
  have hspm := hloopm.1
  have hprocm : MallocngProcPreserved s0 sm := hloopm.2.2.2.2.2.2.2.2.2.2.2
  have h21m : sm.readReg64 .x21 = s0.readReg64 .x21 := hloopm.2.2.2.1
  apply SepWP.done hpcm hrunm
  intro hclm
  have hg := nestedChild_grow_push_funded h n sInit γ sm value
    (cursor + BitVec.ofNat 64 (heapU8Wire value).length) oldData cursor tp brkStart
    capacity rest.length bs (heapU8Wire value ++ rest) b ivs hcapacity hlen hWf hrest
    hpcm hrunm (by simpa only [State.spAligned, hspm] using hsp)
    (by simpa only [hlen] using h22m) h20m hclm hfit hcost hcount
    (by unfold physPlusRw; rw [hvm.2.2.2.2.1, rwBytes_congr (congrFun hvm.2.1)]; exact hconserve)
    (heapRwCover_of_perm _ _ _ ivs hcover (congrFun hvm.2.1))
    (by simpa only [hvm.2.1] using hmapped)
  dsimp only at hg
  refine SepWP.mono (SepWP.weaken_pre ?_ hg) ?_
  · rw [hspm, hlen, ← heapVecU8_env_prefix mallocngIface γ _ tp brkStart b ivs s0 sm hprocm hvm.2.2.1]
    sep_entail
  · intro sf Q hpcf hrunf hf
    rcases hf with ⟨h8f, h22f, h0f, hloopf, hconf, hresf, roots, hcovf, hmapf, hnof, data, hwff, hQ⟩
    refine ⟨h8f, by simpa only [hlen] using h22f, h0f.trans h21m,
      nestedChildLoopStable_trans hloopm hloopf, hconf, hresf, roots, hcovf, hmapf,
      tierCAllocator_noOrphan_trans
        (VerifiedLibraries.Mallocng.Proofs.LibcFreeH.noOrphanMappings_refl_of_perm_eq hvm.2.1) hnof,
      data, hwff, ?_⟩
    simpa only [hspm, hlen] using hQ

end CaseStudies.AlloyRlp.Proofs
