module
public import CaseStudies.AlloyRlp.Proofs.TierCVecU64FundedAppendInsert
public import CaseStudies.AlloyRlp.Proofs.TierCVecU64AppendGrowItem

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs
arm64_proof_prelude
set_option maxHeartbeats 2000000
set_option Elab.async false

/-- Every successful scalar width at full vector capacity, from the real
loop entry through funded first/repeated growth and insertion to the real
backedge/end branch. Exact current roots, initialized tight16 ownership and
physical resource invariants survive the complete machine path. -/
theorem tierCVecU64_append_full_item_funded [RlpTierCHeapPlaced] (γ : GhostName)
    (h : HeapContext) (n : Nat) (sInit s0 : State)
    (first : UInt8) (tail : List UInt8) (value consumed : Nat)
    (vec p oldData tp brkStart : BitVec 64) (capacity : Nat)
    (oldBs : List (BitVec 8)) (b : MallocngBudget) (ivs : List (BitVec 64 × Nat))
    (hWf : capacity ≠ 0 → (MallocngTightInitBlock γ 16).pureWf oldData (8 * capacity, oldBs))
    (ho : decodeUInt 8 (first :: tail) = .ok (value, consumed))
    (hfit : TierCFundingResourcesFit h (tierCU64DecodeFundingProfile n) sInit) (hcount : capacity ≤ n)
    (hlen : oldBs.length = 8 * capacity) (hb : (first :: tail).length < 2^64)
    (hpc : s0.pc = nestedPl0.base + 340#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx2 : s0.readReg64 .x2 = vec)
    (hx21 : s0.readReg64 .x21 = vec)
    (hx8 : s0.readReg64 .x8 = BitVec.ofNat 64 (first :: tail).length)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem)
    (hcost : b.peakCost ≤ tierCFundingPeakCost h (tierCU64DecodeFundingProfile n)) (hcountB : b.peakCount ≤ tierCFundingPeakCount h (tierCU64DecodeFundingProfile n))
    (hcon : physPlusRw s0 = physPlusRw sInit) (hcov : HeapRwCover sInit.mem s0.mem ivs)
    (hmap : ∀ a, (s0.mem.perm a).mapped = true → MallocngInIntervals (h.staticIvs ++ ivs) a) :
    let A := mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
    let remaining := ((first :: tail).drop consumed).length
    let newCapacity := max (2 * capacity) 4
    let stored := oldBs ++ unpack64 (BitVec.ofNat 64 value)
    SepWP (nestedPC0.rebase nestedPl0.base (fun _ => none))
      (nestedPl0.base + (if remaining = 0 then 708#64 else 340#64)) s0
      (tierCU64AppendLocals s0.sp vec p oldData capacity capacity (first :: tail).length ∗
        inputBytes p (first :: tail) ∗
        memRegion (s0.sp - 64#64) 64 ∗ memRegion (s0.sp - 112#64) 48 ∗
        (if capacity = 0 then emp else (MallocngTightInitBlock γ 16).interp oldData (8 * capacity, oldBs)) ∗
        MallocngEnv mallocngIface γ A tp brkStart b ivs s0 ∗
        stackFrameAt (s0.sp - 112#64) mallocngStackBytes)
      (fun sf Q => sf.readReg64 .x8 = BitVec.ofNat 64 remaining ∧
        sf.readReg64 .x22 = BitVec.ofNat 64 capacity ∧ tierCU64AppendStable s0 sf ∧
        physPlusRw sf = physPlusRw sInit ∧ tierCFundingStepReserve h (tierCU64DecodeFundingProfile n) ≤ sf.physMemAvail ∧
        ∃ roots : List (BitVec 64 × Nat), HeapRwCover sInit.mem sf.mem roots ∧
          (∀ a, (sf.mem.perm a).mapped = true → MallocngInIntervals (h.staticIvs ++ roots) a) ∧
          MallocngNoOrphanMappings ivs roots s0.mem sf.mem ∧ ∃ data : BitVec 64, (MallocngTightInitBlock γ 16).pureWf data (8 * newCapacity, stored) ∧
          (Q ⊢ tierCU64AppendLocals s0.sp vec (p + BitVec.ofNat 64 consumed) data
              newCapacity (capacity + 1) remaining ∗ inputBytes p (first :: tail) ∗
            memRegion (s0.sp - 64#64) 64 ∗ memRegion (s0.sp - 112#64) 48 ∗
            (MallocngTightInitBlock γ 16).interp data (8 * newCapacity, stored) ∗
            MallocngEnv mallocngIface γ A tp brkStart (tierCU64GrowBudget capacity oldBs b) roots sf ∗
            stackFrameAt (s0.sp - 112#64) mallocngStackBytes)) := by
  dsimp only
  have hnum := tierCVecU64_grow_funding_resources h n capacity sInit hfit hcount
  apply MultiPlacedLib.seq_codeLoaded (mid := nestedPl0.base + 504#64) hcl
  have hpref := SepWP.lift_noSyscalls
    (prog := nestedPC0.rebase nestedPl0.base (fun _ => none))
    (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _)
    (pure_tierCVecU64_append_full_of_decode s0 first tail value consumed vec p oldData capacity capacity
      ho rfl (by omega) hb hpc hrun hsp hx2 hx8)
  have hpref' : SepWP _ _ _ _
      (sepPost (fun sm => Steps (nestedPC0.rebase nestedPl0.base (fun _ => none)) s0 sm ∧
        ProofLib.NonSyscallPreserved s0 sm ∧
        sm.readReg64 .x20 = BitVec.ofNat 64 value ∧
        sm.readReg64 .x22 = BitVec.ofNat 64 capacity ∧ tierCU64AppendStable s0 sm)
        (tierCU64AppendLocals s0.sp vec (p + BitVec.ofNat 64 consumed) oldData capacity capacity
          ((first :: tail).drop consumed).length ∗ inputBytes p (first :: tail)))
      (fun _ => ⌜False⌝) :=
    SepWP.mono (heapVecU8_with_steps hpref)
      (fun _ _ _ _ hp => ⟨⟨hp.1, hp.2.1, hp.2.2.1⟩, hp.2.2.2⟩)
  refine SepWP.bind_sepPost hpref'
    (F := memRegion (s0.sp - 64#64) 64 ∗ memRegion (s0.sp - 112#64) 48 ∗
      (if capacity = 0 then emp else (MallocngTightInitBlock γ 16).interp oldData (8 * capacity, oldBs)) ∗
      MallocngEnv mallocngIface γ (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl)))
        tp brkStart b ivs s0 ∗ stackFrameAt (s0.sp - 112#64) mallocngStackBytes)
    (by dsimp only [MallocngTightInitBlock]; sep_entail) ?_
  intro sm hpcm hrunm hm
  rcases hm with ⟨hsteps, hvm, h20m, h22m, hstablem⟩
  have hspm := hstablem.1
  have hprocm : MallocngProcPreserved s0 sm := by
    rcases hstablem with ⟨_, _, _, _, _, _, _, _, _, _, _, _, hp⟩
    exact hp
  have h2m : sm.readReg64 .x2 = vec := hstablem.2.2.1.trans hx2
  have h21m : sm.readReg64 .x21 = vec := hstablem.2.2.2.2.1.trans hx21
  apply SepWP.done hpcm hrunm
  intro hclm
  have hg := tierCVecU64_append_grow_insert_funded γ h n sInit sm vec (BitVec.ofNat 64 value)
    (p + BitVec.ofNat 64 consumed) oldData tp brkStart capacity
    ((first :: tail).drop consumed).length oldBs hWf b ivs hfit hcount hlen
    (by simp only [List.length_drop, List.length_cons] at hb ⊢; omega) hpcm hrunm
    (by simpa only [State.spAligned, hspm] using hsp) h2m h21m h20m h22m hclm hcost hcountB
    (by unfold physPlusRw; rw [hvm.2.2.2.2.1, rwBytes_congr (congrFun hvm.2.1)]; exact hcon)
    (heapRwCover_of_perm _ _ _ ivs hcov (congrFun hvm.2.1))
    (by simpa only [hvm.2.1] using hmap)
  refine SepWP.mono (SepWP.weaken_pre ?_ (heapVecU8_frame hg (F := inputBytes p (first :: tail)))) ?_ ?_
  · rw [hspm, ← heapVecU8_env_prefix mallocngIface γ _ tp brkStart b ivs s0 sm hprocm hvm.2.2.1]
    dsimp only [MallocngTightInitBlock]
    sep_entail
  · intro sf R hpcf hrunf hf
    rcases hf with ⟨Q, ⟨h8f, h22f, hstablef, hconf, hresf, roots, hcovf, hmapf, hno, data, hwf, hQ⟩, hR⟩
    refine ⟨h8f, h22f, tierCU64AppendStable_trans hstablem hstablef, hconf, hresf,
      roots, hcovf, hmapf, (by simpa only [MallocngNoOrphanMappings, hvm.2.1] using hno),
      data, hwf, Entails.trans hR ?_⟩
    apply Entails.trans (sepConj_mono_left hQ)
    rw [hspm]
    dsimp only [MallocngTightInitBlock]
    sep_entail
  · intro sf R hs hoom
    exact hoom

end CaseStudies.AlloyRlp.Proofs
