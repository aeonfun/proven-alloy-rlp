module

public import CaseStudies.AlloyRlp.Proofs.NestedChildGrowPush

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- One complete successful scalar iteration at full capacity: actual
canonical decode, cursor advance, first malloc or repeated realloc, pending
byte insertion and branch to the next item or success result. -/
theorem nestedChild_item_grow_push [RlpTierCHeapPlaced] {J : MallocngIface}
    (hAlloc : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl → AllocatorContract J (tierCAllocatorPlacement mpl)) (γ : GhostName)
    (s0 : State) (value : UInt8) (cursor oldData tp brkStart : BitVec 64)
    (capacity : Nat) (bs : List (BitVec 8)) (rest : List UInt8)
    (b : MallocngBudget) (ivs : List (BitVec 64 × Nat))
    (hcap : capacity < 2^62) (hlen : bs.length = capacity)
    (hreq : max (2 * capacity) 8 ≤ MallocngMaxAllocSize)
    (hb : (heapU8Wire value ++ rest).length < 2^64)
    (hpc : s0.pc = nestedChildPl10.base + 400#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hx22 : s0.readReg64 .x22 = BitVec.ofNat 64 capacity)
    (hx8 : s0.readReg64 .x8 = BitVec.ofNat 64 (heapU8Wire value ++ rest).length)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem) :
    let A := mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
    let newCapacity := max (2 * capacity) 8
    SepWP (nestedChildPC10.rebase nestedChildPl10.base (fun _ => none))
      (nestedChildPl10.base + (if rest.length = 0 then 596#64 else 400#64)) s0
      (heapU8LoopLocals s0.sp cursor oldData capacity capacity (heapU8Wire value ++ rest).length ∗
        pointsToBytesRO cursor ((heapU8Wire value ++ rest).map UInt8.toBitVec) ∗
        memRegion (s0.sp - 64#64) 64 ∗ memRegion (s0.sp - 96#64) 32 ∗
        nestedChildGrowOld J γ oldData capacity bs ∗
        MallocngEnv J γ A tp brkStart b ivs s0 ∗
        stackFrameAt (s0.sp - 96#64) mallocngStackBytes)
      (fun sf Q => sf.readReg64 .x8 = BitVec.ofNat 64 rest.length ∧
        sf.readReg64 .x22 = BitVec.ofNat 64 (capacity + 1) ∧
        sf.readReg64 .x0 = s0.readReg64 .x21 ∧ nestedChildLoopStable s0 sf ∧
        ∃ data : BitVec 64, data ≠ 0#64 ∧ 16 ∣ data.toNat ∧ data.toNat + newCapacity < 2^64 ∧
          MallocngCallAccounting 16 (MallocngStepBound (nestedChildGrowRequest capacity) b.peakCount) s0 sf ∧
          (Q ⊢ heapU8LoopLocals s0.sp (cursor + BitVec.ofNat 64 (heapU8Wire value).length)
            data newCapacity (capacity + 1) rest.length ∗
            pointsToBytesRO cursor ((heapU8Wire value ++ rest).map UInt8.toBitVec) ∗
            memRegion (s0.sp - 64#64) 64 ∗ memRegion (s0.sp - 96#64) 32 ∗
            (MallocngInitBlock J γ).interp data (newCapacity, bs ++ [value.toBitVec]) ∗
            MallocngPostEnv J γ A tp brkStart (nestedChildGrowBudget capacity bs b) ivs s0 sf ∗
            stackFrameAt (s0.sp - 96#64) mallocngStackBytes))
      (fun sf => ⌜NestedOuterGrowthOom (nestedChildGrowRequest capacity) b.peakCount s0 sf⌝) := by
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
      nestedChildGrowOld J γ oldData capacity bs ∗
      MallocngEnv J γ (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement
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
  have hg := nestedChild_grow_push_all hAlloc γ sm value
    (cursor + BitVec.ofNat 64 (heapU8Wire value).length) oldData cursor tp brkStart
    capacity rest.length bs (heapU8Wire value ++ rest) b ivs hcap hlen hreq hrest
    hpcm hrunm (by simpa only [State.spAligned, hspm] using hsp)
    (by simpa only [hlen] using h22m) h20m hclm
  dsimp only at hg
  refine SepWP.mono (SepWP.weaken_pre ?_ hg) ?_ ?_
  · rw [hspm, hlen, ← heapVecU8_env_prefix J γ _ tp brkStart b ivs s0 sm hprocm hvm.2.2.1]
    sep_entail
  · intro sf Q hpcf hrunf hf
    rcases hf with ⟨h8f, h22f, h0f, hloopf, data, hne, halign, hwrap, hacc, hQ⟩
    refine ⟨h8f, by simpa only [hlen] using h22f, h0f.trans h21m,
      nestedChildLoopStable_trans hloopm hloopf, data, hne, halign, hwrap,
      heapVecU8_callAccounting_prefix hprocm hvm.2.1 hacc, ?_⟩
    simpa only [hspm, hlen, heapVecU8_postEnv_prefix J γ _ tp brkStart
      (nestedChildGrowBudget capacity bs b) ivs s0 sm sf hvm.2.1] using hQ
  · intro sf R hs ho
    simp only [satisfies_pure_sepConj] at ho ⊢
    exact ⟨nestedOuterGrowthOom_prefix
      (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _) rfl hsteps ho.1, ho.2⟩

end CaseStudies.AlloyRlp.Proofs
