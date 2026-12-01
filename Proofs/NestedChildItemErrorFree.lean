module

public import CaseStudies.AlloyRlp.Proofs.NestedChildItemError
public import CaseStudies.AlloyRlp.Proofs.NestedChildAllocatedError

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Any malformed scalar after allocation runs through its actual decoder,
Rust error stores, original-pointer stock free and complete child RET. No
successful allocation is assumed here: the existing owned block is consumed. -/
theorem nestedChild_item_error_free [RlpTierCHeapPlaced] {J : MallocngIface}
    (hAlloc : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl → AllocatorContract J (tierCAllocatorPlacement mpl)) (γ : GhostName)
    (entry s0 : State) (first : UInt8) (tail : List UInt8)
    (p data out tp brkStart : BitVec 64) (capacity length : Nat)
    (b : MallocngBudget) (ivs : List (BitVec 64 × Nat))
    (e : DecodeError) (he : decodeUInt 1 (first :: tail) = .error e)
    (hc : 0 < capacity) (hcap : capacity < 2^64)
    (hb : (first :: tail).length < 2^64) (hfit : p.toNat + (first :: tail).length ≤ 2^64)
    (hpc : s0.pc = nestedChildPl10.base + 400#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hfp : s0.readReg64 .fp = s0.sp + 80#64)
    (hx8 : s0.readReg64 .x8 = BitVec.ofNat 64 (first :: tail).length)
    (hx19 : s0.readReg64 .x19 = 1#64) (hx0 : s0.readReg64 .x0 = out)
    (hx21 : s0.readReg64 .x21 = out)
    (hx23 : s0.readReg64 .x23 = entry.readReg64 .x23)
    (hx24 : s0.readReg64 .x24 = entry.readReg64 .x24)
    (hx25 : s0.readReg64 .x25 = entry.readReg64 .x25)
    (hx26 : s0.readReg64 .x26 = entry.readReg64 .x26)
    (hx27 : s0.readReg64 .x27 = entry.readReg64 .x27)
    (hx28 : s0.readReg64 .x28 = entry.readReg64 .x28)
    (hv : calleeSavedVRegs s0 = calleeSavedVRegs entry)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem) :
    let A := mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
    SepWP (nestedChildPC10.rebase nestedChildPl10.base (fun _ => none)) (entry.readReg64 .lr) s0
      ((heapU8LoopLocals s0.sp p data capacity length (first :: tail).length ∗
        inputBytes p (first :: tail) ∗ memRegion (s0.sp + 40#64) 40) ∗
        ⌜(MallocngFreeableBlock J γ).pureWf data capacity⌝ ∗
        (MallocngFreeableBlock J γ).interp data capacity ∗
        MallocngEnv J γ A tp brkStart b ivs s0 ∗ stackFrameAt s0.sp mallocngStackBytes ∗
        nestedChildSaved s0.sp entry ∗ memRegion out 32)
      (fun sf Q => sf.sp = s0.sp + 128#64 ∧ CalleeSavedPreserved entry sf ∧
        MallocngProcPreserved s0 sf ∧ MallocngCallAccounting 0 0 s0 sf ∧
        ∃ index : Nat, index < 10 ∧ heapU8ErrorCode index = e.code ∧
          (Q ⊢ inputBytes p (first :: tail) ∗ memRegion s0.sp 128 ∗
            nestedChildErr out (BitVec.ofNat 64 index) ∗
            MallocngPostEnv J γ A tp brkStart (mallocngFreeBudget (data == 0#64) capacity b) ivs s0 sf ∗
            stackFrameAt s0.sp mallocngStackBytes)) := by
  dsimp only
  have hp := SepWP.lift_noSyscalls
    (prog := nestedChildPC10.rebase nestedChildPl10.base (fun _ => none))
    (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _)
    (pure_nestedChild_item_error s0 first tail p data capacity length e he hb hfit
      hpc hrun hsp hfp hx8 hx19 (hx0.trans hx21.symm) hcl)
  have hp' : SepWP _ _ _ _
      (sepPost (fun sm => ProofLib.NonSyscallPreserved s0 sm ∧
        (∃ index : Nat, index < 10 ∧ heapU8ErrorCode index = e.code ∧
          sm.readReg64 .x19 = BitVec.ofNat 64 index) ∧
        sm.readReg64 .x0 = s0.readReg64 .x21 ∧ nestedChildCleanupStable s0 sm)
        ((s0.sp ↦₆₄ BitVec.ofNat 64 capacity) ∗ ((s0.sp + 8#64) ↦₆₄ data) ∗
          ((s0.sp + 16#64) ↦₆₄ BitVec.ofNat 64 length) ∗
          memRegion (s0.sp + 24#64) 56 ∗ inputBytes p (first :: tail))) :=
    SepWP.mono hp (fun _ _ _ _ ht => ⟨⟨ht.1, ht.2.1⟩, ht.2.2⟩)
  apply MultiPlacedLib.seq_codeLoaded (mid := nestedChildPl10.base + 740#64) hcl
  refine SepWP.bind_sepPost hp'
    (F := ⌜(MallocngFreeableBlock J γ).pureWf data capacity⌝ ∗
      (MallocngFreeableBlock J γ).interp data capacity ∗
      MallocngEnv J γ (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement
        (tierCAllocatorPlacement nestedMpl))) tp brkStart b ivs s0 ∗
      stackFrameAt s0.sp mallocngStackBytes ∗ nestedChildSaved s0.sp entry ∗ memRegion out 32)
    (by dsimp only [MallocngFreeableBlock]; sep_entail) ?_
  intro sm hpcm hrunm hm
  rcases hm with ⟨hvm, ⟨index, hi, hcode, h19m⟩, h0m, hstablem⟩
  rcases hstablem with ⟨hspm, hfpm, h21m, h22m, h23m, h24m, h25m, h26m, h27m, h28m, hvecm, hprocm⟩
  apply SepWP.done hpcm hrunm
  intro hclm
  rw [memRegion_split (s0.sp + 24#64) 16 40 (by decide),
    show s0.sp + 24#64 + 16#64 = s0.sp + 40#64 by bv_arith,
    memRegion_split (s0.sp + 40#64) 15 25 (by decide),
    show s0.sp + 40#64 + 15#64 = s0.sp + 55#64 by bv_arith,
    memRegion_eq_exists_bytes (s0.sp + 40#64) 15 (by decide)]
  simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  apply SepWP.exists_elim
  intro scratch
  apply SepWP.weaken_pre (P' := ⌜scratch.length = 15⌝ ∗
    ((s0.sp ↦₆₄ BitVec.ofNat 64 capacity) ∗ ((s0.sp + 8#64) ↦₆₄ data) ∗
      ((s0.sp + 16#64) ↦₆₄ BitVec.ofNat 64 length) ∗ memRegion (s0.sp + 24#64) 16 ∗
      pointsToBytes (s0.sp + 40#64) scratch ∗ memRegion (s0.sp + 55#64) 25 ∗
      inputBytes p (first :: tail) ∗ ⌜(MallocngFreeableBlock J γ).pureWf data capacity⌝ ∗
      (MallocngFreeableBlock J γ).interp data capacity ∗
      MallocngEnv J γ (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement
        (tierCAllocatorPlacement nestedMpl))) tp brkStart b ivs s0 ∗
      stackFrameAt s0.sp mallocngStackBytes ∗ nestedChildSaved s0.sp entry ∗ memRegion out 32))
    (by dsimp only [MallocngFreeableBlock]; sep_entail) ?_
  apply SepWP.pure_elim
  intro hs
  have hf := nestedChild_allocated_error_return hAlloc γ entry sm out data (BitVec.ofNat 64 index)
    tp brkStart capacity scratch hs b ivs hc hcap hpcm hrunm
    (by simpa only [State.spAligned, hspm] using hsp) (h0m.trans hx21) h19m
    (h23m.trans hx23) (h24m.trans hx24) (h25m.trans hx25) (h26m.trans hx26)
    (h27m.trans hx27) (h28m.trans hx28) (hvecm.trans hv) hclm
  dsimp only at hf
  refine SepWP.weaken_pre ?_ (heapVecU8_seq_frame (F := inputBytes p (first :: tail)) hf ?_)
  · rw [← heapVecU8_env_prefix J γ _ tp brkStart b ivs s0 sm hprocm hvm.2.2.1, hspm,
      memRegion_split (s0.sp + 16#64) 8 16 (by decide),
      show s0.sp + 16#64 + 8#64 = s0.sp + 24#64 by bv_arith]
    dsimp only [MallocngFreeableBlock]
    sep_entail
  · intro sf R hpcf hrunf hfree
    apply SepWP.done hpcf hrunf
    rcases hfree with ⟨hspf, hcsf, hprocf, haccount, hR⟩
    have hproc : MallocngProcPreserved s0 sf := by unfold MallocngProcPreserved at *; simp_all
    refine ⟨by simpa only [hspm] using hspf, hcsf, hproc,
      heapVecU8_callAccounting_prefix hprocm hvm.2.1 haccount, index, hi, hcode, ?_⟩
    apply Entails.trans (sepConj_mono_left hR)
    rw [heapVecU8_postEnv_prefix J γ _ tp brkStart
      (mallocngFreeBudget (data == 0#64) capacity b) ivs s0 sm sf hvm.2.1, hspm]
    sep_entail

end CaseStudies.AlloyRlp.Proofs
