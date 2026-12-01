module

public import CaseStudies.AlloyRlp.Proofs.NestedVecInputAllocated

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Complete nonempty owned-copy helper over the actual machine code, from
entry through initial outer allocation, arbitrary child allocations and
copies, final record stores, 96-byte frame/ABI restoration and RET. This is
internal progress: the reviewed Tier C export still requires excluding the
retained real allocator OOM outcome, and composing the surrounding wrapper. -/
theorem nestedInput_complete_nonempty [RlpTierCHeapPlaced] {J : MallocngIface}
    (hAlloc : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl → AllocatorContract J (tierCAllocatorPlacement mpl)) (γ : GhostName)
    (s0 : State) (children : List (List UInt8 × BitVec 64))
    (out borrowed tp brkStart : BitVec 64) (b : MallocngBudget)
    (ivs : List (BitVec 64 × Nat)) (hne : children ≠ []) (hb : 24 * children.length < 2^63)
    (hmax : 24 * children.length ≤ MallocngMaxAllocSize)
    (hchildren : ∀ child ∈ children,
      child.1.length < 2^63 ∧ child.1.length ≤ MallocngMaxAllocSize)
    (hpc : s0.pc = nestedPl9.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hx0 : s0.readReg64 .x0 = out) (hx1 : s0.readReg64 .x1 = borrowed)
    (hx2 : s0.readReg64 .x2 = BitVec.ofNat 64 children.length)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem) :
    let A := mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
    let b' := nestedInputBudget (children.map Prod.fst)
      (mallocngAllocBudget true (24 * children.length) b)
    SepWP (nestedPC9.rebase nestedPl9.base (fun _ => none)) (s0.readReg64 .lr) s0
      (memRegion (s0.sp - 96#64) 96 ∗ nestedInputBorrowed borrowed children ∗ memRegion out 24 ∗
        MallocngEnv J γ A tp brkStart b ivs s0 ∗ stackFrameAt (s0.sp - 96#64) mallocngStackBytes)
      (fun sf Q => sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧ MallocngProcPreserved s0 sf ∧
        ∃ (data : BitVec 64) (copies : List (List UInt8 × BitVec 64)),
          data ≠ 0#64 ∧ 16 ∣ data.toNat ∧ data.toNat + 24 * children.length < 2^64 ∧
          copies.map Prod.fst = children.map Prod.fst ∧
          (Q ⊢ nestedInputBorrowed borrowed children ∗ nestedInputCopied J γ data copies ∗
            (out ↦₆₄ BitVec.ofNat 64 children.length) ∗ ((out + 8#64) ↦₆₄ data) ∗
            ((out + 16#64) ↦₆₄ BitVec.ofNat 64 children.length) ∗ memRegion (s0.sp - 96#64) 96 ∗
            J.Block γ data (24 * children.length) ∗
            MallocngPostEnv J γ A tp brkStart b' ivs s0 sf ∗
            stackFrameAt (s0.sp - 96#64) mallocngStackBytes))
      (fun sf => ⌜NestedInputHelperOom (children.map Prod.fst) b s0 sf⌝) := by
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
      (fun sf => ⌜NestedInputHelperOom (children.map Prod.fst) b s0 sf⌝) :=
    SepWP.mono (heapVecU8_with_steps hpref)
      (fun _ _ _ _ hp => ⟨⟨hp.1, hp.2.1, hp.2.2.1⟩, hp.2.2.2⟩) (by wp_close_oom_default)
  apply MultiPlacedLib.seq_codeLoaded (mid := nestedMpl.base 22) hcl
  refine SepWP.bind_sepPost hpref'
    (F := nestedInputBorrowed borrowed children ∗ memRegion out 24 ∗
      MallocngEnv J γ (mallocngAddrsOfPlacement
        (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))) tp brkStart b ivs s0 ∗
      stackFrameAt (s0.sp - 96#64) mallocngStackBytes) (by sep_entail) ?_
  intro sm hpcm hrunm hm
  rcases hm with ⟨hsteps, hvm, hspm, _, hlrm, h0m, h19m, h20m, _, h23m, hvmregs, hprocm⟩
  apply SepWP.done hpcm hrunm
  intro hclm
  have htail := nestedInput_malloc_return hAlloc γ s0 sm children out borrowed tp brkStart b ivs
    hne (by omega) hmax hchildren hpcm hrunm
    (by have hs := hsp
        simp only [State.spAligned, beq_iff_eq] at hs ⊢
        rw [hspm]
        bv_arith)
    h0m h19m h20m h23m hlrm hvmregs hclm
  dsimp only at htail
  refine SepWP.mono (SepWP.weaken_pre ?_ htail) ?_ ?_
  · rw [hspm, ← heapVecU8_env_prefix J γ _ tp brkStart b ivs s0 sm hprocm hvm.2.2.1]
    sep_entail
  · intro sf Q hpcf hrunf hf
    rcases hf with ⟨hspf, hcsf, hprocf, data, copies, hdata, halign, hwrap, hcopies, hQ⟩
    have hproc : MallocngProcPreserved s0 sf := by
      unfold MallocngProcPreserved at *
      simp_all
    refine ⟨by rw [hspf, hspm]; bv_arith, hcsf, hproc, data, copies, hdata, halign, hwrap, hcopies, ?_⟩
    rw [heapVecU8_postEnv_prefix J γ _ tp brkStart
      (nestedInputBudget (children.map Prod.fst) (mallocngAllocBudget true (24 * children.length) b))
      ivs s0 sm sf hvm.2.1, hspm] at hQ
    exact hQ
  · intro sf R hs ho
    simp only [satisfies_pure_sepConj] at ho ⊢
    exact ⟨nestedInputHelperOom_prefix hsteps ho.1, ho.2⟩

end CaseStudies.AlloyRlp.Proofs
