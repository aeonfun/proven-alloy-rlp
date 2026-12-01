module

public import CaseStudies.AlloyRlp.Proofs.NestedVecLengthHelper

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Exact wrapper prefix to the helper, then an actual stock malloc OOM
inside that helper. No possible outcome is added to the reviewed contract. -/
def NestedLengthOom [RlpTierCHeapPlaced] (values : List (List UInt8))
    (b : MallocngBudget) (s0 sf : State) : Prop :=
  ∃ sh, Steps (nestedPC18.rebase nestedPl18.base (fun _ => none)) s0 sh ∧
    sh.pc = nestedPl9.base ∧ sh.status = .Running ∧
    ProofLib.NonSyscallPreserved s0 sh ∧ NestedInputHelperOom values b sh sf

theorem nestedLength_full_scratch (sp : BitVec 64) :
    stackFrameAt sp 1200 = memRegion (sp - 80#64) 80 ∗
      memRegion (sp - 176#64) 96 ∗ stackFrameAt (sp - 176#64) mallocngStackBytes := by
  rw [show (1200 : Nat) = 80 + 1120 by decide, stackFrameAt_split sp 80 1120,
    show (1120 : Nat) = 96 + 1024 by decide, stackFrameAt_split (sp - 80#64) 96 1024,
    stackFrameAt_eq_memRegion sp 80 (by decide),
    stackFrameAt_eq_memRegion (sp - 80#64) 96 (by decide)]
  have ha : sp - 80#64 - 96#64 = sp - 176#64 := by bv_arith
  rw [ha]

/-- Every nonempty nested length-wrapper instruction is composed, from the
real entry through the real helper, both length loops, every child/outer free,
both saved frames and RET. Only the helper's exact OOM remains to exclude. -/
theorem nestedVec_length_allocated [RlpTierCHeapPlaced] {J : MallocngIface}
    (hAlloc : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl → AllocatorContract J (tierCAllocatorPlacement mpl)) (γ : GhostName)
    (s0 : State) (children : List (List UInt8 × BitVec 64))
    (borrowed tp brkStart : BitVec 64) (b : MallocngBudget)
    (ivs : List (BitVec 64 × Nat))
    (hne : children ≠ []) (hb : 24 * children.length < 2^63)
    (hmax : 24 * children.length ≤ MallocngMaxAllocSize)
    (hchildren : ∀ child ∈ children, child.1.length < 2^63 ∧
      child.1.length ≤ MallocngMaxAllocSize ∧ byteListPayloadLength child.1 < 2^64)
    (hpay : nestedListPayloadLength (children.map Prod.fst) < 2^64)
    (hpc : s0.pc = nestedPl18.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hx0 : s0.readReg64 .x0 = borrowed)
    (hx1 : s0.readReg64 .x1 = BitVec.ofNat 64 children.length)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem) :
    let A := mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
    SepWP (nestedPC18.rebase nestedPl18.base (fun _ => none)) (s0.readReg64 .lr) s0
      (stackFrameAt s0.sp 1200 ∗ nestedInputBorrowed borrowed children ∗
        MallocngEnv J γ A tp brkStart b ivs s0)
      (fun sf Q => sf.readReg64 .x0 = BitVec.ofNat 64
          (headerLength ⟨true, nestedListPayloadLength (children.map Prod.fst)⟩ +
            nestedListPayloadLength (children.map Prod.fst)) ∧
        sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧ MallocngProcPreserved s0 sf ∧
        (Q ⊢ nestedInputBorrowed borrowed children ∗ stackFrameAt s0.sp 1200 ∗
          MallocngPostEnv J γ A tp brkStart (nestedInputReleasedBudget (children.map Prod.fst) b)
            ivs s0 sf))
      (fun sf => ⌜NestedLengthOom (children.map Prod.fst) b s0 sf⌝) := by
  dsimp only
  have hpref := SepWP.lift_noSyscalls
    (prog := nestedPC18.rebase nestedPl18.base (fun _ => none))
    (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _)
    (pure_nestedVec_length_enter s0 borrowed children.length hpc hrun hsp hx0 hx1)
  have hpref' : SepWP _ _ _ _
      (sepPost (fun sm => Steps (nestedPC18.rebase nestedPl18.base (fun _ => none)) s0 sm ∧
        ProofLib.NonSyscallPreserved s0 sm ∧
        sm.sp = s0.sp - 80#64 ∧ sm.readReg64 .fp = s0.sp - 48#64 ∧
        sm.readReg64 .lr = nestedPl18.base + 36#64 ∧
        sm.readReg64 .x0 = s0.sp - 72#64 ∧ sm.readReg64 .x1 = borrowed ∧
        sm.readReg64 .x2 = BitVec.ofNat 64 children.length ∧ heapU64FinishStable s0 sm)
        (nestedLengthSaved (s0.sp - 80#64) s0))
      (fun sf => ⌜NestedLengthOom (children.map Prod.fst) b s0 sf⌝) :=
    SepWP.mono (heapVecU8_with_steps hpref)
      (fun _ _ _ _ hp => ⟨⟨hp.1, hp.2.1, hp.2.2.1⟩, hp.2.2.2⟩) (by wp_close_oom_default)
  apply MultiPlacedLib.seq_codeLoaded (mid := nestedPl9.base) hcl
  refine SepWP.bind_sepPost hpref'
    (F := memRegion (s0.sp - 176#64) 96 ∗ stackFrameAt (s0.sp - 176#64) mallocngStackBytes ∗
      nestedInputBorrowed borrowed children ∗
      MallocngEnv J γ (mallocngAddrsOfPlacement
        (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))) tp brkStart b ivs s0) ?_ ?_
  · rw [nestedLength_full_scratch]
    sep_entail
  · intro sm hpcm hrunm hm
    rcases hm with ⟨hsteps, hvm, hspm, _, hlrm, h0m, h1m, h2m, hstablem⟩
    have hprocm : MallocngProcPreserved s0 sm := hstablem.2.2.2.2.2.2.2.2
    apply SepWP.done hpcm hrunm
    intro hclm
    have hspal : sm.spAligned = true := by
      have hs := hsp
      simp only [State.spAligned, beq_iff_eq] at hs ⊢
      rw [hspm]
      bv_arith
    have htail := nestedVec_length_helper_return hAlloc γ s0 sm children borrowed tp brkStart b ivs
      hne hb hmax hchildren hpay hpcm hrunm hspal
      (by rw [h0m, hspm]; bv_arith) h1m h2m hlrm hstablem.2 hclm
    dsimp only at htail
    refine SepWP.mono (SepWP.weaken_pre ?_ htail) ?_ ?_
    · rw [hspm, ← heapVecU8_env_prefix J γ _ tp brkStart b ivs s0 sm hprocm hvm.2.2.1]
      have ha : s0.sp - 80#64 - 96#64 = s0.sp - 176#64 := by bv_arith
      have hb : s0.sp - 80#64 + 8#64 = s0.sp - 72#64 := by bv_arith
      unfold nestedLengthSaved nestedLengthSavedTail
      rw [memRegion_split (s0.sp - 80#64) 8 24 (by decide), ha, hb]
      sep_entail
    · intro sf Q hpcf hrunf hf
      rcases hf with ⟨h0f, hspf, hcsf, hprocf, hQ⟩
      have hproc : MallocngProcPreserved s0 sf := by
        unfold MallocngProcPreserved at *
        simp_all
      refine ⟨h0f, by rw [hspf, hspm]; bv_arith, hcsf, hproc, Entails.trans hQ ?_⟩
      rw [heapVecU8_postEnv_prefix J γ _ tp brkStart
        (nestedInputReleasedBudget (children.map Prod.fst) b) ivs s0 sm sf hvm.2.1,
        hspm, nestedLength_full_scratch]
      have ha : s0.sp - 80#64 - 96#64 = s0.sp - 176#64 := by bv_arith
      rw [ha]
      sep_entail
    · intro sf R hs ho
      simp only [satisfies_pure_sepConj] at ho ⊢
      exact ⟨⟨sm, hsteps, hpcm, hrunm, hvm, ho.1⟩, ho.2⟩

end CaseStudies.AlloyRlp.Proofs
