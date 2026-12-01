module

public import CaseStudies.AlloyRlp.Proofs.NestedVecInputReturn

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Exact initial-outer or later-child stock malloc OOM, with its actual
reachable call-entry witness and the budget of that particular allocation. -/
def NestedInputHelperOom [RlpTierCHeapPlaced] (values : List (List UInt8))
    (b : MallocngBudget) (s0 sf : State) : Prop :=
  NestedInputMallocOom (24 * values.length) b.peakCount s0 sf ∨
    NestedInputLoopOom values (mallocngAllocBudget true (24 * values.length) b) s0 sf

theorem nestedInputHelperOom_prefix [RlpTierCHeapPlaced] {values : List (List UInt8)}
    {b : MallocngBudget} {s0 sm sf : State}
    (hs : Steps (nestedPC9.rebase nestedPl9.base (fun _ => none)) s0 sm)
    (ho : NestedInputHelperOom values b sm sf) : NestedInputHelperOom values b s0 sf := by
  rcases ho with ho | ho
  · exact Or.inl (nestedInputMallocOom_prefix hs ho)
  · exact Or.inr (nestedInputLoopOom_prefix hs ho)

/-- Real initial outer malloc followed by the complete arbitrary-child helper
and RET. Every allocator outcome is proved from hAlloc; the internal OOM slot
retains the actual call-entry witness and never changes the reviewed target. -/
theorem nestedInput_malloc_return [RlpTierCHeapPlaced] {J : MallocngIface}
    (hAlloc : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl → AllocatorContract J (tierCAllocatorPlacement mpl)) (γ : GhostName)
    (entry s0 : State) (children : List (List UInt8 × BitVec 64))
    (out borrowed tp brkStart : BitVec 64) (b : MallocngBudget)
    (ivs : List (BitVec 64 × Nat)) (hne : children ≠ []) (hb : 24 * children.length < 2^64)
    (hmax : 24 * children.length ≤ MallocngMaxAllocSize)
    (hchildren : ∀ child ∈ children,
      child.1.length < 2^63 ∧ child.1.length ≤ MallocngMaxAllocSize)
    (hpc : s0.pc = nestedMpl.base 22) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hx0 : s0.readReg64 .x0 = BitVec.ofNat 64 (24 * children.length))
    (hx19 : s0.readReg64 .x19 = BitVec.ofNat 64 children.length)
    (hx20 : s0.readReg64 .x20 = out) (hx23 : s0.readReg64 .x23 = borrowed)
    (hlr : s0.readReg64 .lr = nestedPl9.base + 92#64)
    (hv : calleeSavedVRegs s0 = calleeSavedVRegs entry)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem) :
    let A := mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
    let b' := nestedInputBudget (children.map Prod.fst)
      (mallocngAllocBudget true (24 * children.length) b)
    SepWP (nestedPC9.rebase nestedPl9.base (fun _ => none)) (entry.readReg64 .lr) s0
      ((MallocngEnv J γ A tp brkStart b ivs s0 ∗ stackFrameAt s0.sp mallocngStackBytes) ∗
        nestedInputBorrowed borrowed children ∗ nestedInputSaved s0.sp entry ∗ memRegion out 24)
      (fun sf Q => sf.sp = s0.sp + 96#64 ∧ CalleeSavedPreserved entry sf ∧
        MallocngProcPreserved s0 sf ∧
        ∃ (data : BitVec 64) (copies : List (List UInt8 × BitVec 64)),
          data ≠ 0#64 ∧ 16 ∣ data.toNat ∧ data.toNat + 24 * children.length < 2^64 ∧
          copies.map Prod.fst = children.map Prod.fst ∧
          (Q ⊢ nestedInputBorrowed borrowed children ∗ nestedInputCopied J γ data copies ∗
            (out ↦₆₄ BitVec.ofNat 64 children.length) ∗ ((out + 8#64) ↦₆₄ data) ∗
            ((out + 16#64) ↦₆₄ BitVec.ofNat 64 children.length) ∗ memRegion s0.sp 96 ∗
            J.Block γ data (24 * children.length) ∗
            MallocngPostEnv J γ A tp brkStart b' ivs s0 sf ∗ stackFrameAt s0.sp mallocngStackBytes))
      (fun sf => ⌜NestedInputHelperOom (children.map Prod.fst) b s0 sf⌝) := by
  dsimp only
  have hreq : (BitVec.ofNat 64 (24 * children.length)).toNat = 24 * children.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb]
  have hcall := tierCAllocator_malloc_call
    (nestedPC9.rebase nestedPl9.base (fun _ => none))
    (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _) rfl
    hAlloc γ (BitVec.ofNat 64 (24 * children.length)) tp brkStart b ivs s0
    (by simpa only [hreq] using hmax) hpc hrun hsp hx0 hcl
  dsimp only at hcall
  rw [hreq, hlr] at hcall
  have hcall' : SepWP _ _ _ _ _
      (fun sf => ⌜NestedInputHelperOom (children.map Prod.fst) b s0 sf⌝) :=
    SepWP.mono (heapVecU8_with_steps hcall) (fun _ _ _ _ hf => hf) (by
      intro sf R hs ho
      simp only [satisfies_pure_sepConj] at ho ⊢
      refine ⟨Or.inl ⟨s0, Steps.refl _, hrun, hpc, ?_, ?_⟩, ho.2⟩
      · simpa only [hx0, hreq, List.length_map]
      · simpa only [List.length_map] using ho.1)
  apply MultiPlacedLib.seq_codeLoaded (mid := nestedPl9.base + 92#64) hcl
  refine heapVecU8_seq_frame hcall' ?_
  intro sm Q hpcm hrunm hm
  rcases hm with ⟨hsteps, hspm, hcsm, _, hQ⟩
  apply SepWP.weaken_pre (sepConj_mono_left hQ)
  simp only [sepConj_assoc]
  apply SepWP.pure_elim
  rintro ⟨hdata, halign, hwrap, haccount⟩
  wp_conv_pre =>
    unfold MallocngPostEnv
    simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  apply SepWP.exists_elim
  intro ivsm
  apply SepWP.weaken_pre (P' :=
    ⌜MallocngNoOrphanMappings ivs ivsm s0.mem sm.mem⌝ ∗
      (J.Block γ (sm.readReg64 .x0) (24 * children.length) ∗
        memRegion (sm.readReg64 .x0) (24 * children.length) ∗
        MallocngEnv J γ (mallocngAddrsOfPlacement
          (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))) tp brkStart
          (mallocngAllocBudget true (24 * children.length) b) ivsm sm ∗
        stackFrameAt s0.sp mallocngStackBytes ∗ nestedInputBorrowed borrowed children ∗
        nestedInputSaved s0.sp entry ∗ memRegion out 24)) (by sep_entail)
  apply SepWP.pure_elim
  intro hno
  apply SepWP.done hpcm hrunm
  intro hclm
  have h19m : sm.readReg64 .x19 = BitVec.ofNat 64 children.length := hcsm.1.trans hx19
  have h20m : sm.readReg64 .x20 = out := hcsm.2.1.trans hx20
  have h23m : sm.readReg64 .x23 = borrowed := by unfold CalleeSavedPreserved at hcsm; simp_all
  have hvm : calleeSavedVRegs sm = calleeSavedVRegs entry := by
    unfold CalleeSavedPreserved at hcsm; simp_all
  have htail := nestedInput_copy_return hAlloc γ entry sm children out borrowed (sm.readReg64 .x0)
    tp brkStart (mallocngAllocBudget true (24 * children.length) b) ivsm hne hb hchildren hdata
    hpcm hrunm (by simpa only [State.spAligned, hspm] using hsp) rfl h19m h20m h23m hvm hclm
  dsimp only at htail
  refine SepWP.mono (SepWP.weaken_pre ?_ htail) ?_ ?_
  · rw [hspm]
    sep_entail
  · intro sf R hpcf hrunf hf
    rcases hf with ⟨hspf, hcsf, hprocf, copies, hcopies, hR⟩
    have hproc : MallocngProcPreserved s0 sf := by
      have hprocm := haccount.1
      unfold MallocngProcPreserved at *
      simp_all
    refine ⟨by simpa only [hspm] using hspf, hcsf, hproc,
      sm.readReg64 .x0, copies, hdata, halign, hwrap, hcopies, Entails.trans hR ?_⟩
    have henv := heapVecU8_postEnv_trans J γ
      (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl)))
      tp brkStart (nestedInputBudget (children.map Prod.fst)
        (mallocngAllocBudget true (24 * children.length) b)) ivs ivsm s0 sm sf hno
    rw [hspm]
    exact sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
      (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
        (sepConj_mono_left henv)))))))
  · intro sf R hs ho
    simp only [satisfies_pure_sepConj] at ho ⊢
    refine ⟨Or.inr ?_, ho.2⟩
    simpa only [List.length_map] using nestedInputLoopOom_prefix hsteps ho.1

end CaseStudies.AlloyRlp.Proofs
