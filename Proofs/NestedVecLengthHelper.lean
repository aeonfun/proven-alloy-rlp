module

public import CaseStudies.AlloyRlp.Proofs.NestedVecInputModel
public import CaseStudies.AlloyRlp.Proofs.NestedVecLengthCopiedReturn

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- The helper's saved frame becomes ordinary allocator scratch on return.
The unused lower 96 bytes remain owned throughout wrapper cleanup. -/
theorem nestedLength_helper_scratch (sp : BitVec 64) :
    memRegion (sp - 96#64) 96 ∗ stackFrameAt (sp - 96#64) mallocngStackBytes =
      stackFrameAt sp mallocngStackBytes ∗ memRegion (sp - 1120#64) 96 := by
  have hfirst : memRegion (sp - 96#64) 96 ∗
      stackFrameAt (sp - 96#64) mallocngStackBytes = stackFrameAt sp 1120 := by
    rw [show (1120 : Nat) = 96 + 1024 by decide, stackFrameAt_split sp 96 1024,
      stackFrameAt_eq_memRegion sp 96 (by decide)]
  rw [hfirst, show (1120 : Nat) = 1024 + 96 by decide,
    stackFrameAt_split sp 1024 96,
    stackFrameAt_eq_memRegion (sp - 1024#64) 96 (by decide)]
  have ha : sp - 1024#64 - 96#64 = sp - 1120#64 := by bv_arith
  rw [ha]

/-- Actual cross-block owned-copy helper call, followed by the entire length
pass and all frees through wrapper RET. The only possible terminal OOM is
the precise initial/later-child helper outcome, retained for later exclusion. -/
theorem nestedVec_length_helper_return [RlpTierCHeapPlaced] {J : MallocngIface}
    (hAlloc : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl → AllocatorContract J (tierCAllocatorPlacement mpl)) (γ : GhostName)
    (entry s0 : State) (children : List (List UInt8 × BitVec 64))
    (borrowed tp brkStart : BitVec 64) (b : MallocngBudget)
    (ivs : List (BitVec 64 × Nat))
    (hne : children ≠ []) (hb : 24 * children.length < 2^63)
    (hmax : 24 * children.length ≤ MallocngMaxAllocSize)
    (hchildren : ∀ child ∈ children, child.1.length < 2^63 ∧
      child.1.length ≤ MallocngMaxAllocSize ∧ byteListPayloadLength child.1 < 2^64)
    (hpay : nestedListPayloadLength (children.map Prod.fst) < 2^64)
    (hpc : s0.pc = nestedPl9.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hx0 : s0.readReg64 .x0 = s0.sp + 8#64)
    (hx1 : s0.readReg64 .x1 = borrowed)
    (hx2 : s0.readReg64 .x2 = BitVec.ofNat 64 children.length)
    (hlr : s0.readReg64 .lr = nestedPl18.base + 36#64)
    (hstable : nestedLengthHighStable entry s0)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem) :
    let A := mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
    let b' := nestedInputReleasedBudget (children.map Prod.fst) b
    SepWP (nestedPC18.rebase nestedPl18.base (fun _ => none)) (entry.readReg64 .lr) s0
      ((memRegion (s0.sp - 96#64) 96 ∗ nestedInputBorrowed borrowed children ∗
        memRegion (s0.sp + 8#64) 24 ∗ MallocngEnv J γ A tp brkStart b ivs s0 ∗
        stackFrameAt (s0.sp - 96#64) mallocngStackBytes) ∗
        memRegion s0.sp 8 ∗ nestedLengthSavedTail s0.sp entry)
      (fun sf Q => sf.readReg64 .x0 = BitVec.ofNat 64
          (headerLength ⟨true, nestedListPayloadLength (children.map Prod.fst)⟩ +
            nestedListPayloadLength (children.map Prod.fst)) ∧
        sf.sp = s0.sp + 80#64 ∧ CalleeSavedPreserved entry sf ∧ MallocngProcPreserved s0 sf ∧
        (Q ⊢ nestedInputBorrowed borrowed children ∗ memRegion s0.sp 80 ∗
          memRegion (s0.sp - 96#64) 96 ∗
          MallocngPostEnv J γ A tp brkStart b' ivs s0 sf ∗
          stackFrameAt (s0.sp - 96#64) mallocngStackBytes))
      (fun sf => ⌜NestedInputHelperOom (children.map Prod.fst) b s0 sf⌝) := by
  dsimp only
  have hcall := nestedInput_complete_nonempty hAlloc γ s0 children (s0.sp + 8#64)
    borrowed tp brkStart b ivs hne hb hmax
    (fun child hc => ⟨(hchildren child hc).1, (hchildren child hc).2.1⟩)
    hpc hrun hsp hx0 hx1 hx2 hcl
  dsimp only at hcall
  rw [hlr] at hcall
  have hcall' : SepWP (nestedPC18.rebase nestedPl18.base (fun _ => none)) _ _ _ _ _ :=
    MultiPlacedLib.sepWP_of_other_block (j := 9) (by decide) hcl hcall
  apply MultiPlacedLib.seq_codeLoaded (mid := nestedPl18.base + 36#64) hcl
  refine heapVecU8_seq_frame hcall' ?_
  intro sm Q hpcm hrunm hm
  rcases hm with ⟨hspm, hcsm, hprocm, data, copies, hdata, halign, hwrap, hcopies, hQ⟩
  have hlen : copies.length = children.length := by
    have he := congrArg List.length hcopies
    simpa only [List.length_map] using he
  have hcopiesne : copies ≠ [] := by
    intro he
    have hp := List.length_pos_iff.mpr hne
    simp only [he, List.length_nil] at hlen
    omega
  have hcopymem : ∀ child ∈ copies, child.1 ∈ children.map Prod.fst := by
    intro child hc
    rw [← hcopies]
    exact List.mem_map.mpr ⟨child, hc, rfl⟩
  have hnum : ∀ child ∈ copies,
      child.1.length < 2^64 ∧ byteListPayloadLength child.1 < 2^64 := by
    intro child hc
    obtain ⟨orig, ho, he⟩ := List.mem_map.mp (hcopymem child hc)
    have hn := hchildren orig ho
    rw [he] at hn
    exact ⟨by omega, hn.2.2⟩
  have hhigh : nestedLengthHighStable entry sm := by
    unfold nestedLengthHighStable CalleeSavedPreserved MallocngProcPreserved at *
    simp_all
  apply SepWP.weaken_pre (sepConj_mono_left hQ)
  wp_conv_pre =>
    unfold MallocngPostEnv
    simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  apply SepWP.exists_elim
  intro ivsm
  refine SepWP.weaken_pre (P' :=
    ⌜MallocngNoOrphanMappings ivs ivsm s0.mem sm.mem⌝ ∗
      (nestedLengthCopiedSaved s0.sp entry data copies.length ∗ nestedInputCopied J γ data copies ∗
        J.Block γ data (24 * copies.length) ∗
        MallocngEnv J γ (mallocngAddrsOfPlacement
          (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))) tp brkStart
          (nestedInputBudget (children.map Prod.fst) (mallocngAllocBudget true (24 * children.length) b))
          ivsm sm ∗ stackFrameAt s0.sp mallocngStackBytes ∗
        nestedInputBorrowed borrowed children ∗ memRegion (s0.sp - 1120#64) 96)) ?_ ?_
  · rw [nestedLengthCopiedSaved, hlen]
    have ha : s0.sp + 8#64 + 8#64 = s0.sp + 16#64 := by bv_arith
    have hb : s0.sp + 8#64 + 16#64 = s0.sp + 24#64 := by bv_arith
    rw [ha, hb]
    apply Entails.trans (Q :=
      (memRegion (s0.sp - 96#64) 96 ∗ stackFrameAt (s0.sp - 96#64) mallocngStackBytes) ∗
        (⌜MallocngNoOrphanMappings ivs ivsm s0.mem sm.mem⌝ ∗
          nestedInputBorrowed borrowed children ∗ nestedInputCopied J γ data copies ∗
          (s0.sp + 8#64) ↦₆₄ BitVec.ofNat 64 children.length ∗
          (s0.sp + 16#64) ↦₆₄ data ∗ (s0.sp + 24#64) ↦₆₄ BitVec.ofNat 64 children.length ∗
          J.Block γ data (24 * children.length) ∗
          MallocngEnv J γ (mallocngAddrsOfPlacement
            (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))) tp brkStart
            (nestedInputBudget (children.map Prod.fst) (mallocngAllocBudget true (24 * children.length) b))
            ivsm sm ∗ memRegion s0.sp 8 ∗ nestedLengthSavedTail s0.sp entry)) (by sep_entail)
    rw [nestedLength_helper_scratch]
    sep_entail
  apply SepWP.pure_elim
  intro hno
  apply SepWP.done hpcm hrunm
  intro hclm
  have htail := nestedVec_length_copied_return hAlloc γ entry sm copies data tp brkStart
    (nestedInputBudget (children.map Prod.fst) (mallocngAllocBudget true (24 * children.length) b))
    ivsm hcopiesne (by omega) hnum (by simpa only [hcopies] using hpay)
    (by simp only [MallocngFreeableBlock, hdata, ↓reduceIte, hlen]; exact ⟨halign, hwrap⟩)
    hdata hpcm hrunm (by simpa only [State.spAligned, hspm] using hsp) hhigh hclm
  dsimp only at htail
  refine SepWP.mono (SepWP.weaken_pre ?_ (heapVecU8_frame htail
    (F := nestedInputBorrowed borrowed children ∗ memRegion (s0.sp - 1120#64) 96))) ?_
    (by wp_close_oom_default)
  · rw [hspm]
    sep_entail
  · intro sf R hpcf hrunf hf
    rcases hf with ⟨_, ⟨h0f, hspf, hcsf, hprocf, hR⟩, hframe⟩
    have hproc : MallocngProcPreserved s0 sf := by
      unfold MallocngProcPreserved at *
      simp_all
    refine ⟨by simpa only [hcopies] using h0f, by simpa only [hspm] using hspf,
      hcsf, hproc, Entails.trans hframe ?_⟩
    apply Entails.trans (sepConj_mono_left hR)
    have henv := heapVecU8_postEnv_trans J γ
      (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl)))
      tp brkStart (mallocngFreeBudget false (24 * copies.length)
        (nestedInputFreeBudget (copies.map Prod.fst)
          (nestedInputBudget (children.map Prod.fst) (mallocngAllocBudget true (24 * children.length) b))))
      ivs ivsm s0 sm sf hno
    have hne' : children.map Prod.fst ≠ [] := by simpa using hne
    simp only [nestedInputReleasedBudget, hne', ↓reduceIte, List.length_map]
    rw [hcopies, hlen] at henv
    rw [hcopies, hlen, hspm]
    apply Entails.trans (Q :=
      (nestedInputBorrowed borrowed children ∗ memRegion s0.sp 80 ∗
        (stackFrameAt s0.sp mallocngStackBytes ∗ memRegion (s0.sp - 1120#64) 96)) ∗
        MallocngPostEnv J γ (mallocngAddrsOfPlacement
          (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))) tp brkStart
          (mallocngFreeBudget false (24 * children.length)
            (nestedInputFreeBudget (children.map Prod.fst)
              (nestedInputBudget (children.map Prod.fst) (mallocngAllocBudget true (24 * children.length) b))))
          ivsm sm sf) (by sep_entail)
    apply Entails.trans (sepConj_mono_right henv)
    rw [← nestedLength_helper_scratch]
    sep_entail

end CaseStudies.AlloyRlp.Proofs
