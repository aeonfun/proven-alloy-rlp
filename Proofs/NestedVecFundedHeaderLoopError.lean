module

public import CaseStudies.AlloyRlp.Proofs.TierCResourceMonotonicity

public import CaseStudies.AlloyRlp.Proofs.NestedVecHeaderLoop
public import CaseStudies.AlloyRlp.Proofs.NestedVecFundedError

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Original canonical outer header, arbitrary accepted children followed by
a malformed child, complete real cleanup and RET, with global released budget.
The actual header path is supplied by the already proved canonical entry. -/
theorem nestedVec_header_loop_error_funded [RlpTierCHeapPlaced] (h : HeapContext)
    (hAlloc : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl → AllocatorContract mallocngIface (tierCAllocatorPlacement mpl))
    (s0 : State) (bytes preBytes payload suffix : List UInt8) (e : DecodeError)
    (p out : BitVec 64) (off : Nat) (hoff : preBytes.length = off)
    (hbytes : bytes = preBytes ++ (payload ++ suffix))
    (hi : decodeVecU8Items payload.length payload = .error e) (hne : payload ≠ [])
    (hb : bytes.length < 2^64) (hin : p.toNat + bytes.length ≤ 2^64)
    (hsp : s0.spAligned = true) (hfit : TierCNestedDecodeResourcesFit h (off + payload.length) s0)
    (henter : NestedVecHeaderEntry s0 bytes p out off payload.length suffix.length)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem) :
    let A := mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
    SepWP (nestedPC13.rebase nestedPl13.base (fun _ => none)) (s0.readReg64 .lr) s0
      (inputBytes p bytes ∗ memRegion (s0.sp - 1408#64) 1408 ∗ memRegion out 40 ∗
        pointsToBytesRO (nestedMpl.ρ nestedErrorTableSym) alloyRlpTierCHeapPlacedData5 ∗
        MallocngEnv mallocngIface h.γ A h.tp h.brkStart h.budget h.dynamicIvs s0)
      (fun sf Q => sf.readReg64 .x0 = BitVec.ofNat 64 e.code ∧ sf.sp = s0.sp ∧
        CalleeSavedPreserved s0 sf ∧ MallocngProcPreserved s0 sf ∧
        ∃ budget : MallocngBudget, TierCHeapBudgetPost h bytes.length [] [] budget ∧
          (Q ⊢ inputBytes p bytes ∗ memRegion (s0.sp - 1408#64) 1408 ∗
            pointsToBytes out ((heapRecord 0 0 { error := e.code }).map UInt8.toBitVec) ∗
            pointsToBytesRO (nestedMpl.ρ nestedErrorTableSym) alloyRlpTierCHeapPlacedData5 ∗
            MallocngPostEnv mallocngIface h.γ A h.tp h.brkStart budget h.dynamicIvs s0 sf))
      := by
  dsimp only
  have hlen : bytes.length = off + payload.length + suffix.length := by simp [hbytes, hoff]; omega
  have hinput : inputBytes p bytes = inputBytes p preBytes ∗ inputBytes (p + BitVec.ofNat 64 off) payload ∗
      inputBytes (p + BitVec.ofNat 64 off + BitVec.ofNat 64 payload.length) suffix := by
    simp only [hbytes, inputBytes, List.map_append, pointsToBytesRO_append, List.length_map, hoff]
  have he := SepWP.lift_noSyscalls
    (prog := nestedPC13.rebase nestedPl13.base (fun _ => none))
    (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _) henter
  have he' : SepWP _ _ _ _
      (sepPost (fun sm => Steps (nestedPC13.rebase nestedPl13.base (fun _ => none)) s0 sm ∧
        ProofLib.NonSyscallPreserved s0 sm ∧ nestedVecEntryRegs s0 sm out bytes.length suffix.length)
        (inputBytes p bytes ∗ nestedVecLoopLocals (s0.sp - 160#64) (p + BitVec.ofNat 64 off)
          8#64 0 0 payload.length ∗ memRegion (s0.sp - 160#64) 8 ∗ memRegion (s0.sp - 112#64) 32 ∗
          nestedVecSaved (s0.sp - 160#64) s0)) :=
    SepWP.mono (heapVecU8_with_steps he) (fun _ _ _ _ hp => ⟨⟨hp.1, hp.2.1, hp.2.2.1⟩, hp.2.2.2⟩)
  apply MultiPlacedLib.seq_codeLoaded (mid := nestedPl13.base + 396#64) hcl
  refine SepWP.bind_sepPost (SepWP.mono he' (fun _ _ _ _ hp => hp) (by wp_close_oom_default))
    (F := memRegion (s0.sp - 1408#64) 1248 ∗ memRegion out 40 ∗
      pointsToBytesRO (nestedMpl.ρ nestedErrorTableSym) alloyRlpTierCHeapPlacedData5 ∗
      MallocngEnv mallocngIface h.γ (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement
        (tierCAllocatorPlacement nestedMpl))) h.tp h.brkStart h.budget h.dynamicIvs s0) ?_ ?_
  · rw [memRegion_split_sub s0.sp 1408 1248 160]
    sep_entail
  · intro sm hpcm hrunm hm
    rcases hm with ⟨hsteps, hvm, hspm, hfpm, h19m, h20m, h21m, h22m, h27m, h28m, hvecm, hprocm⟩
    apply SepWP.done hpcm hrunm
    intro hclm
    have hspal : sm.spAligned = true := by unfold State.spAligned at *; rw [hspm]; bv_arith
    have hscratch : memRegion (s0.sp - 1408#64) 1248 =
        memRegion (sm.sp - 224#64) 224 ∗ stackFrameAt (sm.sp - 224#64) mallocngStackBytes := by
      rw [hspm, stackFrameAt_eq_memRegion _ _ (by decide)]
      rw [memRegion_split (s0.sp - 1408#64) 1024 224 (by decide)]
      have h1 : s0.sp - 1408#64 + 1024#64 = s0.sp - 160#64 - 224#64 := by bv_arith
      have h2 : s0.sp - 160#64 - 224#64 - 1024#64 = s0.sp - 1408#64 := by bv_arith
      rw [h1, h2, sepConj_comm]
    have hpayfit : (p + BitVec.ofNat 64 off).toNat + payload.length ≤ 2^64 := by
      have hpos := List.length_pos_iff.mpr hne
      have hsum : p.toNat + off < 2^64 := by omega
      have hadd : (p + BitVec.ofNat 64 off).toNat = p.toNat + off := by bv_arith
      rw [hadd]; omega
    have hbudget : NestedVecBudgetState h (off + payload.length) [] h.budget := by
      simp only [NestedVecBudgetState, nestedVecOuterCount, nestedVecOuterCost, List.length_nil,
        ↓reduceIte, nestedVecChildRequests, List.map_nil, tierCBlockCount, tierCBlockCost,
        List.filter_nil, List.length_nil, List.map_nil, List.sum_nil, Nat.add_zero, Nat.le_refl, true_and]
      exact ⟨Nat.le_max_left _ _, Nat.le_max_left _ _⟩
    have hl := nestedVec_growing_error_funded h hAlloc (off + payload.length) s0 s0 payload.length payload e hi (by omega)
      sm [] (p + BitVec.ofNat 64 off) 8#64 out h.budget h.dynamicIvs hfit (by simp) (by simp)
      (by simpa using hbudget) (by simp <;> omega) (by omega) hpayfit hpcm hrunm hspal
      (by rw [hspm, hfpm]; bv_arith) h19m h20m h27m h28m hvecm hclm
      (by unfold physPlusRw; rw [hvm.2.2.2.2.1, rwBytes_congr (congrFun hvm.2.1)])
      (heapRwCover_of_perm _ _ _ h.dynamicIvs (heapRwCover_refl _ _) (congrFun hvm.2.1))
      (by simpa only [hvm.2.1] using hfit.2.2.1)
    dsimp only at hl
    simp only [List.length_nil, tierCVecCapacity, nestedDecodedChildren,
      show nestedDecodedOuterTight h.γ 8#64 0 0 = emp from rfl, ↓reduceIte, emp_sepConj] at hl
    refine SepWP.mono (SepWP.weaken_pre ?_ (heapVecU8_frame hl
      (F := inputBytes p preBytes ∗ inputBytes (p + BitVec.ofNat 64 off + BitVec.ofNat 64 payload.length) suffix))) ?_
    · rw [hinput, hscratch, hspm,
        ← heapVecU8_env_prefix mallocngIface h.γ _ h.tp h.brkStart h.budget h.dynamicIvs s0 sm hprocm hvm.2.2.1]
      have hs : s0.sp - 160#64 + 48#64 = s0.sp - 112#64 := by bv_arith
      rw [hs]
      sep_entail
    · intro sf Q hpcf hrunf hf
      rcases hf with ⟨Q', ⟨h0f, hspf, hcsf, hprocf, budget, hbudgetf, hQ'⟩, hQ⟩
      have hproc : MallocngProcPreserved s0 sf := by unfold MallocngProcPreserved at *; simp_all
      refine ⟨h0f, by rw [hspm] at hspf; bv_arith, hcsf, hproc, budget, tierCHeapBudgetPost_mono h (off + payload.length) bytes.length [] [] budget (by omega) hbudgetf, Entails.trans hQ ?_⟩
      apply Entails.trans (sepConj_mono_left hQ')
      rw [heapVecU8_postEnv_prefix mallocngIface h.γ _ h.tp h.brkStart budget h.dynamicIvs s0 sm sf hvm.2.1,
        hspm, memRegion_split_sub s0.sp 1408 1248 160, hinput, hscratch, hspm]
      sep_entail

end CaseStudies.AlloyRlp.Proofs
