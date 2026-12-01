module

public import CaseStudies.AlloyRlp.Proofs.TierCResourceMonotonicity

public import CaseStudies.AlloyRlp.Proofs.NestedVecLoopReviewed
public import CaseStudies.AlloyRlp.Proofs.NestedVecShortEntry

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Common actual canonical outer header entry, before the first child call. -/
def NestedVecHeaderEntry [RlpTierCHeapPlaced] (s0 : State) (bytes : List UInt8)
    (p out : BitVec 64) (off size suffix : Nat) : Prop :=
  SepWP (nestedPurePC13.rebase nestedPl13.base (fun _ => none)) (nestedPl13.base + 396#64) s0
    (inputBytes p bytes ∗ memRegion (s0.sp - 160#64) 160)
    (sepPost (fun sf => nestedVecEntryRegs s0 sf out bytes.length suffix)
      (inputBytes p bytes ∗
        nestedVecLoopLocals (s0.sp - 160#64) (p + BitVec.ofNat 64 off) 8#64 0 0 size ∗
        memRegion (s0.sp - 160#64) 8 ∗ memRegion (s0.sp - 112#64) 32 ∗
        nestedVecSaved (s0.sp - 160#64) s0))

/-- Compose an actual, allocation-free canonical outer header entry with the
complete arbitrary child loop and exact reviewed success output through RET.
Header entry proofs supply henter from their real instruction paths. -/
theorem nestedVec_header_loop_success [RlpTierCHeapPlaced] (h : HeapContext)
    (hAlloc : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl → AllocatorContract h.iface (tierCAllocatorPlacement mpl))
    (s0 : State) (bytes preBytes payload suffix : List UInt8) (values : List (List UInt8))
    (p out : BitVec 64) (off : Nat) (hoff : preBytes.length = off)
    (hbytes : bytes = preBytes ++ (payload ++ suffix))
    (hi : decodeVecU8Items payload.length payload = .ok values) (hne : payload ≠ [])
    (hb : bytes.length < 2^64) (hsp : s0.spAligned = true) (hfit : TierCHeapResourcesFit h (off + payload.length) s0)
    (henter : NestedVecHeaderEntry s0 bytes p out off payload.length suffix.length)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem) :
    let A := mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
    let budget := nestedVecRunBudget 0 values h.budget
    SepWP (nestedPC13.rebase nestedPl13.base (fun _ => none)) (s0.readReg64 .lr) s0
      (inputBytes p bytes ∗ memRegion (s0.sp - 1408#64) 1408 ∗ memRegion out 40 ∗
        MallocngEnv h.iface h.γ A h.tp h.brkStart h.budget h.dynamicIvs s0)
      (fun sf Q => sf.readReg64 .x0 = 0#64 ∧ sf.sp = s0.sp ∧
        CalleeSavedPreserved s0 sf ∧ MallocngProcPreserved s0 sf ∧
        (Q ⊢ inputBytes p bytes ∗ memRegion (s0.sp - 1408#64) 1408 ∗
          tierCNestedOutput h bytes.length out ⟨values, off + payload.length, 0⟩ budget ∗
          MallocngPostEnv h.iface h.γ A h.tp h.brkStart budget h.dynamicIvs s0 sf))
      (fun sf => ⌜NestedVecLoopOom s0 sf⌝) := by
  dsimp only
  have hlen : bytes.length = off + payload.length + suffix.length := by simp [hbytes, hoff]; omega
  have hinput : inputBytes p bytes = inputBytes p preBytes ∗ inputBytes (p + BitVec.ofNat 64 off) payload ∗
      inputBytes (p + BitVec.ofNat 64 off + BitVec.ofNat 64 payload.length) suffix := by
    simp only [hbytes, inputBytes, List.map_append, pointsToBytesRO_append, List.length_map, hoff]
  have he := SepWP.lift_noSyscalls
    (prog := nestedPC13.rebase nestedPl13.base (fun _ => none))
    (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _)
    henter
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
      MallocngEnv h.iface h.γ (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement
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
    have hl := nestedVec_loop_reviewed_success h hAlloc (off + payload.length) s0 s0 sm payload.length payload values hi
      (p + BitVec.ofNat 64 off) out bytes.length suffix.length hfit hne (by omega) (by omega)
      (by omega) hpcm hrunm hspal (by rw [hspm, hfpm]; bv_arith) h19m h20m h21m h22m h27m h28m hvecm hclm
    dsimp only at hl
    refine SepWP.mono (SepWP.weaken_pre ?_ (heapVecU8_frame hl
      (F := inputBytes p preBytes ∗ inputBytes (p + BitVec.ofNat 64 off + BitVec.ofNat 64 payload.length) suffix))) ?_ ?_
    · rw [hinput, hscratch, hspm,
        ← heapVecU8_env_prefix h.iface h.γ _ h.tp h.brkStart h.budget h.dynamicIvs s0 sm hprocm hvm.2.2.1]
      have hs : s0.sp - 160#64 + 48#64 = s0.sp - 112#64 := by bv_arith
      rw [hs]
      sep_entail
    · intro sf Q hpcf hrunf hf
      rcases hf with ⟨Q', ⟨h0f, hspf, hcsf, hprocf, hQ'⟩, hQ⟩
      have hproc : MallocngProcPreserved s0 sf := by unfold MallocngProcPreserved at *; simp_all
      refine ⟨h0f, by rw [hspm] at hspf; bv_arith, hcsf, hproc, Entails.trans hQ ?_⟩
      apply Entails.trans (sepConj_mono_left hQ')
      rw [heapVecU8_postEnv_prefix h.iface h.γ _ h.tp h.brkStart
        (nestedVecRunBudget 0 values h.budget) h.dynamicIvs s0 sm sf hvm.2.1,
        hspm]
      have hused : bytes.length - suffix.length = off + payload.length := by omega
      rw [hused, memRegion_split_sub s0.sp 1408 1248 160, hinput, hscratch, hspm]
      have hw := tierCNestedOutput_mono (h) (off + payload.length) bytes.length out
        ⟨values, off + payload.length, 0⟩ (nestedVecRunBudget 0 values h.budget) (by omega)
      let F : SepProp := inputBytes (p + BitVec.ofNat 64 off) payload ∗
        memRegion (s0.sp - 160#64) 160 ∗ memRegion (s0.sp - 384#64) 224 ∗
        stackFrameAt (s0.sp - 160#64 - 224#64) mallocngStackBytes ∗
        MallocngPostEnv h.iface h.γ
          (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl)))
          h.tp h.brkStart (nestedVecRunBudget 0 values h.budget) h.dynamicIvs s0 sf ∗
        inputBytes p preBytes ∗ inputBytes (p + BitVec.ofNat 64 off + BitVec.ofNat 64 payload.length) suffix
      refine Entails.trans (Q := tierCNestedOutput (h) (off + payload.length) out
        ⟨values, off + payload.length, 0⟩ (nestedVecRunBudget 0 values h.budget) ∗ F)
        (by dsimp only [F]; sep_entail) ?_
      exact Entails.trans (sepConj_mono_left hw) (by dsimp only [F]; sep_entail)

    · intro sf Q _ hoom
      simp only [satisfies_pure_sepConj] at hoom ⊢
      exact ⟨nestedVecLoopOom_prefix
        (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _) rfl hsteps hoom.1, hoom.2⟩


end CaseStudies.AlloyRlp.Proofs
