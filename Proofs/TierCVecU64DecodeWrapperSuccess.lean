module

public import CaseStudies.AlloyRlp.Proofs.TierCVecGrowthPure
public import CaseStudies.AlloyRlp.Proofs.TierCVecU64DecodeOutput

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- The distinct Tier C wrapper, its real decode_append BL, every canonical
nonempty header and complete arbitrary successful growth loop through both
frame returns. The result is the exact reviewed owned-vector output and budget. -/
theorem tierCVecU64_decode_wrapper_success_resources [RlpTierCHeapPlaced] (h : HeapContext)
    (hAlloc : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl → AllocatorContract h.iface (tierCAllocatorPlacement mpl)) (s0 : State)
    (bytes pre payload suffix : List UInt8) (header : Header) (off : Nat) (values : List Nat)
    (p out : BitVec 64)
    (hbytes : bytes = pre ++ (payload ++ suffix)) (hoff : pre.length = off)
    (hsize : header.payloadLength = payload.length)
    (hh : decodeHeader bytes = .ok (header, off)) (hl : header.list = true)
    (ho : decodeUIntItems 8 payload.length payload = .ok values) (hne : values ≠ [])
    (hb : bytes.length < 2^64) (hfit : TierCFundingResourcesFit h (tierCU64DecodeFundingProfile (off + payload.length)) s0)
    (hpc : s0.pc = nestedPl12.base) (hrun : s0.status = .Running) (hsp : s0.spAligned = true)
    (hx0 : s0.readReg64 .x0 = p) (hx1 : s0.readReg64 .x1 = BitVec.ofNat 64 bytes.length)
    (hx2 : s0.readReg64 .x2 = out)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem) :
    let A := mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
    let budget := tierCU64AppendRunBudget 0 [] values h.budget
    let result : HeapResult := ⟨(values.map wordLE).flatten, values.length, off + payload.length, 0⟩
    SepWP (nestedPC12.rebase nestedPl12.base (fun _ => none)) (s0.readReg64 .lr) s0
      (memRegion (s0.sp - 1360#64) 1360 ∗ inputBytes p bytes ∗ memRegion out 40 ∗
        MallocngEnv h.iface h.γ A h.tp h.brkStart h.budget h.dynamicIvs s0)
      (fun sf Q => sf.readReg64 .x0 = 0#64 ∧ sf.sp = s0.sp ∧
        CalleeSavedPreserved s0 sf ∧ MallocngProcPreserved s0 sf ∧
        (Q ⊢ inputBytes p bytes ∗ memRegion (s0.sp - 1360#64) 1360 ∗
          tierCFreshOutput h bytes.length 8 8 out result
            (tierCVecCapacity 4 0 values.length) budget ∗
          MallocngPostEnv h.iface h.γ A h.tp h.brkStart budget h.dynamicIvs s0 sf))
      (fun sf => ⌜TierCU64AppendResourceOom h.iface h.γ h.tp h.brkStart 0 [] values h.budget s0 sf⌝) := by
  dsimp only
  have hlength : bytes.length = off + payload.length + suffix.length := by
    simp only [hbytes, List.length_append, hoff]; omega
  have hpay : payload ≠ [] := by
    intro he; rw [he, List.length_nil, decodeUIntItems] at ho
    exact hne (Except.ok.inj ho).symm
  have hvlen := heap_items_length 8 payload.length payload values ho
  have hcapbounds := tierCVecCapacity_fresh_bounds 4 (by decide) values.length
  have hcap : 8 * tierCVecCapacity 4 0 values.length < 2^63 := by
    have hm := hfit.1
    change 16 * (off + payload.length) + 32 ≤ 0x7fffffffffffeffe at hm
    omega
  have hbudget := tierCU64AppendRunBudget_reviewed_post h bytes.length values (by omega)
  have he := SepWP.lift_noSyscalls
    (prog := nestedPC12.rebase nestedPl12.base (fun _ => none))
    (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _)
    (pure_tierCVecU64_wrapper_enter s0 p out bytes.length hpc hrun hsp hx0 hx1 hx2)
  apply MultiPlacedLib.seq_codeLoaded (mid := nestedMpl.base 0) hcl
  refine SepWP.weaken_pre ?_ (heapVecU8_seq_frame
    (F := memRegion (s0.sp - 1360#64) 1248 ∗ inputBytes p bytes ∗ memRegion out 40 ∗
      MallocngEnv h.iface h.γ (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement
        (tierCAllocatorPlacement nestedMpl))) h.tp h.brkStart h.budget h.dynamicIvs s0)
    (SepWP.mono (heapVecU8_with_steps he) (fun _ _ _ _ hp => hp) (by wp_close_oom_default)) ?_)
  · rw [memRegion_split_sub s0.sp 1360 1248 112]
    sep_entail
  · intro sm Q hpcm hrunm hm
    rcases hm with ⟨hsteps, hvm, ⟨hspm, hfpm, hlrm, h0m, h1m, h2m, h19m, h20m, hstablem⟩, hQ⟩
    have hprocm : MallocngProcPreserved s0 sm := hstablem.2.2.2.2.2.2.2.2
    have hfitsm : TierCFundingResourcesFit h (tierCU64DecodeFundingProfile (off + payload.length)) sm := by
      simpa only [TierCFundingResourcesFit, hvm.2.1, hvm.2.2.2.2.1] using hfit
    apply SepWP.done hpcm hrunm
    intro hclm
    have hc := tierCVecU64_append_header_success_resources h hAlloc (off + payload.length) sm bytes pre payload suffix header off
      values 0 [] (s0.sp - 72#64) (s0.sp - 112#64) p (s0.sp - 96#64) 8#64
      hbytes hoff hsize hh hl ho hpay hb rfl (by omega) hfitsm (by simp [tierCVecCapacity])
      hpcm hrunm (by unfold State.spAligned at *; rw [hspm]; bv_arith) h0m h1m h2m hclm
    dsimp only at hc
    rw [hlrm] at hc
    have hc' : SepWP (nestedPC12.rebase nestedPl12.base (fun _ => none)) _ _ _ _ _ :=
      MultiPlacedLib.sepWP_of_other_block (j := 0) (by decide) hclm hc
    apply MultiPlacedLib.seq_codeLoaded (mid := nestedPl12.base + 60#64) hclm
    refine SepWP.weaken_pre ?_ (heapVecU8_seq_frame
      (F := tierCU64WrapperSaved (s0.sp - 112#64) s0 ∗ memRegion out 40)
      (SepWP.mono (heapVecU8_with_steps hc') (fun _ _ _ _ hp => hp)
        (fun sf R _ he => by
          simp only [satisfies_pure_sepConj] at he ⊢
          exact ⟨tierCU64AppendResourceOom_prefix
            (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _) rfl hsteps he.1, he.2⟩)) ?_)
    · apply Entails.trans (sepConj_mono_left hQ)
      rw [← heapVecU8_env_prefix h.iface h.γ _ h.tp h.brkStart h.budget h.dynamicIvs s0 sm hprocm hvm.2.2.1, hspm]
      simp only [tierCU64GrowOld, tierCVecCapacity, ↓reduceIte, Nat.zero_mul, emp_sepConj, sepConj_emp]
      sep_entail
    · intro sr R hpcr hrunr hr
      rcases hr with ⟨hcallsteps, hspr, hcsr, hprocr, data, hwfr, hR⟩
      have h19r : sr.readReg64 .x19 = out := hcsr.1.trans h19m
      have h20r : sr.readReg64 .x20 = BitVec.ofNat 64 bytes.length := hcsr.2.1.trans h20m
      have hfpr : sr.readReg64 .fp = sr.sp + 64#64 := by
        have heq := hcsr.2.2.2.2.2.2.2.2.2.2.1
        rw [heq, hfpm, hspr, hspm]; bv_arith
      have hstabler : heapU64FinishStable s0 sr := by
        unfold CalleeSavedPreserved heapU64FinishStable at *
        unfold MallocngProcPreserved at *
        simp_all
      apply SepWP.done hpcr hrunr
      intro hclr
      have ht := SepWP.lift_noSyscalls
        (prog := nestedPC12.rebase nestedPl12.base (fun _ => none))
        (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _)
        (pure_tierCVecU64_wrapper_return s0 sr (p + BitVec.ofNat 64 (off + payload.length)) out data
          (tierCVecCapacity 4 0 values.length) values.length bytes.length suffix.length
          (values.map wordLE).flatten (by omega) (by omega) hpcr hrunr
          (by unfold State.spAligned at *; rw [hspr, hspm]; bv_arith) h19r h20r hfpr hstabler)
      have ht' : SepWP _ _ _ _
          (sepPost (fun sf => ProofLib.NonSyscallPreserved sr sf ∧ sf.readReg64 .x0 = 0#64 ∧
            sf.sp = sr.sp + 112#64 ∧ CalleeSavedPreserved s0 sf ∧ MallocngProcPreserved sr sf)
            (memRegion sr.sp 112 ∗ pointsToBytes out ((heapRecord data.toNat
              (tierCVecCapacity 4 0 values.length)
              ⟨(values.map wordLE).flatten, values.length, bytes.length - suffix.length, 0⟩).map UInt8.toBitVec))) :=
        SepWP.mono ht (fun _ _ _ _ hp => ⟨⟨hp.1, hp.2.1⟩, hp.2.2⟩)
      refine SepWP.mono (SepWP.weaken_pre ?_ (SepWP.frame_sepPost ht'
        (F := inputBytes p bytes ∗ memRegion (s0.sp - 1360#64) 1248 ∗
          (MallocngInitBlock h.iface h.γ).interp data
            (8 * tierCVecCapacity 4 0 values.length, tierCU64AppendValueBytes values) ∗
          MallocngPostEnv h.iface h.γ (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement
            (tierCAllocatorPlacement nestedMpl))) h.tp h.brkStart (tierCU64AppendRunBudget 0 [] values h.budget)
            h.dynamicIvs s0 sr))) ?_ (by wp_close_oom_default)
      · apply Entails.trans (sepConj_mono_left hR)
        rw [heapVecU8_postEnv_prefix h.iface h.γ _ h.tp h.brkStart
          (tierCU64AppendRunBudget 0 [] values h.budget) h.dynamicIvs s0 sm sr hvm.2.1, hspr, hspm]
        simp only [Nat.zero_add, List.nil_append]
        sep_entail
      · intro sf S hpcf hrunf hf
        rcases hf with ⟨⟨hvmf, h0f, hspf, hcsf, hprocf⟩, hS⟩
        have hproc : MallocngProcPreserved s0 sf := by unfold MallocngProcPreserved at *; simp_all
        refine ⟨h0f, by rw [hspr, hspm] at hspf; bv_arith, hcsf, hproc, Entails.trans hS ?_⟩
        have houtput := tierCVecU64_decode_output h bytes.length values data out
          (tierCVecCapacity 4 0 values.length) (off + payload.length)
          (tierCU64AppendRunBudget 0 [] values h.budget) hne rfl hcap
          (by simpa only [Nat.zero_add, List.nil_append] using hwfr) hbudget
        have henv := heapVecU8_postEnv_resume h.iface h.γ
          (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl)))
          h.tp h.brkStart (tierCU64AppendRunBudget 0 [] values h.budget) h.dynamicIvs s0 sr sf hprocf
          hvmf.2.2.1 hvmf.2.1
        have hconsumed : bytes.length - suffix.length = off + payload.length := by omega
        rw [hconsumed, hspr, hspm, memRegion_split_sub s0.sp 1360 1248 112]
        refine Entails.trans ?_ (Entails.trans (sepConj_mono_right
          (P := inputBytes p bytes ∗ memRegion (s0.sp - 1360#64) 1248 ∗ memRegion (s0.sp - 112#64) 112)
          (sepConj_mono houtput henv)) ?_)
        all_goals
          try dsimp only [MallocngInitBlock]
          sep_entail

/-- Previous internal outcome follows by forgetting the exact accepted-prefix resources. -/
theorem tierCVecU64_decode_wrapper_success [RlpTierCHeapPlaced] (h : HeapContext)
    (hAlloc : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl → AllocatorContract h.iface (tierCAllocatorPlacement mpl)) (s0 : State)
    (bytes pre payload suffix : List UInt8) (header : Header) (off : Nat) (values : List Nat)
    (p out : BitVec 64)
    (hbytes : bytes = pre ++ (payload ++ suffix)) (hoff : pre.length = off)
    (hsize : header.payloadLength = payload.length)
    (hh : decodeHeader bytes = .ok (header, off)) (hl : header.list = true)
    (ho : decodeUIntItems 8 payload.length payload = .ok values) (hne : values ≠ [])
    (hb : bytes.length < 2^64) (hfit : TierCFundingResourcesFit h (tierCU64DecodeFundingProfile (off + payload.length)) s0)
    (hpc : s0.pc = nestedPl12.base) (hrun : s0.status = .Running) (hsp : s0.spAligned = true)
    (hx0 : s0.readReg64 .x0 = p) (hx1 : s0.readReg64 .x1 = BitVec.ofNat 64 bytes.length)
    (hx2 : s0.readReg64 .x2 = out)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem) :
    let A := mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
    let budget := tierCU64AppendRunBudget 0 [] values h.budget
    let result : HeapResult := ⟨(values.map wordLE).flatten, values.length, off + payload.length, 0⟩
    SepWP (nestedPC12.rebase nestedPl12.base (fun _ => none)) (s0.readReg64 .lr) s0
      (memRegion (s0.sp - 1360#64) 1360 ∗ inputBytes p bytes ∗ memRegion out 40 ∗
        MallocngEnv h.iface h.γ A h.tp h.brkStart h.budget h.dynamicIvs s0)
      (fun sf Q => sf.readReg64 .x0 = 0#64 ∧ sf.sp = s0.sp ∧
        CalleeSavedPreserved s0 sf ∧ MallocngProcPreserved s0 sf ∧
        (Q ⊢ inputBytes p bytes ∗ memRegion (s0.sp - 1360#64) 1360 ∗
          tierCFreshOutput h bytes.length 8 8 out result
            (tierCVecCapacity 4 0 values.length) budget ∗
          MallocngPostEnv h.iface h.γ A h.tp h.brkStart budget h.dynamicIvs s0 sf))
      (fun sf => ⌜TierCU64AppendLoopOom s0 sf⌝) := by
  dsimp only
  refine SepWP.mono (tierCVecU64_decode_wrapper_success_resources h hAlloc s0 bytes pre payload suffix header off values p out hbytes hoff hsize hh hl ho hne hb hfit hpc hrun hsp hx0 hx1 hx2 hcl)
    (fun _ _ _ _ hp => hp) ?_
  intro sf R hs hm
  simp only [satisfies_pure_sepConj] at hm ⊢
  exact ⟨tierCU64AppendResourceOom_forget hm.1, hm.2⟩

end CaseStudies.AlloyRlp.Proofs
