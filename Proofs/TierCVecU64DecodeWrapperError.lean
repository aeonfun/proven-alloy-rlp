module

public import CaseStudies.AlloyRlp.Proofs.TierCVecU64AppendHeaderError
public import CaseStudies.AlloyRlp.Proofs.TierCVecU64AppendErrorBudget
public import CaseStudies.AlloyRlp.Proofs.TierCVecU64WrapperErrorCleanup

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

theorem tierCU64_error_table (index : Nat) (hi : index < 8) :
    heapU8ErrorCode index = scalarErrorCode index := by
  have hh : index = 0 ∨ index = 1 ∨ index = 2 ∨ index = 3 ∨ index = 4 ∨
      index = 5 ∨ index = 6 ∨ index = 7 := by omega
  rcases hh with hh | hh | hh | hh | hh | hh | hh | hh <;> subst index <;> decide

theorem tierCU64_cleanup_budget (values : List Nat) (b : MallocngBudget) :
    tierCU64WrapperCleanupBudget (tierCVecCapacity 4 0 values.length)
      (tierCU64AppendRunBudget 0 [] values b) = tierCU64AppendReleasedBudget values b := by
  have hc := tierCVecCapacity_fresh_bounds 4 (by decide) values.length
  by_cases hz : values = []
  · simp [hz, tierCU64WrapperCleanupBudget, tierCU64AppendReleasedBudget, tierCVecCapacity]
  · have hlen : values.length ≠ 0 := by simpa using hz
    have hcap : tierCVecCapacity 4 0 values.length ≠ 0 := by omega
    simp only [tierCU64WrapperCleanupBudget, tierCU64AppendReleasedBudget, hcap, hz, ↓reduceIte]

/-- Original u64 wrapper, real append BL and arbitrary malformed list payload
through all successful growth, current-capacity stock free, error stores and
both complete frame returns. The post uses the unchanged reviewed error budget. -/
theorem tierCVecU64_decode_wrapper_error_resources [RlpTierCHeapPlaced] (h : HeapContext)
    (hAlloc : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl → AllocatorContract h.iface (tierCAllocatorPlacement mpl)) (s0 : State)
    (bytes pre payload suffix : List UInt8) (header : Header) (off : Nat) (e : DecodeError)
    (p out : BitVec 64)
    (hbytes : bytes = pre ++ (payload ++ suffix)) (hoff : pre.length = off)
    (hsize : header.payloadLength = payload.length)
    (hh : decodeHeader bytes = .ok (header, off)) (hl : header.list = true)
    (he : decodeUIntItems 8 payload.length payload = .error e)
    (hb : bytes.length < 2^64) (hin : p.toNat + bytes.length ≤ 2^64)
    (hsps : 1360 ≤ s0.sp.toNat) (hfit : TierCFundingResourcesFit h (tierCU64DecodeFundingProfile (off + payload.length)) s0)
    (hpc : s0.pc = nestedPl12.base) (hrun : s0.status = .Running) (hsp : s0.spAligned = true)
    (hx0 : s0.readReg64 .x0 = p) (hx1 : s0.readReg64 .x1 = BitVec.ofNat 64 bytes.length)
    (hx2 : s0.readReg64 .x2 = out)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem) :
    let A := mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
    let values := tierCU64AppendAccepted payload.length payload
    let budget := tierCU64AppendReleasedBudget values h.budget
    SepWP (nestedPC12.rebase nestedPl12.base (fun _ => none)) (s0.readReg64 .lr) s0
      (memRegion (s0.sp - 1360#64) 1360 ∗ inputBytes p bytes ∗ memRegion out 40 ∗
        pointsToBytesRO (nestedMpl.ρ tierCU64ErrorTableSym) alloyRlpTierCHeapPlacedData4 ∗
        MallocngEnv h.iface h.γ A h.tp h.brkStart h.budget h.dynamicIvs s0)
      (fun sf Q => sf.readReg64 .x0 = BitVec.ofNat 64 e.code ∧ sf.sp = s0.sp ∧
        CalleeSavedPreserved s0 sf ∧ MallocngProcPreserved s0 sf ∧
        (Q ⊢ inputBytes p bytes ∗ memRegion (s0.sp - 1360#64) 1360 ∗
          tierCFreshOutput h bytes.length 8 8 out { error := e.code } 0 budget ∗
          pointsToBytesRO (nestedMpl.ρ tierCU64ErrorTableSym) alloyRlpTierCHeapPlacedData4 ∗
          MallocngPostEnv h.iface h.γ A h.tp h.brkStart budget h.dynamicIvs s0 sf))
      (fun sf => ⌜TierCU64AppendResourceOom h.iface h.γ h.tp h.brkStart 0 [] (tierCU64AppendAccepted payload.length payload) h.budget s0 sf⌝) := by
  dsimp only
  let values := tierCU64AppendAccepted payload.length payload
  let before := tierCU64AppendRunBudget 0 [] values h.budget
  let budget := tierCU64AppendReleasedBudget values h.budget
  have hlength : bytes.length = off + payload.length + suffix.length := by
    simp only [hbytes, List.length_append, hoff]; omega
  have hvlen : values.length ≤ payload.length := tierCU64AppendAccepted_length payload.length payload
  have hcapbounds := tierCVecCapacity_fresh_bounds 4 (by decide) values.length
  have hcap : tierCVecCapacity 4 0 values.length < 2^64 := by
    have hm := hfit.1
    change 16 * (off + payload.length) + 32 ≤ 0x7fffffffffffeffe at hm
    omega
  have hbudget := tierCU64AppendErrorBudget_reviewed_post h bytes.length payload.length payload (by omega)
  have hentry := SepWP.lift_noSyscalls
    (prog := nestedPC12.rebase nestedPl12.base (fun _ => none))
    (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _)
    (pure_tierCVecU64_wrapper_enter s0 p out bytes.length hpc hrun hsp hx0 hx1 hx2)
  apply MultiPlacedLib.seq_codeLoaded (mid := nestedMpl.base 0) hcl
  refine SepWP.weaken_pre ?_ (heapVecU8_seq_frame
    (F := memRegion (s0.sp - 1360#64) 1248 ∗ inputBytes p bytes ∗ memRegion out 40 ∗
      pointsToBytesRO (nestedMpl.ρ tierCU64ErrorTableSym) alloyRlpTierCHeapPlacedData4 ∗
      MallocngEnv h.iface h.γ (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement
        (tierCAllocatorPlacement nestedMpl))) h.tp h.brkStart h.budget h.dynamicIvs s0)
    (SepWP.mono (heapVecU8_with_steps hentry) (fun _ _ _ _ hp => hp) (by wp_close_oom_default)) ?_)
  · rw [memRegion_split_sub s0.sp 1360 1248 112]
    sep_entail
  · intro sm Q hpcm hrunm hm
    rcases hm with ⟨hsteps, hvm, ⟨hspm, hfpm, hlrm, h0m, h1m, h2m, h19m, h20m, hstablem⟩, hQ⟩
    have hprocm : MallocngProcPreserved s0 sm := hstablem.2.2.2.2.2.2.2.2
    have hfitsm : TierCFundingResourcesFit h (tierCU64DecodeFundingProfile (off + payload.length)) sm := by
      simpa only [TierCFundingResourcesFit, hvm.2.1, hvm.2.2.2.2.1] using hfit
    apply SepWP.done hpcm hrunm
    intro hclm
    have hc := tierCVecU64_append_header_error_resources h hAlloc (off + payload.length) sm bytes pre payload suffix header off
      e 0 [] (s0.sp - 72#64) (s0.sp - 112#64) p (s0.sp - 96#64) 8#64
      hbytes hoff hsize hh hl he hb hin (by rw [hspm]; bv_arith) rfl (by omega) hfitsm
      (by simp [tierCVecCapacity]) hpcm hrunm
      (by unfold State.spAligned at *; rw [hspm]; bv_arith) h0m h1m h2m hclm
    dsimp only at hc
    rw [hlrm] at hc
    have hc' : SepWP (nestedPC12.rebase nestedPl12.base (fun _ => none)) _ _ _ _ _ :=
      MultiPlacedLib.sepWP_of_other_block (j := 0) (by decide) hclm hc
    apply MultiPlacedLib.seq_codeLoaded (mid := nestedPl12.base + 60#64) hclm
    refine SepWP.weaken_pre ?_ (heapVecU8_seq_frame
      (F := tierCU64WrapperSaved (s0.sp - 112#64) s0 ∗ memRegion out 40 ∗
        pointsToBytesRO (nestedMpl.ρ tierCU64ErrorTableSym) alloyRlpTierCHeapPlacedData4)
      (SepWP.mono (heapVecU8_with_steps hc') (fun _ _ _ _ hp => hp)
        (fun sf R _ hoom => by
          simp only [satisfies_pure_sepConj] at hoom ⊢
          exact ⟨tierCU64AppendResourceOom_prefix
            (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _) rfl hsteps hoom.1, hoom.2⟩)) ?_)
    · apply Entails.trans (sepConj_mono_left hQ)
      rw [← heapVecU8_env_prefix h.iface h.γ _ h.tp h.brkStart h.budget h.dynamicIvs s0 sm hprocm hvm.2.2.1, hspm]
      simp only [tierCU64GrowOld, tierCVecCapacity, ↓reduceIte, Nat.zero_mul, emp_sepConj, sepConj_emp]
      sep_entail
    · intro sr R hpcr hrunr hr
      rcases hr with ⟨_, hspr, hcsr, hprocr, data, hwfr, index, hi, hcode, hR⟩
      have h19r : sr.readReg64 .x19 = out := hcsr.1.trans h19m
      have hfpr : sr.readReg64 .fp = sr.sp + 64#64 := by
        have heq := hcsr.2.2.2.2.2.2.2.2.2.2.1
        rw [heq, hfpm, hspr, hspm]; bv_arith
      have hstabler : heapU64FinishStable s0 sr := by
        unfold CalleeSavedPreserved heapU64FinishStable MallocngProcPreserved at *; simp_all
      have hcode' : heapU8ErrorCode index = e.code := (tierCU64_error_table index hi).trans hcode
      have herror : e.code ≠ 0 := by rw [← hcode']; exact heapU8ErrorCode_nonzero index (by omega)
      apply SepWP.weaken_pre (sepConj_mono_left hR)
      wp_conv_pre =>
        unfold MallocngPostEnv
        simp only [sepExists_sepConj_left, sepExists_sepConj_right]
      apply SepWP.exists_elim
      intro ivsr
      refine SepWP.weaken_pre (P' := ⌜MallocngNoOrphanMappings h.dynamicIvs ivsr sm.mem sr.mem⌝ ∗
        ((tierCU64WrapperErrorFrame sr.sp s0 data (tierCVecCapacity 4 0 values.length) index ∗
          tierCU64GrowOld h.iface h.γ data (tierCVecCapacity 4 0 values.length) (tierCU64AppendValueBytes values) ∗
          memRegion out 40 ∗ pointsToBytesRO (nestedMpl.ρ tierCU64ErrorTableSym) alloyRlpTierCHeapPlacedData4 ∗
          MallocngEnv h.iface h.γ (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement
            (tierCAllocatorPlacement nestedMpl))) h.tp h.brkStart before ivsr sr ∗
          stackFrameAt sr.sp mallocngStackBytes) ∗ inputBytes p bytes ∗
          memRegion (s0.sp - 1360#64) 224)) ?_ ?_
      · rw [hspr, hspm]
        simp only [Nat.zero_add, List.nil_append]
        unfold tierCU64WrapperErrorFrame
        have hs : memRegion (s0.sp - 1360#64) 1248 =
            memRegion (s0.sp - 1360#64) 224 ∗ stackFrameAt (s0.sp - 112#64) mallocngStackBytes := by
          rw [stackFrameAt_eq_memRegion _ _ (by decide)]
          change memRegion (s0.sp - 1360#64) 1248 =
            memRegion (s0.sp - 1360#64) 224 ∗ memRegion (s0.sp - 112#64 - 1024#64) 1024
          rw [show s0.sp - 112#64 - 1024#64 = s0.sp - 1136#64 by bv_arith,
            memRegion_split (s0.sp - 1360#64) 224 1024 (by decide)]
          rw [show s0.sp - 1360#64 + 224#64 = s0.sp - 1136#64 by bv_arith]
        rw [show s0.sp - 112#64 - 1248#64 = s0.sp - 1360#64 by bv_arith, hs]
        rw [memRegion_split (s0.sp - 112#64) 8 8 (by decide)]
        apply Entails.trans (sepConj_mono_left (sepConj_mono_right
          (sepConj_mono (pointsTo64_entails_memRegion _ _)
            (sepConj_mono_left (pointsTo64_entails_memRegion _ _)))))
        sep_entail
      · apply SepWP.pure_elim
        intro hno
        apply SepWP.done hpcr hrunr
        intro hclr
        have ht := tierCVecU64_wrapper_error_cleanup hAlloc h.γ s0 sr data out h.tp h.brkStart
          (tierCVecCapacity 4 0 values.length) index (tierCU64AppendValueBytes values) before ivsr
          (by omega) hcap (by simpa only [Nat.zero_add, List.nil_append] using hwfr)
          hpcr hrunr (by unfold State.spAligned at *; rw [hspr, hspm]; bv_arith) hfpr h19r hstabler hclr
        dsimp only at ht
        rw [tierCU64_cleanup_budget, hcode'] at ht
        refine SepWP.mono (SepWP.weaken_pre (by sep_entail)
          (heapVecU8_frame ht (F := inputBytes p bytes ∗ memRegion (s0.sp - 1360#64) 224))) ?_
          (by wp_close_oom_default)
        intro sf S hpcf hrunf hf
        rcases hf with ⟨S', ⟨h0f, hspf, hcsf, hprocf, hS'⟩, hS⟩
        have hproc : MallocngProcPreserved s0 sf := by unfold MallocngProcPreserved at *; simp_all
        refine ⟨h0f, by rw [hspr, hspm] at hspf; bv_arith, hcsf, hproc, Entails.trans hS ?_⟩
        apply Entails.trans (sepConj_mono_left hS')
        have henv := heapVecU8_postEnv_trans h.iface h.γ
          (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl)))
          h.tp h.brkStart budget h.dynamicIvs ivsr sm sr sf hno
        rw [heapVecU8_postEnv_prefix h.iface h.γ _ h.tp h.brkStart budget h.dynamicIvs s0 sm sf hvm.2.1] at henv
        rw [hspr, hspm] at *
        unfold tierCFreshOutput
        rw [if_pos herror]
        apply Entails.trans (Entails.pure_right hbudget (Entails.refl _))
        refine Entails.trans ?_ (Entails.trans (sepConj_mono_right
          (P := ⌜TierCHeapBudgetPost h bytes.length [] [] budget⌝ ∗
            inputBytes p bytes ∗ memRegion (s0.sp - 1360#64) 1360 ∗
            pointsToBytes out ((heapRecord 0 0 { error := e.code }).map UInt8.toBitVec) ∗
            pointsToBytesRO (nestedMpl.ρ tierCU64ErrorTableSym) alloyRlpTierCHeapPlacedData4) henv) ?_)
        all_goals
          try rw [stackFrameAt_eq_memRegion _ _ (by decide)]
          try simp only [mallocngStackBytes]
          rw [memRegion_split_sub s0.sp 1360 224 1136,
            memRegion_split (s0.sp - 1136#64) 1024 112 (by decide)]
          sep_entail

/-- Previous internal outcome follows by forgetting the exact accepted-prefix resources. -/
theorem tierCVecU64_decode_wrapper_error [RlpTierCHeapPlaced] (h : HeapContext)
    (hAlloc : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl → AllocatorContract h.iface (tierCAllocatorPlacement mpl)) (s0 : State)
    (bytes pre payload suffix : List UInt8) (header : Header) (off : Nat) (e : DecodeError)
    (p out : BitVec 64)
    (hbytes : bytes = pre ++ (payload ++ suffix)) (hoff : pre.length = off)
    (hsize : header.payloadLength = payload.length)
    (hh : decodeHeader bytes = .ok (header, off)) (hl : header.list = true)
    (he : decodeUIntItems 8 payload.length payload = .error e)
    (hb : bytes.length < 2^64) (hin : p.toNat + bytes.length ≤ 2^64)
    (hsps : 1360 ≤ s0.sp.toNat) (hfit : TierCFundingResourcesFit h (tierCU64DecodeFundingProfile (off + payload.length)) s0)
    (hpc : s0.pc = nestedPl12.base) (hrun : s0.status = .Running) (hsp : s0.spAligned = true)
    (hx0 : s0.readReg64 .x0 = p) (hx1 : s0.readReg64 .x1 = BitVec.ofNat 64 bytes.length)
    (hx2 : s0.readReg64 .x2 = out)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem) :
    let A := mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
    let values := tierCU64AppendAccepted payload.length payload
    let budget := tierCU64AppendReleasedBudget values h.budget
    SepWP (nestedPC12.rebase nestedPl12.base (fun _ => none)) (s0.readReg64 .lr) s0
      (memRegion (s0.sp - 1360#64) 1360 ∗ inputBytes p bytes ∗ memRegion out 40 ∗
        pointsToBytesRO (nestedMpl.ρ tierCU64ErrorTableSym) alloyRlpTierCHeapPlacedData4 ∗
        MallocngEnv h.iface h.γ A h.tp h.brkStart h.budget h.dynamicIvs s0)
      (fun sf Q => sf.readReg64 .x0 = BitVec.ofNat 64 e.code ∧ sf.sp = s0.sp ∧
        CalleeSavedPreserved s0 sf ∧ MallocngProcPreserved s0 sf ∧
        (Q ⊢ inputBytes p bytes ∗ memRegion (s0.sp - 1360#64) 1360 ∗
          tierCFreshOutput h bytes.length 8 8 out { error := e.code } 0 budget ∗
          pointsToBytesRO (nestedMpl.ρ tierCU64ErrorTableSym) alloyRlpTierCHeapPlacedData4 ∗
          MallocngPostEnv h.iface h.γ A h.tp h.brkStart budget h.dynamicIvs s0 sf))
      (fun sf => ⌜TierCU64AppendLoopOom s0 sf⌝) := by
  dsimp only
  refine SepWP.mono (tierCVecU64_decode_wrapper_error_resources h hAlloc s0 bytes pre payload suffix header off e p out hbytes hoff hsize hh hl he hb hin hsps hfit hpc hrun hsp hx0 hx1 hx2 hcl)
    (fun _ _ _ _ hp => hp) ?_
  intro sf R hs hm
  simp only [satisfies_pure_sepConj] at hm ⊢
  exact ⟨tierCU64AppendResourceOom_forget hm.1, hm.2⟩

end CaseStudies.AlloyRlp.Proofs
