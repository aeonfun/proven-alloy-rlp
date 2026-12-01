module

public import CaseStudies.AlloyRlp.Proofs.TierCVecU64AppendHeaderEntry
public import CaseStudies.AlloyRlp.Proofs.TierCVecU64AppendGrowingError
public import CaseStudies.AlloyRlp.Proofs.HeapVecU64GrowingReturn

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Every reviewed malformed nonempty payload, from original callee entry,
through every canonical short/long outer header, arbitrary accepted scalar
prefix, actual growth and complete error RET. No wire-shape restriction is
assumed beyond the reviewed header and item-parser equations. -/
theorem tierCVecU64_append_header_error_resources [RlpTierCHeapPlaced] (h : HeapContext)
    (hAlloc : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl → AllocatorContract h.iface (tierCAllocatorPlacement mpl)) (n : Nat)
    (s0 : State) (bytes pre payload suffix : List UInt8) (header : Header) (off : Nat)
    (e : DecodeError) (used : Nat) (bs : List (BitVec 8))
    (out cursor p vec oldData : BitVec 64)
    (hbytes : bytes = pre ++ (payload ++ suffix)) (hoff : pre.length = off)
    (hsize : header.payloadLength = payload.length)
    (hh : decodeHeader bytes = .ok (header, off)) (hl : header.list = true)
    (he : decodeUIntItems 8 payload.length payload = .error e)
    (hb : bytes.length < 2^64) (hin : p.toNat + bytes.length ≤ 2^64)
    (hsps : 1248 ≤ s0.sp.toNat) (hlen : bs.length = 8 * used)
    (htotal : used + payload.length ≤ n) (hfit : TierCFundingResourcesFit h (tierCU64DecodeFundingProfile n) s0)
    (hwf : tierCVecCapacity 4 0 used ≠ 0 →
      (MallocngInitBlock h.iface h.γ).pureWf oldData (8 * tierCVecCapacity 4 0 used, bs))
    (hpc : s0.pc = nestedPl0.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx0 : s0.readReg64 .x0 = out)
    (hx1 : s0.readReg64 .x1 = cursor) (hx2 : s0.readReg64 .x2 = vec)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem) :
    let A := mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
    let values := tierCU64AppendAccepted payload.length payload
    let capacity := tierCVecCapacity 4 0 used
    let newCapacity := tierCVecCapacity 4 0 (used + values.length)
    let stored := bs ++ tierCU64AppendValueBytes values
    let budget := tierCU64AppendRunBudget used bs values h.budget
    SepWP (nestedPC0.rebase nestedPl0.base (fun _ => none)) (s0.readReg64 .lr) s0
      (inputBytes p bytes ∗ (cursor ↦₆₄ p) ∗
        ((cursor + 8#64) ↦₆₄ BitVec.ofNat 64 bytes.length) ∗
        (vec ↦₆₄ BitVec.ofNat 64 capacity) ∗ ((vec + 8#64) ↦₆₄ oldData) ∗
        ((vec + 16#64) ↦₆₄ BitVec.ofNat 64 used) ∗
        tierCU64GrowOld h.iface h.γ oldData capacity bs ∗
        memRegion out 24 ∗ memRegion (s0.sp - 1248#64) 1248 ∗
        MallocngEnv h.iface h.γ A h.tp h.brkStart h.budget h.dynamicIvs s0)
      (fun sf Q => sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧ MallocngProcPreserved s0 sf ∧
        ∃ data : BitVec 64, (newCapacity ≠ 0 → (MallocngInitBlock h.iface h.γ).pureWf data (8 * newCapacity, stored)) ∧
        ∃ index : Nat, index < 8 ∧ scalarErrorCode index = e.code ∧
        (Q ⊢ inputBytes p bytes ∗
          (cursor ↦₆₄ (p + BitVec.ofNat 64 (off + payload.length))) ∗
          ((cursor + 8#64) ↦₆₄ BitVec.ofNat 64 suffix.length) ∗
          (vec ↦₆₄ BitVec.ofNat 64 newCapacity) ∗ ((vec + 8#64) ↦₆₄ data) ∗
          ((vec + 16#64) ↦₆₄ BitVec.ofNat 64 (used + values.length)) ∗
          (out ↦₆₄ BitVec.ofNat 64 index) ∗ memRegion (out + 8#64) 16 ∗
          tierCU64GrowOld h.iface h.γ data newCapacity stored ∗
          memRegion (s0.sp - 1248#64) 1248 ∗
          MallocngPostEnv h.iface h.γ A h.tp h.brkStart budget h.dynamicIvs s0 sf))
      (fun sf => ⌜TierCU64AppendResourceOom h.iface h.γ h.tp h.brkStart used bs (tierCU64AppendAccepted payload.length payload) h.budget s0 sf⌝) := by
  dsimp only
  let values := tierCU64AppendAccepted payload.length payload
  have hne : payload ≠ [] := by intro hz; simp [hz, decodeUIntItems] at he
  have hlength : bytes.length = off + payload.length + suffix.length := by
    simp only [hbytes, List.length_append, hoff]; omega
  have hrem : bytes.length - off - header.payloadLength = suffix.length := by omega
  have hinput : inputBytes p bytes = inputBytes p pre ∗ inputBytes (p + BitVec.ofNat 64 off) payload ∗
      inputBytes (p + BitVec.ofNat 64 off + BitVec.ofNat 64 payload.length) suffix := by
    simp only [hbytes, inputBytes, List.map_append, pointsToBytesRO_append, List.length_map, hoff]
  have hentry := tierCVecU64_append_list_enter s0 bytes header off cursor p vec hh hl
    (by rw [hsize]; exact List.length_pos_iff.mpr hne) hb hpc hrun hsp hx1 hx2
  rw [hrem, hsize] at hentry
  have he' := heapVecU8_with_steps hentry
  apply MultiPlacedLib.seq_codeLoaded (mid := nestedPl0.base + 340#64) hcl
  refine SepWP.weaken_pre ?_ (heapVecU8_seq_frame
    (F := (vec ↦₆₄ BitVec.ofNat 64 (tierCVecCapacity 4 0 used)) ∗
      ((vec + 8#64) ↦₆₄ oldData) ∗ ((vec + 16#64) ↦₆₄ BitVec.ofNat 64 used) ∗
      tierCU64GrowOld h.iface h.γ oldData (tierCVecCapacity 4 0 used) bs ∗
      memRegion out 24 ∗ memRegion (s0.sp - 1248#64) 1136 ∗
      MallocngEnv h.iface h.γ (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement
        (tierCAllocatorPlacement nestedMpl))) h.tp h.brkStart h.budget h.dynamicIvs s0)
    (SepWP.mono he' (fun _ _ _ _ hp => hp) (by wp_close_oom_default)) ?_)
  · rw [memRegion_split_sub s0.sp 1248 1136 112]
    sep_entail
  · intro sm Q hpcm hrunm hm
    rcases hm with ⟨hsteps, hvm, ⟨hspm, hfpm, h8m, h0m, h2m, h19m, h21m,
      h24m, h25m, h26m, h27m, h28m, hvecm, hprocm⟩, hQ⟩
    apply SepWP.done hpcm hrunm
    intro hclm
    have hscratch : memRegion (s0.sp - 1248#64) 1136 =
        memRegion (sm.sp - 64#64) 64 ∗ memRegion (sm.sp - 112#64) 48 ∗
          stackFrameAt (sm.sp - 112#64) mallocngStackBytes := by
      rw [heapU64_growth_scratch, stackFrameAt_eq_memRegion _ _ (by decide), hspm]
      congr 1 <;> bv_arith
    have hpayin : (p + BitVec.ofNat 64 off).toNat + payload.length ≤ 2^64 := by
      have hsum : p.toNat + off < 2^64 := by
        have hpos := List.length_pos_iff.mpr hne
        omega
      have hadd : (p + BitVec.ofNat 64 off).toNat = p.toNat + off := by bv_arith
      rw [hadd]; omega
    have hsmsp : 112 ≤ sm.sp.toNat := by
      rw [hspm]
      bv_arith
    have ht := tierCVecU64_append_growing_error_resources hAlloc h.γ h n s0 s0
      payload.length payload e he (by omega) sm used bs out vec (p + BitVec.ofNat 64 off) oldData
      h.tp h.brkStart h.budget h.dynamicIvs hfit hlen htotal
      (by omega) hpayin hsmsp hwf hpcm hrunm (by unfold State.spAligned at *; rw [hspm]; bv_arith)
      (h0m.trans hx0) h2m h21m h8m h19m h24m h25m h26m h27m h28m hvecm hclm
    refine SepWP.mono (SepWP.weaken_pre ?_
      (heapVecU8_frame (F := inputBytes p pre ∗
        inputBytes (p + BitVec.ofNat 64 off + BitVec.ofNat 64 payload.length) suffix ∗
        (cursor ↦₆₄ (p + BitVec.ofNat 64 (off + payload.length))) ∗
        ((cursor + 8#64) ↦₆₄ BitVec.ofNat 64 suffix.length)) ht)) ?_ ?_
    · apply Entails.trans (sepConj_mono_left hQ)
      rw [hinput, hscratch, hspm,
        ← heapVecU8_env_prefix h.iface h.γ _ h.tp h.brkStart h.budget h.dynamicIvs s0 sm hprocm hvm.2.2.1]
      unfold tierCU64AppendLocals
      sep_entail
    · intro sf R hpcf hrunf hf
      rcases hf with ⟨R', ⟨hspf, hcsf, hprocf, data, hwff, index, hi, hcode, hR'⟩, hR⟩
      refine ⟨by rw [hspm] at hspf; bv_arith, hcsf, ?_, data, hwff, index, hi, hcode, ?_⟩
      · unfold MallocngProcPreserved at *; simp_all
      · apply Entails.trans hR
        apply Entails.trans (sepConj_mono_left hR')
        rw [heapVecU8_postEnv_prefix h.iface h.γ _ h.tp h.brkStart
          (tierCU64AppendRunBudget used bs values h.budget) h.dynamicIvs s0 sm sf hvm.2.1,
          hspm, memRegion_split_sub s0.sp 1248 1136 112, hinput, hscratch, hspm]
        try dsimp only [MallocngInitBlock]
        sep_entail
    · intro sf R _ hoom
      simp only [satisfies_pure_sepConj] at hoom ⊢
      exact ⟨tierCU64AppendResourceOom_prefix
        (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _) rfl hsteps hoom.1, hoom.2⟩

/-- Previous internal outcome follows by forgetting the exact accepted-prefix resources. -/
theorem tierCVecU64_append_header_error [RlpTierCHeapPlaced] (h : HeapContext)
    (hAlloc : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl → AllocatorContract h.iface (tierCAllocatorPlacement mpl)) (n : Nat)
    (s0 : State) (bytes pre payload suffix : List UInt8) (header : Header) (off : Nat)
    (e : DecodeError) (used : Nat) (bs : List (BitVec 8))
    (out cursor p vec oldData : BitVec 64)
    (hbytes : bytes = pre ++ (payload ++ suffix)) (hoff : pre.length = off)
    (hsize : header.payloadLength = payload.length)
    (hh : decodeHeader bytes = .ok (header, off)) (hl : header.list = true)
    (he : decodeUIntItems 8 payload.length payload = .error e)
    (hb : bytes.length < 2^64) (hin : p.toNat + bytes.length ≤ 2^64)
    (hsps : 1248 ≤ s0.sp.toNat) (hlen : bs.length = 8 * used)
    (htotal : used + payload.length ≤ n) (hfit : TierCFundingResourcesFit h (tierCU64DecodeFundingProfile n) s0)
    (hwf : tierCVecCapacity 4 0 used ≠ 0 →
      (MallocngInitBlock h.iface h.γ).pureWf oldData (8 * tierCVecCapacity 4 0 used, bs))
    (hpc : s0.pc = nestedPl0.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx0 : s0.readReg64 .x0 = out)
    (hx1 : s0.readReg64 .x1 = cursor) (hx2 : s0.readReg64 .x2 = vec)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem) :
    let A := mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
    let values := tierCU64AppendAccepted payload.length payload
    let capacity := tierCVecCapacity 4 0 used
    let newCapacity := tierCVecCapacity 4 0 (used + values.length)
    let stored := bs ++ tierCU64AppendValueBytes values
    let budget := tierCU64AppendRunBudget used bs values h.budget
    SepWP (nestedPC0.rebase nestedPl0.base (fun _ => none)) (s0.readReg64 .lr) s0
      (inputBytes p bytes ∗ (cursor ↦₆₄ p) ∗
        ((cursor + 8#64) ↦₆₄ BitVec.ofNat 64 bytes.length) ∗
        (vec ↦₆₄ BitVec.ofNat 64 capacity) ∗ ((vec + 8#64) ↦₆₄ oldData) ∗
        ((vec + 16#64) ↦₆₄ BitVec.ofNat 64 used) ∗
        tierCU64GrowOld h.iface h.γ oldData capacity bs ∗
        memRegion out 24 ∗ memRegion (s0.sp - 1248#64) 1248 ∗
        MallocngEnv h.iface h.γ A h.tp h.brkStart h.budget h.dynamicIvs s0)
      (fun sf Q => sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧ MallocngProcPreserved s0 sf ∧
        ∃ data : BitVec 64, (newCapacity ≠ 0 → (MallocngInitBlock h.iface h.γ).pureWf data (8 * newCapacity, stored)) ∧
        ∃ index : Nat, index < 8 ∧ scalarErrorCode index = e.code ∧
        (Q ⊢ inputBytes p bytes ∗
          (cursor ↦₆₄ (p + BitVec.ofNat 64 (off + payload.length))) ∗
          ((cursor + 8#64) ↦₆₄ BitVec.ofNat 64 suffix.length) ∗
          (vec ↦₆₄ BitVec.ofNat 64 newCapacity) ∗ ((vec + 8#64) ↦₆₄ data) ∗
          ((vec + 16#64) ↦₆₄ BitVec.ofNat 64 (used + values.length)) ∗
          (out ↦₆₄ BitVec.ofNat 64 index) ∗ memRegion (out + 8#64) 16 ∗
          tierCU64GrowOld h.iface h.γ data newCapacity stored ∗
          memRegion (s0.sp - 1248#64) 1248 ∗
          MallocngPostEnv h.iface h.γ A h.tp h.brkStart budget h.dynamicIvs s0 sf))
      (fun sf => ⌜TierCU64AppendLoopOom s0 sf⌝) := by
  dsimp only
  refine SepWP.mono (tierCVecU64_append_header_error_resources h hAlloc n s0 bytes pre payload suffix header off e used bs out cursor p vec oldData hbytes hoff hsize hh hl he hb hin hsps hlen htotal hfit hwf hpc hrun hsp hx0 hx1 hx2 hcl)
    (fun _ _ _ _ hp => hp) ?_
  intro sf R hs hm
  simp only [satisfies_pure_sepConj] at hm ⊢
  exact ⟨tierCU64AppendResourceOom_forget hm.1, hm.2⟩

end CaseStudies.AlloyRlp.Proofs
