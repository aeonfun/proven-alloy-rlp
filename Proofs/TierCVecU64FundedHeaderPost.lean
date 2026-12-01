module
public import CaseStudies.AlloyRlp.Proofs.TierCVecU64FundedHeaderSuccess
public import CaseStudies.AlloyRlp.Proofs.TierCVecU64FundedHeaderError

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

/-- Forget only the extra overhead bound after the final vector growth. -/
theorem tierCU64_tight_init_to_init (γ : GhostName) (p : BitVec 64)
    (sz : Nat) (bs : List (BitVec 8)) :
    (MallocngTightInitBlock γ 16).interp p (sz, bs) ⊢
      (MallocngInitBlock mallocngIface γ).interp p (sz, bs) := by
  exact sepConj_mono_left (mallocngTightBlock_to_token γ p sz 16)

/-- Original decode_append entry for every successful nonempty payload.
The real header, arbitrary scalar/growth loop and full 112-byte callee RET
compose with exact caller cursor, RawVec ownership and allocation history. -/
theorem tierCVecU64_append_header_success_funded_post [RlpTierCHeapPlaced] (h : HeapContext)
    (n : Nat)
    (s0 : State) (bytes pre payload suffix : List UInt8) (header : Header) (off : Nat)
    (values : List Nat) (used : Nat) (bs : List (BitVec 8))
    (out cursor p vec oldData : BitVec 64)
    (hbytes : bytes = pre ++ (payload ++ suffix)) (hoff : pre.length = off)
    (hsize : header.payloadLength = payload.length)
    (hh : decodeHeader bytes = .ok (header, off)) (hl : header.list = true)
    (ho : decodeUIntItems 8 payload.length payload = .ok values) (hne : payload ≠ [])
    (hb : bytes.length < 2^64) (hlen : bs.length = 8 * used)
    (htotal : used + payload.length ≤ n) (hfit : TierCFundingResourcesFit h (tierCU64DecodeFundingProfile n) s0)
    (hwf : tierCVecCapacity 4 0 used ≠ 0 →
      (MallocngInitBlock mallocngIface h.γ).pureWf oldData (8 * tierCVecCapacity 4 0 used, bs))
    (hpc : s0.pc = nestedPl0.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx0 : s0.readReg64 .x0 = out)
    (hx1 : s0.readReg64 .x1 = cursor) (hx2 : s0.readReg64 .x2 = vec)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem)
    (hBudget : TierCU64AppendFundingState h n used h.budget) :
    let A := mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
    let capacity := tierCVecCapacity 4 0 used
    let newCapacity := tierCVecCapacity 4 0 (used + values.length)
    let stored := bs ++ tierCU64AppendValueBytes values
    let budget := tierCU64AppendRunBudget used bs values h.budget
    SepWP (nestedPC0.rebase nestedPl0.base (fun _ => none)) (s0.readReg64 .lr) s0
      (inputBytes p bytes ∗ (cursor ↦₆₄ p) ∗
        ((cursor + 8#64) ↦₆₄ BitVec.ofNat 64 bytes.length) ∗
        (vec ↦₆₄ BitVec.ofNat 64 capacity) ∗ ((vec + 8#64) ↦₆₄ oldData) ∗
        ((vec + 16#64) ↦₆₄ BitVec.ofNat 64 used) ∗
        (if capacity = 0 then emp else (MallocngTightInitBlock h.γ 16).interp oldData (8 * capacity, bs)) ∗
        memRegion out 24 ∗ memRegion (s0.sp - 1248#64) 1248 ∗
        MallocngEnv mallocngIface h.γ A h.tp h.brkStart h.budget h.dynamicIvs s0)
      (fun sf Q => sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧ MallocngProcPreserved s0 sf ∧
        ∃ data : BitVec 64, (MallocngInitBlock mallocngIface h.γ).pureWf data (8 * newCapacity, stored) ∧
        (Q ⊢ inputBytes p bytes ∗
          (cursor ↦₆₄ (p + BitVec.ofNat 64 (off + payload.length))) ∗
          ((cursor + 8#64) ↦₆₄ BitVec.ofNat 64 suffix.length) ∗
          (vec ↦₆₄ BitVec.ofNat 64 newCapacity) ∗ ((vec + 8#64) ↦₆₄ data) ∗
          ((vec + 16#64) ↦₆₄ BitVec.ofNat 64 (used + values.length)) ∗
          (out ↦₆₄ (-1#64)) ∗ memRegion (out + 8#64) 16 ∗
          (MallocngInitBlock mallocngIface h.γ).interp data (8 * newCapacity, stored) ∗
          memRegion (s0.sp - 1248#64) 1248 ∗
          MallocngPostEnv mallocngIface h.γ A h.tp h.brkStart budget h.dynamicIvs s0 sf))
      := by
  dsimp only
  have hp := tierCVecU64_append_header_success_funded h n s0 s0 bytes pre payload suffix header off
    values used bs out cursor p vec oldData hbytes hoff hsize hh hl ho hne hb hlen
    htotal hfit hwf hpc hrun hsp hx0 hx1 hx2 hcl hBudget rfl (heapRwCover_refl _ _) hfit.2.2.1
  dsimp only at hp
  refine SepWP.mono (SepWP.weaken_pre ?_ hp) ?_
  · exact Entails.refl _
  · rintro sf Q _ _ ⟨hspf, hcsf, hprocf, hconf, roots, hcovf, hmapf, hno, data, hwff, hQ⟩
    refine ⟨hspf, hcsf, hprocf, data, hwff, Entails.trans hQ ?_⟩
    have he : MallocngEnv mallocngIface h.γ
        (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl)))
        h.tp h.brkStart (tierCU64AppendRunBudget used bs values h.budget) roots sf ⊢
        MallocngPostEnv mallocngIface h.γ
        (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl)))
        h.tp h.brkStart (tierCU64AppendRunBudget used bs values h.budget) h.dynamicIvs s0 sf := by
      unfold MallocngPostEnv
      exact Entails.sepExists_right roots (Entails.pure_right hno (Entails.refl _))
    have htok := mallocngTightBlock_to_token h.γ data
      (8 * tierCVecCapacity 4 0 (used + values.length))
      16
    simp only [sepConj_assoc]
    repeat' (first | exact he | apply sepConj_mono htok | apply sepConj_mono_right)

/-- Every reviewed malformed nonempty payload, from original callee entry,
through every canonical short/long outer header, arbitrary accepted scalar
prefix, actual growth and complete error RET. No wire-shape restriction is
assumed beyond the reviewed header and item-parser equations. -/
theorem tierCVecU64_append_header_error_funded_post [RlpTierCHeapPlaced] (h : HeapContext)
    (n : Nat)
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
      (MallocngInitBlock mallocngIface h.γ).pureWf oldData (8 * tierCVecCapacity 4 0 used, bs))
    (hpc : s0.pc = nestedPl0.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx0 : s0.readReg64 .x0 = out)
    (hx1 : s0.readReg64 .x1 = cursor) (hx2 : s0.readReg64 .x2 = vec)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem)
    (hBudget : TierCU64AppendFundingState h n used h.budget) :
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
        (if capacity = 0 then emp else (MallocngTightInitBlock h.γ 16).interp oldData (8 * capacity, bs)) ∗
        memRegion out 24 ∗ memRegion (s0.sp - 1248#64) 1248 ∗
        MallocngEnv mallocngIface h.γ A h.tp h.brkStart h.budget h.dynamicIvs s0)
      (fun sf Q => sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧ MallocngProcPreserved s0 sf ∧
        ∃ data : BitVec 64, (newCapacity ≠ 0 → (MallocngInitBlock mallocngIface h.γ).pureWf data (8 * newCapacity, stored)) ∧
        ∃ index : Nat, index < 8 ∧ scalarErrorCode index = e.code ∧
        (Q ⊢ inputBytes p bytes ∗
          (cursor ↦₆₄ (p + BitVec.ofNat 64 (off + payload.length))) ∗
          ((cursor + 8#64) ↦₆₄ BitVec.ofNat 64 suffix.length) ∗
          (vec ↦₆₄ BitVec.ofNat 64 newCapacity) ∗ ((vec + 8#64) ↦₆₄ data) ∗
          ((vec + 16#64) ↦₆₄ BitVec.ofNat 64 (used + values.length)) ∗
          (out ↦₆₄ BitVec.ofNat 64 index) ∗ memRegion (out + 8#64) 16 ∗
          tierCU64GrowOld mallocngIface h.γ data newCapacity stored ∗
          memRegion (s0.sp - 1248#64) 1248 ∗
          MallocngPostEnv mallocngIface h.γ A h.tp h.brkStart budget h.dynamicIvs s0 sf))
      := by
  dsimp only
  have hp := tierCVecU64_append_header_error_funded h n s0 s0 bytes pre payload suffix header off
    e used bs out cursor p vec oldData hbytes hoff hsize hh hl he hb hin hsps hlen
    htotal hfit hwf hpc hrun hsp hx0 hx1 hx2 hcl hBudget rfl (heapRwCover_refl _ _) hfit.2.2.1
  dsimp only at hp
  refine SepWP.mono (SepWP.weaken_pre ?_ hp) ?_
  · exact Entails.refl _
  · rintro sf Q _ _ ⟨hspf, hcsf, hprocf, hconf, roots, hcovf, hmapf, hno, data, hwff, index, hi, hcode, hQ⟩
    refine ⟨hspf, hcsf, hprocf, data, hwff, index, hi, hcode, Entails.trans hQ ?_⟩
    have he : MallocngEnv mallocngIface h.γ
        (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl)))
        h.tp h.brkStart (tierCU64AppendRunBudget used bs (tierCU64AppendAccepted payload.length payload) h.budget) roots sf ⊢
        MallocngPostEnv mallocngIface h.γ
        (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl)))
        h.tp h.brkStart (tierCU64AppendRunBudget used bs (tierCU64AppendAccepted payload.length payload) h.budget) h.dynamicIvs s0 sf := by
      unfold MallocngPostEnv
      exact Entails.sepExists_right roots (Entails.pure_right hno (Entails.refl _))
    have htok := mallocngTightBlock_to_token h.γ data
      (8 * tierCVecCapacity 4 0 (used + (tierCU64AppendAccepted payload.length payload).length))
      16
    by_cases hz : tierCVecCapacity 4 0 (used + (tierCU64AppendAccepted payload.length payload).length) = 0
    · simp only [tierCU64GrowOld, hz, ↓reduceIte, sepConj_assoc]
      repeat' (first | exact he | apply sepConj_mono_right)
    · simp only [tierCU64GrowOld, hz, ↓reduceIte, pure_sepConj_of_true (hwff hz), sepConj_assoc]
      repeat' (first | exact he | apply sepConj_mono htok | apply sepConj_mono_right)

end CaseStudies.AlloyRlp.Proofs
