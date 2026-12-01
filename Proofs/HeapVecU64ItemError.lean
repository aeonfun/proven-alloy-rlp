module

public import CaseStudies.AlloyRlp.Proofs.HeapVecU64FallbackItem

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

theorem heapU64ErrorCode_of_error (bytes : List UInt8) (e : DecodeError)
    (hf : ScalarFallback 8 bytes) (he : decodeUInt 8 bytes = .error e) :
    heapU8ErrorCode (u8SlowTag bytes) = e.code := by
  obtain ⟨⟨other, hother, hcode⟩, hbound⟩ := scalar_fallback_model 8 (by decide) bytes hf
  rw [he] at hother
  have ho : e = other := Except.error.inj hother
  rw [ho, ← hcode]
  have heq : ∀ index : Nat, index < 8 → heapU8ErrorCode index = scalarErrorCode index := by
    intro index hi
    have h : index = 0 ∨ index = 1 ∨ index = 2 ∨ index = 3 ∨
        index = 4 ∨ index = 5 ∨ index = 6 ∨ index = 7 := by omega
    rcases h with h | h | h | h | h | h | h | h <;> subst index <;> decide
  exact heq _ hbound

theorem heapU64_error_locals (sp p data : BitVec 64) (capacity length remaining : Nat) :
    heapU64LoopLocals sp p data capacity length remaining ∗ memRegion (sp + 40#64) 16 ⊢
      (sp ↦₆₄ BitVec.ofNat 64 capacity) ∗ ((sp + 8#64) ↦₆₄ data) ∗
        ((sp + 16#64) ↦₆₄ BitVec.ofNat 64 length) ∗ memRegion (sp + 24#64) 32 := by
  unfold heapU64LoopLocals
  rw [memRegion_split (sp + 24#64) 16 16 (by decide),
    memRegion_split (sp + 24#64) 8 8 (by decide)]
  sep_entail

/-- Every malformed u64 item follows its real instruction path to cleanup,
including outlined errors and every inline leading-zero width. The initialized
Vec and its allocation token can be framed without restricting the payload. -/
theorem heapVecU64_item_error [RlpHeapPlaced] (s0 : State)
    (first : UInt8) (tail : List UInt8) (p data : BitVec 64) (capacity length : Nat)
    (e : DecodeError) (he : decodeUInt 8 (first :: tail) = .error e)
    (hb : (first :: tail).length < 2^64) (hfit : p.toNat + (first :: tail).length ≤ 2^64)
    (hsps : 32 ≤ s0.sp.toNat)
    (hpc : s0.pc = heapPl11.base + 420#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hcl : alloyRlpHeapMultiLib.CodeLoaded heapMpl s0.mem)
    (hfp : s0.readReg64 .fp = s0.sp + 64#64)
    (hx8 : s0.readReg64 .x8 = BitVec.ofNat 64 (first :: tail).length)
    (hx20 : s0.readReg64 .x20 = 1#64) :
    SepWP (heapPurePC11.rebase heapPl11.base (fun _ => none)) (heapPl11.base + 268#64) s0
      (heapU64LoopLocals s0.sp p data capacity length (first :: tail).length ∗
        inputBytes p (first :: tail) ∗ memRegion (s0.sp + 40#64) 16 ∗
        memRegion (s0.sp - 32#64) 32)
      (sepPost (fun sf =>
        (∃ index : Nat, index < 10 ∧ heapU8ErrorCode index = e.code ∧
          sf.readReg64 .x20 = BitVec.ofNat 64 index) ∧ heapU64CleanupStable s0 sf)
        ((s0.sp ↦₆₄ BitVec.ofNat 64 capacity) ∗ ((s0.sp + 8#64) ↦₆₄ data) ∗
          ((s0.sp + 16#64) ↦₆₄ BitVec.ofNat 64 length) ∗
          memRegion (s0.sp + 24#64) 32 ∗ inputBytes p (first :: tail) ∗
          memRegion (s0.sp - 32#64) 32)) := by
  rcases heap_u64_error_cases first tail e he with hf | ⟨rfl, rfl⟩ |
      ⟨second, rest, rfl, rfl, hs, rfl⟩ | ⟨rest, rfl, hlo, hhi, hf, rfl⟩
  · refine SepWP.done_sepPost
      (heapVecU64_item_slow_error s0 first tail p data capacity length hf hb hfit hsps
        hpc hrun hsp hcl hfp hx8) (F := emp) (by sep_frame) ?_ (by sep_entail)
    intro sf _ _ hp
    exact ⟨⟨u8SlowTag (first :: tail), by
      have := (scalar_fallback_model 8 (by decide) _ hf).2; omega,
      heapU64ErrorCode_of_error _ e hf he, hp.1⟩, hp.2⟩
  · refine SepWP.done_sepPost
      (heapVecU64_zero_error s0 p data capacity length tail hpc hrun hsp)
      (F := memRegion (s0.sp + 40#64) 16 ∗ memRegion (s0.sp - 32#64) 32)
      (by sep_frame) ?_ ?_
    · intro sf _ _ hp
      exact ⟨⟨1, by decide, rfl, hp.1.trans hx20⟩, hp.2⟩
    · have hm := heapU64_error_locals s0.sp p data capacity length (0 :: tail).length
      refine Entails.trans ?_ (Entails.trans (sepConj_mono_left
        (Q := inputBytes p (0 :: tail) ∗ memRegion (s0.sp - 32#64) 32) hm) ?_)
      all_goals sep_entail
  · refine SepWP.done_sepPost
      (heapVecU64_besu_error s0 p data capacity length second rest hs hb hpc hrun hsp hx8)
      (F := memRegion (s0.sp + 40#64) 16 ∗ memRegion (s0.sp - 32#64) 32)
      (by sep_frame) ?_ ?_
    · intro sf _ _ hp
      exact ⟨⟨3, by decide, rfl, hp.1⟩, hp.2⟩
    · have hm := heapU64_error_locals s0.sp p data capacity length (129 :: second :: rest).length
      refine Entails.trans ?_ (Entails.trans (sepConj_mono_left
        (Q := inputBytes p (129 :: second :: rest) ∗ memRegion (s0.sp - 32#64) 32) hm) ?_)
      all_goals sep_entail
  · refine SepWP.done_sepPost
      (heapVecU64_leading_zero_error s0 first rest p data capacity length ⟨hlo, hhi⟩ hf hb
        hpc hrun hsp hx8)
      (F := memRegion (s0.sp + 40#64) 16 ∗ memRegion (s0.sp - 32#64) 32)
      (by sep_frame) ?_ ?_
    · intro sf _ _ hp
      exact ⟨⟨1, by decide, rfl, hp.1.trans hx20⟩, hp.2⟩
    · have hm := heapU64_error_locals s0.sp p data capacity length (first :: 0 :: rest).length
      refine Entails.trans ?_ (Entails.trans (sepConj_mono_left
        (Q := inputBytes p (first :: 0 :: rest) ∗ memRegion (s0.sp - 32#64) 32) hm) ?_)
      all_goals sep_entail

end CaseStudies.AlloyRlp.Proofs
