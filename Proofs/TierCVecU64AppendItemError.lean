module

public import CaseStudies.AlloyRlp.Proofs.TierCVecU64AppendFallback

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

theorem tierCU64AppendErrorStable_trans {s0 sm sf : State}
    (hm : tierCU64AppendErrorStable s0 sm) (hf : tierCU64AppendErrorStable sm sf) :
    tierCU64AppendErrorStable s0 sf := by
  unfold tierCU64AppendErrorStable MallocngProcPreserved at *
  simp_all

/-- Whole real slow-item path from the ordinary scalar-loop cutpoint. -/
theorem pure_tierCVecU64_append_slow_error [RlpTierCHeapPlaced] (s0 : State)
    (first : UInt8) (tail : List UInt8) (vec p data : BitVec 64) (capacity length : Nat)
    (hf : ScalarFallback 8 (first :: tail)) (hb : (first :: tail).length < 2^64)
    (hfit : p.toNat + (first :: tail).length ≤ 2^64) (hsps : 32 ≤ s0.sp.toNat)
    (hpc : s0.pc = nestedPl0.base + 340#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx8 : s0.readReg64 .x8 = BitVec.ofNat 64 (first :: tail).length)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem) :
    SepWP (nestedPurePC0.rebase nestedPl0.base (fun _ => none)) (nestedPl0.base + 756#64) s0
      (tierCU64AppendLocals s0.sp vec p data capacity length (first :: tail).length ∗ inputBytes p (first :: tail) ∗
        memRegion (s0.sp + 24#64) 24 ∗ memRegion (s0.sp - 32#64) 32)
      (sepPost (fun sf => sf.readReg64 .x19 = BitVec.ofNat 64 (u8SlowTag (first :: tail)) ∧
        tierCU64AppendErrorStable s0 sf)
        ((vec ↦₆₄ BitVec.ofNat 64 capacity) ∗ ((vec + 8#64) ↦₆₄ data) ∗
          ((vec + 16#64) ↦₆₄ BitVec.ofNat 64 length) ∗
          memRegion (s0.sp + 8#64) 40 ∗ inputBytes p (first :: tail) ∗
          memRegion (s0.sp - 32#64) 32)) := by
  have hp := pure_tierCVecU64_append_fallback_enter s0 first tail vec p data capacity length hf hb hpc hrun hsp hx8
  apply MultiPlacedLib.seq_codeLoaded (mid := nestedPl0.base + 552#64) hcl
  refine SepWP.bind_sepPost hp
    (F := memRegion (s0.sp + 24#64) 24 ∗ memRegion (s0.sp - 32#64) 32) (by sep_entail) ?_
  intro sm hpcm hrunm hm
  have hspm := hm.1
  apply SepWP.done hpcm hrunm
  intro hclm
  have ht := pure_tierCVecU64_append_fallback_call sm (first :: tail) vec p data capacity length
    hf hb hfit (by simpa only [hspm] using hsps) hpcm hrunm
    (by simpa only [State.spAligned, hspm] using hsp) hclm
  refine SepWP.done_sepPost ht (F := emp) ?_ ?_ ?_
  · rw [hspm]; sep_entail
  · intro sf _ _ hf
    exact ⟨hf.1, tierCU64AppendErrorStable_trans hm hf.2⟩
  · rw [hspm]; sep_entail

theorem tierCU64Append_error_locals (sp vec p data : BitVec 64) (capacity length remaining : Nat) :
    tierCU64AppendLocals sp vec p data capacity length remaining ∗ memRegion (sp + 24#64) 24 ⊢
      (vec ↦₆₄ BitVec.ofNat 64 capacity) ∗ ((vec + 8#64) ↦₆₄ data) ∗
        ((vec + 16#64) ↦₆₄ BitVec.ofNat 64 length) ∗ memRegion (sp + 8#64) 40 := by
  unfold tierCU64AppendLocals
  apply Entails.trans (sepConj_mono_left
    (sepConj_mono (pointsTo64_entails_memRegion _ _)
      (sepConj_mono_left (pointsTo64_entails_memRegion _ _))))
  rw [memRegion_split (sp + 8#64) 16 24 (by decide),
    memRegion_split (sp + 8#64) 8 8 (by decide)]
  sep_entail

/-- Exhaustive scalar failure over the real Tier C loop instructions. The
returned Rust ordinal is proved to match the independent scalar-error model. -/
theorem pure_tierCVecU64_append_item_error [RlpTierCHeapPlaced] (s0 : State)
    (first : UInt8) (tail : List UInt8) (vec p data : BitVec 64) (capacity length : Nat)
    (e : DecodeError) (he : decodeUInt 8 (first :: tail) = .error e)
    (hb : (first :: tail).length < 2^64) (hfit : p.toNat + (first :: tail).length ≤ 2^64)
    (hsps : 32 ≤ s0.sp.toNat)
    (hpc : s0.pc = nestedPl0.base + 340#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx8 : s0.readReg64 .x8 = BitVec.ofNat 64 (first :: tail).length)
    (hx19 : s0.readReg64 .x19 = 1#64)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem) :
    SepWP (nestedPurePC0.rebase nestedPl0.base (fun _ => none)) (nestedPl0.base + 756#64) s0
      (tierCU64AppendLocals s0.sp vec p data capacity length (first :: tail).length ∗ inputBytes p (first :: tail) ∗
        memRegion (s0.sp + 24#64) 24 ∗ memRegion (s0.sp - 32#64) 32)
      (sepPost (fun sf =>
        (∃ index : Nat, index < 8 ∧ scalarErrorCode index = e.code ∧
          sf.readReg64 .x19 = BitVec.ofNat 64 index) ∧ tierCU64AppendErrorStable s0 sf)
        ((vec ↦₆₄ BitVec.ofNat 64 capacity) ∗ ((vec + 8#64) ↦₆₄ data) ∗
          ((vec + 16#64) ↦₆₄ BitVec.ofNat 64 length) ∗
          memRegion (s0.sp + 8#64) 40 ∗ inputBytes p (first :: tail) ∗
          memRegion (s0.sp - 32#64) 32)) := by
  rcases heap_u64_error_cases first tail e he with hf | ⟨rfl, rfl⟩ |
      ⟨second, rest, rfl, rfl, hs, rfl⟩ | ⟨rest, rfl, hlo, hhi, hf, rfl⟩
  · refine SepWP.done_sepPost
      (pure_tierCVecU64_append_slow_error s0 first tail vec p data capacity length hf hb hfit hsps
        hpc hrun hsp hx8 hcl) (F := emp) (by sep_frame) ?_ (by sep_entail)
    intro sf _ _ hp
    obtain ⟨⟨other, hother, hcode⟩, hbound⟩ := scalar_fallback_model 8 (by decide) _ hf
    rw [he] at hother
    have heq : e = other := Except.error.inj hother
    exact ⟨⟨u8SlowTag (first :: tail), hbound, by simpa only [heq] using hcode, hp.1⟩, hp.2⟩
  · refine SepWP.done_sepPost
      (pure_tierCVecU64_append_zero_error s0 vec p data capacity length tail hpc hrun hsp hx19)
      (F := memRegion (s0.sp + 24#64) 24 ∗ memRegion (s0.sp - 32#64) 32) (by sep_frame) ?_ ?_
    · intro sf _ _ hp
      exact ⟨⟨1, by decide, rfl, hp.1⟩, hp.2⟩
    · have hm := tierCU64Append_error_locals s0.sp vec p data capacity length (0 :: tail).length
      refine Entails.trans ?_ (Entails.trans (sepConj_mono_left
        (Q := inputBytes p (0 :: tail) ∗ memRegion (s0.sp - 32#64) 32) hm) ?_)
      all_goals sep_entail
  · refine SepWP.done_sepPost
      (pure_tierCVecU64_append_besu_error s0 vec p data capacity length second rest hs hb hpc hrun hsp hx19 hx8)
      (F := memRegion (s0.sp + 24#64) 24 ∗ memRegion (s0.sp - 32#64) 32) (by sep_frame) ?_ ?_
    · intro sf _ _ hp
      exact ⟨⟨3, by decide, rfl, hp.1⟩, hp.2⟩
    · have hm := tierCU64Append_error_locals s0.sp vec p data capacity length (129 :: second :: rest).length
      refine Entails.trans ?_ (Entails.trans (sepConj_mono_left
        (Q := inputBytes p (129 :: second :: rest) ∗ memRegion (s0.sp - 32#64) 32) hm) ?_)
      all_goals sep_entail
  · refine SepWP.done_sepPost
      (pure_tierCVecU64_append_leading_zero_error s0 first rest vec p data capacity length ⟨hlo, hhi⟩ hf hb
        hpc hrun hsp hx19 hx8)
      (F := memRegion (s0.sp + 24#64) 24 ∗ memRegion (s0.sp - 32#64) 32) (by sep_frame) ?_ ?_
    · intro sf _ _ hp
      exact ⟨⟨1, by decide, rfl, hp.1⟩, hp.2⟩
    · have hm := tierCU64Append_error_locals s0.sp vec p data capacity length (first :: 0 :: rest).length
      refine Entails.trans ?_ (Entails.trans (sepConj_mono_left
        (Q := inputBytes p (first :: 0 :: rest) ∗ memRegion (s0.sp - 32#64) 32) hm) ?_)
      all_goals sep_entail

end CaseStudies.AlloyRlp.Proofs
