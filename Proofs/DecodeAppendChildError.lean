module

public import CaseStudies.AlloyRlp.Proofs.DecodeAppendDispatch
public import CaseStudies.AlloyRlp.Proofs.DecodeAppendErrorShape
public import CaseStudies.AlloyRlp.Proofs.DecodeAppendChildPure
public import CaseStudies.AlloyRlp.Proofs.DecodeAppendSlowCall

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude

def appendChildReturnStable (s0 sf : State) : Prop :=
  sf.sp = s0.sp ∧ sf.readReg64 .x0 = s0.readReg64 .x0 ∧
    sf.readReg64 .x24 = s0.readReg64 .x24 ∧ sf.readReg64 .x25 = s0.readReg64 .x25 ∧
    sf.readReg64 .x26 = s0.readReg64 .x26 ∧ sf.readReg64 .x27 = s0.readReg64 .x27 ∧
    sf.readReg64 .x28 = s0.readReg64 .x28 ∧ calleeSavedVRegs sf = calleeSavedVRegs s0 ∧
    MallocngProcPreserved s0 sf

theorem appendChildReturnStable_trans {s0 sm sf : State}
    (hm : appendChildReturnStable s0 sm) (hf : appendChildReturnStable sm sf) :
    appendChildReturnStable s0 sf := by
  unfold appendChildReturnStable MallocngProcPreserved at *
  simp_all

theorem appendItemStable_to_return {s0 sf : State} (h : appendItemStable s0 sf) :
    appendChildReturnStable s0 sf := by
  unfold appendItemStable appendChildReturnStable MallocngProcPreserved at *
  simp_all

theorem appendErrorStable_to_return {s0 sf : State} (h : appendErrorStable s0 sf) :
    appendChildReturnStable s0 sf := by
  unfold appendErrorStable appendChildReturnStable MallocngProcPreserved at *
  simp_all

theorem append_scalar_error_code (tag : Nat) (ht : tag < 8) :
    appendWrapperErrorCode tag = scalarErrorCode tag := by
  have hc : tag = 0 ∨ tag = 1 ∨ tag = 2 ∨ tag = 3 ∨ tag = 4 ∨ tag = 5 ∨ tag = 6 ∨ tag = 7 := by omega
  rcases hc with he | he | he | he | he | he | he | he <;> subst tag <;> rfl

def appendChildErrorPost (entry : State) (p : BitVec 64) (bytes : List UInt8) (e : DecodeError) :=
  sepPost (fun sf => ∃ tag, tag < 8 ∧ sf.readReg64 .x19 = BitVec.ofNat 64 tag ∧
    appendWrapperErrorCode tag = e.code ∧ appendChildReturnStable entry sf)
    (inputBytes p bytes ∗ memRegion (entry.sp + 8#64) 16 ∗
      memRegion (entry.sp + 24#64) 24 ∗ memRegion (entry.sp - 32#64) 32)

theorem appendCore_fast_error_refine [RlpTierCHeapPlaced] (s0 : State)
    (p : BitVec 64) (bytes : List UInt8) (e : DecodeError) (tag : Nat)
    (ht : tag < 8) (he : appendWrapperErrorCode tag = e.code)
    (hcore : SepWP (tchPurePC0.rebase tchPl0.base (fun _ => none)) (tchPl0.base + 756#64) s0
      (((s0.sp + 8#64) ↦₆₄ p) ∗ inputBytes p bytes)
      (sepPost (fun sf => sf.readReg64 .x19 = BitVec.ofNat 64 tag ∧
        sf.readReg64 .x20 = s0.readReg64 .x20 ∧
        sf.readReg64 .x8 = BitVec.ofNat 64 bytes.length ∧ appendErrorStable s0 sf)
        (((s0.sp + 8#64) ↦₆₄ p) ∗ inputBytes p bytes))) :
    SepWP (tchPurePC0.rebase tchPl0.base (fun _ => none)) (tchPl0.base + 756#64) s0
      (inputBytes p bytes ∗ ((s0.sp + 8#64) ↦₆₄ p) ∗
        ((s0.sp + 16#64) ↦₆₄ BitVec.ofNat 64 bytes.length) ∗
        memRegion (s0.sp + 24#64) 24 ∗ memRegion (s0.sp - 32#64) 32)
      (appendChildErrorPost s0 p bytes e) := by
  refine SepWP.done_sepPost hcore
    (F := ((s0.sp + 16#64) ↦₆₄ BitVec.ofNat 64 bytes.length) ∗
      memRegion (s0.sp + 24#64) 24 ∗ memRegion (s0.sp - 32#64) 32) (by sep_frame) ?_ ?_
  · intro sf _ _ hf
    exact ⟨tag, ht, hf.1, he, appendErrorStable_to_return hf.2.2.2⟩
  · rw [memRegion_split (s0.sp + 8#64) 8 8 (by decide),
      memRegion_eight (s0.sp + 8#64), memRegion_eight (s0.sp + 8#64 + 8#64)]
    simp only [sepExists_sepConj_left, sepExists_sepConj_right]
    apply Entails.sepExists_right (BitVec.ofNat 64 bytes.length)
    apply Entails.sepExists_right p
    sep_entail

/-- All outlined slow errors reach the actual common error epilogue, with
error-code correspondence and the registers required to restore the caller. -/
theorem appendCore_child_slow_pure [RlpTierCHeapPlaced] (s0 : State)
    (first : UInt8) (tail : List UInt8) (p : BitVec 64) (e : DecodeError)
    (hf : ScalarFallback 8 (first :: tail)) (hd : decodeU64 (first :: tail) = .error e)
    (hb : (first :: tail).length < 2^64) (hptr : p.toNat + (first :: tail).length ≤ 2^64)
    (hfloor : 32 ≤ s0.sp.toNat) (hpc : s0.pc = tchPl0.base + 340#64)
    (hrun : s0.status = .Running) (hsp : s0.spAligned = true)
    (hx8 : s0.readReg64 .x8 = BitVec.ofNat 64 (first :: tail).length) :
    SepWP (tchPurePC0.rebase tchPl0.base (fun _ => none)) (tchPl0.base + 756#64) s0
      (⌜alloyRlpTierCHeapMultiLib.CodeLoaded tchMpl s0.mem⌝ ∗
        inputBytes p (first :: tail) ∗ ((s0.sp + 8#64) ↦₆₄ p) ∗
        ((s0.sp + 16#64) ↦₆₄ BitVec.ofNat 64 (first :: tail).length) ∗
        memRegion (s0.sp + 24#64) 24 ∗ memRegion (s0.sp - 32#64) 32)
      (appendChildErrorPost s0 p (first :: tail) e) := by
  apply SepWP.pure_elim
  intro hcl
  apply MultiPlacedLib.seq_codeLoaded (mid := tchPl0.base + 552#64) hcl
  have hp : 129 ≤ first.toNat := by simp only [ScalarFallback] at hf; omega
  have hslow : 8 < first.toNat - 128 ∨ (first :: tail).length ≤ first.toNat - 128 := by
    simp only [ScalarFallback, List.length_cons] at hf ⊢
    omega
  refine SepWP.bind_sepPost (appendCore_to_slow_pure s0 first tail p hp hslow hb hpc hrun hsp hx8)
    (F := ((s0.sp + 16#64) ↦₆₄ BitVec.ofNat 64 (first :: tail).length) ∗
      memRegion (s0.sp + 24#64) 24 ∗ memRegion (s0.sp - 32#64) 32) (by sep_frame) ?_
  intro sm hpcm hrunm hm
  apply SepWP.done hpcm hrunm
  intro hclm
  rcases hm with ⟨h8m, h9m, hstable⟩
  have hspm : sm.sp = s0.sp := hstable.1
  obtain ⟨⟨em, hem, hcode⟩, htag⟩ := scalar_fallback_model 8 (by decide) (first :: tail) hf
  change decodeU64 (first :: tail) = .error em at hem
  rw [hd] at hem
  have heq : e = em := Except.error.inj hem
  subst em
  refine SepWP.done_sepPost
    (appendCore_slow_call_pure sm (first :: tail) p hf hb hptr (by simpa only [hspm] using hfloor)
      hpcm hrunm (by simpa only [State.spAligned, hspm] using hsp))
    (F := emp) ?_ ?_ ?_
  · rw [sepConj_emp]
    apply Entails.pure_right hclm
    simp only [hspm]
    sep_frame
  · intro sf _ _ hh
    refine ⟨u8SlowTag (first :: tail), htag, hh.2.2.1,
      (append_scalar_error_code _ htag).trans hcode, ?_⟩
    apply appendChildReturnStable_trans (appendItemStable_to_return hstable)
    exact ⟨hh.1, hh.2.1, hh.2.2.2⟩
  · simp only [sepConj_emp, hspm]
    exact Entails.refl _

end CaseStudies.AlloyRlp.Proofs
