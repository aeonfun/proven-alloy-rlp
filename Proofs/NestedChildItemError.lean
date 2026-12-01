module

public import CaseStudies.AlloyRlp.Proofs.NestedChildFallbackComplete

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- A failed scalar leaves only the capacity/data/initialized-length words
live; the cursor and all scalar scratch are still owned by the child frame. -/
theorem nestedChild_error_locals (sp p data : BitVec 64) (capacity length remaining : Nat) :
    heapU8LoopLocals sp p data capacity length remaining ∗ memRegion (sp + 40#64) 40 ⊢
      (sp ↦₆₄ BitVec.ofNat 64 capacity) ∗ ((sp + 8#64) ↦₆₄ data) ∗
        ((sp + 16#64) ↦₆₄ BitVec.ofNat 64 length) ∗ memRegion (sp + 24#64) 56 := by
  unfold heapU8LoopLocals
  rw [memRegion_split (sp + 24#64) 8 48 (by decide),
    show sp + 24#64 + 8#64 = sp + 32#64 by bv_arith,
    memRegion_split (sp + 32#64) 8 40 (by decide),
    show sp + 32#64 + 8#64 = sp + 40#64 by bv_arith]
  sep_entail

/-- Every reviewed scalar error follows an actual child instruction path to
error-result construction, at any current capacity and initialized length.
The ordinary and outlined errors all preserve the complete owned frame. -/
theorem pure_nestedChild_item_error [RlpTierCHeapPlaced] (s0 : State)
    (first : UInt8) (tail : List UInt8) (p data : BitVec 64) (capacity length : Nat)
    (e : DecodeError) (he : decodeUInt 1 (first :: tail) = .error e)
    (hb : (first :: tail).length < 2^64) (hfit : p.toNat + (first :: tail).length ≤ 2^64)
    (hpc : s0.pc = nestedChildPl10.base + 400#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hfp : s0.readReg64 .fp = s0.sp + 80#64)
    (hx8 : s0.readReg64 .x8 = BitVec.ofNat 64 (first :: tail).length)
    (hx19 : s0.readReg64 .x19 = 1#64)
    (hx0 : s0.readReg64 .x0 = s0.readReg64 .x21)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem) :
    SepWP (nestedChildPurePC10.rebase nestedChildPl10.base (fun _ => none))
      (nestedChildPl10.base + 740#64) s0
      (heapU8LoopLocals s0.sp p data capacity length (first :: tail).length ∗
        inputBytes p (first :: tail) ∗ memRegion (s0.sp + 40#64) 40)
      (sepPost (fun sf =>
        (∃ index : Nat, index < 10 ∧ heapU8ErrorCode index = e.code ∧
          sf.readReg64 .x19 = BitVec.ofNat 64 index) ∧
        sf.readReg64 .x0 = s0.readReg64 .x21 ∧ nestedChildCleanupStable s0 sf)
        ((s0.sp ↦₆₄ BitVec.ofNat 64 capacity) ∗ ((s0.sp + 8#64) ↦₆₄ data) ∗
          ((s0.sp + 16#64) ↦₆₄ BitVec.ofNat 64 length) ∗
          memRegion (s0.sp + 24#64) 56 ∗ inputBytes p (first :: tail))) := by
  rcases heap_u8_error_cases first tail e he with hslow | ⟨rfl, rfl⟩ | ⟨second, rest, rfl, rfl, hs, rfl⟩
  · apply MultiPlacedLib.seq_codeLoaded (mid := nestedChildPl10.base + 476#64) hcl
    refine SepWP.bind_sepPost
      (pure_nestedChild_fallback_enter s0 first tail p data capacity length hslow hb hpc hrun hsp hx8)
      (F := memRegion (s0.sp + 40#64) 40) (by sep_frame) ?_
    intro sm hpcm hrunm hstablem
    have hspm := hstablem.1
    have hfpm := hstablem.2.1
    apply SepWP.done hpcm hrunm
    intro hclm
    refine SepWP.done_sepPost
      (pure_nestedChild_fallback_complete sm (first :: tail) p data capacity length hslow hb hfit
        hpcm hrunm (by simpa only [State.spAligned, hspm] using hsp)
        (by rw [hfpm, hspm]; exact hfp) hclm)
      (F := emp) (by rw [hspm]; sep_frame) ?_ ?_
    · intro sf _ _ hf
      rcases hf with ⟨h19f, h0f, hstablef⟩
      have htag := (u8_fallback_model (first :: tail) hslow).2
      refine ⟨⟨u8SlowTag (first :: tail), by omega,
        heapU8ErrorCode_of_error (first :: tail) e hslow he, h19f⟩, ?_, ?_⟩
      · exact h0f.trans hstablem.2.2.2.1
      · unfold nestedChildCleanupStable nestedChildErrorStable MallocngProcPreserved at *
        simp_all
    · rw [hspm]
      sep_entail
  · refine SepWP.done_sepPost (pure_nestedChild_item_zero_error s0 p data capacity length tail hpc hrun hsp)
      (F := memRegion (s0.sp + 40#64) 40) (by simp only [inputBytes]; sep_frame) ?_ ?_
    · intro sf _ _ hf
      rcases hf with ⟨h19f, hstablef⟩
      refine ⟨⟨1, by decide, rfl, h19f.trans hx19⟩, ?_, ?_⟩
      · exact hstablef.2.2.1.trans hx0
      · unfold nestedChildCleanupStable nestedChildErrorStable MallocngProcPreserved at *
        simp_all
    · apply Entails.trans (Q :=
        (heapU8LoopLocals s0.sp p data capacity length (0 :: tail).length ∗
          memRegion (s0.sp + 40#64) 40) ∗ inputBytes p (0 :: tail)) (by simp only [inputBytes]; sep_entail)
        (Entails.trans (sepConj_mono_left (nestedChild_error_locals s0.sp p data capacity length (0 :: tail).length))
          (by simp only [sepConj_assoc]; exact Entails.refl _))
  · refine SepWP.done_sepPost
      (pure_nestedChild_item_besu_error s0 p data capacity length second rest hs hb hpc hrun hsp hx8)
      (F := memRegion (s0.sp + 40#64) 40) (by simp only [inputBytes]; sep_frame) ?_ ?_
    · intro sf _ _ hf
      rcases hf with ⟨h19f, hstablef⟩
      refine ⟨⟨3, by decide, rfl, h19f⟩, ?_, ?_⟩
      · exact hstablef.2.2.1.trans hx0
      · unfold nestedChildCleanupStable nestedChildErrorStable MallocngProcPreserved at *
        simp_all
    · apply Entails.trans (Q :=
        (heapU8LoopLocals s0.sp p data capacity length (129 :: second :: rest).length ∗
          memRegion (s0.sp + 40#64) 40) ∗ inputBytes p (129 :: second :: rest))
        (by simp only [inputBytes]; sep_entail)
        (Entails.trans (sepConj_mono_left (nestedChild_error_locals s0.sp p data capacity length (129 :: second :: rest).length))
          (by simp only [sepConj_assoc]; exact Entails.refl _))

end CaseStudies.AlloyRlp.Proofs
