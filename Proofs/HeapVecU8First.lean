module

public import CaseStudies.AlloyRlp.Proofs.HeapVecU8FirstSlow

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false
attribute [local irreducible] u8SlowTag

/-- Fast first-item errors preserve the output argument as well as the
allocator-independent cleanup state. -/
theorem heapVecU8_pure_first_zero [RlpHeapPlaced] (s0 : State)
    (p : BitVec 64) (tail : List UInt8)
    (hpc : s0.pc = heapPl12.base + 380#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) :
    SepWP (heapPurePC12.rebase heapPl12.base (fun _ => none)) (heapPl12.base + 708#64) s0
      (heapU8LoopLocals s0.sp p 1#64 0 0 (0 :: tail).length ∗ inputBytes p (0 :: tail))
      (sepPost (fun sf =>
        sf.readReg64 .x2 = s0.readReg64 .x2 ∧
        sf.readReg64 .x19 = s0.readReg64 .x19 ∧ heapU8CleanupStable s0 sf)
        (heapU8LoopLocals s0.sp p 1#64 0 0 (0 :: tail).length ∗ inputBytes p (0 :: tail))) := by
  unfold heapU8LoopLocals heapU8CleanupStable MallocngProcPreserved inputBytes
  simp only [List.map_cons, pointsToBytesRO_cons]
  wp_steps
  wp_done

theorem heapVecU8_pure_first_besu [RlpHeapPlaced] (s0 : State)
    (p : BitVec 64) (second : UInt8) (tail : List UInt8)
    (hs : second.toNat < 128) (hb : (129 :: second :: tail).length < 2^64)
    (hpc : s0.pc = heapPl12.base + 380#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hx8 : s0.readReg64 .x8 = BitVec.ofNat 64 (129 :: second :: tail).length) :
    SepWP (heapPurePC12.rebase heapPl12.base (fun _ => none)) (heapPl12.base + 708#64) s0
      (heapU8LoopLocals s0.sp p 1#64 0 0 (129 :: second :: tail).length ∗
        inputBytes p (129 :: second :: tail))
      (sepPost (fun sf =>
        sf.readReg64 .x2 = s0.readReg64 .x2 ∧
        sf.readReg64 .x19 = 3#64 ∧ heapU8CleanupStable s0 sf)
        (heapU8LoopLocals s0.sp p 1#64 0 0 (129 :: second :: tail).length ∗
          inputBytes p (129 :: second :: tail))) := by
  have hv : second.toBitVec.toNat = second.toNat := rfl
  have hsign : (BitVec.signExtend 32 second.toBitVec).getLsbD 31 = false := by bv_bits
  have htwo : BitVec.ofNat 64 (129 :: second :: tail).length ≠ 1#64 := by
    simp only [List.length_cons] at *; bv_arith
  simp only [Reg.x8] at hx8
  unfold heapU8LoopLocals heapU8CleanupStable MallocngProcPreserved inputBytes
  simp only [List.map_cons, pointsToBytesRO_cons]
  wp_steps
  wp_done

/-- Every first-item error reaches cleanup with the exact output argument.
This includes all outlined-helper errors and both inline rejection paths. -/
theorem heapVecU8_pure_first_error [RlpHeapPlaced] (s0 : State)
    (first : UInt8) (tail : List UInt8) (p out : BitVec 64)
    (e : DecodeError) (he : decodeUInt 1 (first :: tail) = .error e)
    (hb : (first :: tail).length < 2^64) (hfit : p.toNat + (first :: tail).length ≤ 2^64)
    (hpc : s0.pc = heapPl12.base + 380#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hcl : alloyRlpHeapMultiLib.CodeLoaded heapMpl s0.mem)
    (hfp : s0.readReg64 .fp = s0.sp + 64#64)
    (hx8 : s0.readReg64 .x8 = BitVec.ofNat 64 (first :: tail).length)
    (hx19 : s0.readReg64 .x19 = 1#64)
    (hx2 : s0.readReg64 .x2 = out) (hx22 : s0.readReg64 .x22 = out) :
    SepWP (heapPurePC12.rebase heapPl12.base (fun _ => none)) (heapPl12.base + 708#64) s0
      (heapU8LoopLocals s0.sp p 1#64 0 0 (first :: tail).length ∗
        inputBytes p (first :: tail) ∗ memRegion (s0.sp + 40#64) 16)
      (sepPost (fun sf =>
        sf.readReg64 .x2 = out ∧
        (∃ index : Nat, index < 10 ∧ heapU8ErrorCode index = e.code ∧
          sf.readReg64 .x19 = BitVec.ofNat 64 index) ∧ heapU8CleanupStable s0 sf)
        ((s0.sp ↦₆₄ 0#64) ∗ ((s0.sp + 8#64) ↦₆₄ 1#64) ∗
          ((s0.sp + 16#64) ↦₆₄ 0#64) ∗ memRegion (s0.sp + 24#64) 32 ∗
          inputBytes p (first :: tail))) := by
  rcases heap_u8_error_cases first tail e he with hf | ⟨rfl, rfl⟩ |
      ⟨second, rest, rfl, rfl, hs, rfl⟩
  · refine SepWP.done_sepPost
      (heapVecU8_pure_item_slow_error s0 first tail p 1#64 0 0 hf hb hfit
        hpc hrun hsp hcl hfp hx8) (F := emp) (by sep_frame) ?_ (by sep_entail)
    intro sf _ _ hp
    exact ⟨hp.2.1.trans hx22,
      ⟨u8SlowTag (first :: tail), by have := (u8_fallback_model _ hf).2; omega,
        heapU8ErrorCode_of_error _ e hf he, hp.1⟩, hp.2.2⟩
  · refine SepWP.done_sepPost (heapVecU8_pure_first_zero s0 p tail hpc hrun hsp)
      (F := memRegion (s0.sp + 40#64) 16) (by sep_frame) ?_ ?_
    · intro sf _ _ hp
      exact ⟨hp.1.trans hx2, ⟨1, by decide, rfl, hp.2.1.trans hx19⟩, hp.2.2⟩
    · exact Entails.trans (by sep_entail)
        (Entails.trans (sepConj_mono
          (heapU8_error_locals s0.sp p 1#64 0 0 (0 :: tail).length)
          (Entails.refl (inputBytes p (0 :: tail)))) (by sep_entail))
  · refine SepWP.done_sepPost
      (heapVecU8_pure_first_besu s0 p second rest hs hb hpc hrun hsp hx8)
      (F := memRegion (s0.sp + 40#64) 16) (by sep_frame) ?_ ?_
    · intro sf _ _ hp
      exact ⟨hp.1.trans hx2, ⟨3, by decide, rfl, hp.2.1⟩, hp.2.2⟩
    · exact Entails.trans (by sep_entail)
        (Entails.trans (sepConj_mono
          (heapU8_error_locals s0.sp p 1#64 0 0 (129 :: second :: rest).length)
          (Entails.refl (inputBytes p (129 :: second :: rest)))) (by sep_entail))

/-- Full first-error continuation, including the real no-free branch and RET,
independent of whether the enclosing list used a short or long header. -/
theorem heapVecU8_pure_first_error_return [RlpHeapPlaced] (entry s0 : State)
    (first : UInt8) (tail : List UInt8) (p out : BitVec 64)
    (e : DecodeError) (he : decodeUInt 1 (first :: tail) = .error e)
    (hb : (first :: tail).length < 2^64) (hfit : p.toNat + (first :: tail).length ≤ 2^64)
    (hpc : s0.pc = heapPl12.base + 380#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hcl : alloyRlpHeapMultiLib.CodeLoaded heapMpl s0.mem)
    (hfp : s0.readReg64 .fp = s0.sp + 64#64)
    (hx8 : s0.readReg64 .x8 = BitVec.ofNat 64 (first :: tail).length)
    (hx19 : s0.readReg64 .x19 = 1#64)
    (hx2 : s0.readReg64 .x2 = out) (hx22 : s0.readReg64 .x22 = out)
    (hx25 : s0.readReg64 .x25 = entry.readReg64 .x25)
    (hx26 : s0.readReg64 .x26 = entry.readReg64 .x26)
    (hx27 : s0.readReg64 .x27 = entry.readReg64 .x27)
    (hx28 : s0.readReg64 .x28 = entry.readReg64 .x28)
    (hv : calleeSavedVRegs s0 = calleeSavedVRegs entry) :
    SepWP (heapPurePC12.rebase heapPl12.base (fun _ => none)) (entry.readReg64 .lr) s0
      (heapU8LoopLocals s0.sp p 1#64 0 0 (first :: tail).length ∗
        inputBytes p (first :: tail) ∗ memRegion (s0.sp + 40#64) 24 ∗
        heapU8SavedRegs s0.sp entry ∗ memRegion out 40 ∗
        pointsToBytesRO (heapMpl.ρ heapErrorTableSym) alloyRlpHeapPlacedData1)
      (sepPost (fun sf =>
        sf.readReg64 .x0 = BitVec.ofNat 64 e.code ∧ sf.sp = s0.sp + 128#64 ∧
        CalleeSavedPreserved entry sf ∧ MallocngProcPreserved s0 sf)
        (inputBytes p (first :: tail) ∗ memRegion s0.sp 128 ∗
          pointsToBytes out ((heapRecord 0 0 { error := e.code }).map UInt8.toBitVec) ∗
          pointsToBytesRO (heapMpl.ρ heapErrorTableSym) alloyRlpHeapPlacedData1)) := by
  wp_conv_pre => rw [memRegion_split (s0.sp + 40#64) 16 8 (by decide)]
  apply MultiPlacedLib.seq_codeLoaded (mid := heapPl12.base + 708#64) hcl
  refine SepWP.bind_sepPost
    (heapVecU8_pure_first_error s0 first tail p out e he hb hfit hpc hrun hsp hcl hfp
      hx8 hx19 hx2 hx22)
    (F := memRegion (s0.sp + 56#64) 8 ∗ heapU8SavedRegs s0.sp entry ∗
      memRegion out 40 ∗ pointsToBytesRO (heapMpl.ρ heapErrorTableSym) alloyRlpHeapPlacedData1)
    (by sep_frame) ?_
  intro sm hpcm hrunm hm
  rcases hm with ⟨h2m, ⟨index, hi, hcode, h19m⟩, hstablem⟩
  have hspm := hstablem.1
  apply SepWP.done hpcm hrunm
  intro hclm
  apply MultiPlacedLib.seq_codeLoaded (mid := heapPl12.base + 260#64) hclm
  refine SepWP.bind_sepPost (heapVecU8_pure_cleanup_skip sm hpcm hrunm
      (by simpa only [State.spAligned, hspm] using hsp))
    (F := ((s0.sp + 8#64) ↦₆₄ 1#64) ∗ ((s0.sp + 16#64) ↦₆₄ 0#64) ∗
      memRegion (s0.sp + 24#64) 32 ∗ inputBytes p (first :: tail) ∗
      memRegion (s0.sp + 56#64) 8 ∗ heapU8SavedRegs s0.sp entry ∗
      memRegion out 40 ∗ pointsToBytesRO (heapMpl.ρ heapErrorTableSym) alloyRlpHeapPlacedData1)
    (by rw [hspm]; sep_frame) ?_
  intro sa hpca hruna ha
  rcases ha with ⟨h2a, h19a, hstablea⟩
  have hstable := heapU8CleanupStable_trans hstablem hstablea
  rcases hstable with ⟨hspa, _, h25a, h26a, h27a, h28a, hva, hproca⟩
  apply SepWP.done hpca hruna
  intro _
  refine SepWP.done_sepPost (heapVecU8_pure_error_return entry sa out index hi hpca hruna
      (by simpa only [State.spAligned, hspa] using hsp) (h2a.trans h2m)
      (h19a.trans h19m) (h25a.trans hx25) (h26a.trans hx26) (h27a.trans hx27)
      (h28a.trans hx28) (hva.trans hv))
    (F := inputBytes p (first :: tail)) ?_ ?_ ?_
  · rw [hspa, hspm]
    apply Entails.trans (Q := memRegion s0.sp 64 ∗ heapU8SavedRegs s0.sp entry ∗
      memRegion out 40 ∗ pointsToBytesRO (heapMpl.ρ heapErrorTableSym)
        alloyRlpHeapPlacedData1 ∗ inputBytes p (first :: tail))
    · exact Entails.trans (by sep_entail)
        (sepConj_mono_left (heapU8_empty_error_frame s0.sp))
    · sep_entail
  · intro sf _ _ hret
    refine ⟨by simpa only [hcode] using hret.1,
      by simpa only [hspa] using hret.2.1, hret.2.2.1, ?_⟩
    unfold MallocngProcPreserved at *
    simp_all
  · rw [hspa, hcode]
    sep_entail

end CaseStudies.AlloyRlp.Proofs
