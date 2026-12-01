module

public import CaseStudies.AlloyRlp.Proofs.HeapVecU8PurePaths
public import CaseStudies.AlloyRlp.Proofs.HeapVecU8FirstError

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false
attribute [local irreducible] u8SlowTag

/-- The real zero-capacity cleanup branch skips free and preserves x2. -/
theorem heapVecU8_pure_cleanup_skip [RlpHeapPlaced] (s0 : State)
    (hpc : s0.pc = heapPl12.base + 708#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) :
    SepWP (heapPurePC12.rebase heapPl12.base (fun _ => none)) (heapPl12.base + 260#64) s0
      (s0.sp ↦₆₄ 0#64)
      (sepPost (fun sf =>
        sf.readReg64 .x2 = s0.readReg64 .x2 ∧
        sf.readReg64 .x19 = s0.readReg64 .x19 ∧ heapU8CleanupStable s0 sf)
        (s0.sp ↦₆₄ 0#64)) := by
  unfold heapU8CleanupStable MallocngProcPreserved
  wp_steps
  wp_done

theorem heapU8_empty_error_frame (sp : BitVec 64) :
    (sp ↦₆₄ 0#64) ∗ ((sp + 8#64) ↦₆₄ 1#64) ∗ ((sp + 16#64) ↦₆₄ 0#64) ∗
      memRegion (sp + 24#64) 32 ∗ memRegion (sp + 56#64) 8 ⊢ memRegion sp 64 := by
  rw [memRegion_split sp 8 56 (by decide),
    memRegion_split (sp + 8#64) 8 48 (by decide),
    memRegion_split (sp + 8#64 + 8#64) 8 40 (by decide),
    memRegion_split (sp + 8#64 + 8#64 + 8#64) 32 8 (by decide)]
  sep_entail

/-- Complete first-item slow failure through the actual helper, zero-capacity
free bypass, error table and RET. The no-syscall proof device is used only to
recover the untouched allocator frame when this is lifted to the real export. -/
theorem heapVecU8_pure_first_slow_return [RlpHeapPlaced] (entry s0 : State)
    (first : UInt8) (tail : List UInt8) (p out : BitVec 64)
    (hf : U8Fallback (first :: tail)) (hb : (first :: tail).length < 2^64)
    (hfit : p.toNat + (first :: tail).length ≤ 2^64)
    (hpc : s0.pc = heapPl12.base + 380#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hcl : alloyRlpHeapMultiLib.CodeLoaded heapMpl s0.mem)
    (hfp : s0.readReg64 .fp = s0.sp + 64#64)
    (hx8 : s0.readReg64 .x8 = BitVec.ofNat 64 (first :: tail).length)
    (hx22 : s0.readReg64 .x22 = out)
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
        sf.readReg64 .x0 = BitVec.ofNat 64 (heapU8ErrorCode (u8SlowTag (first :: tail))) ∧
        sf.sp = s0.sp + 128#64 ∧ CalleeSavedPreserved entry sf ∧ MallocngProcPreserved s0 sf)
        (inputBytes p (first :: tail) ∗ memRegion s0.sp 128 ∗
          pointsToBytes out ((heapRecord 0 0
            { error := heapU8ErrorCode (u8SlowTag (first :: tail)) }).map UInt8.toBitVec) ∗
          pointsToBytesRO (heapMpl.ρ heapErrorTableSym) alloyRlpHeapPlacedData1)) := by
  wp_conv_pre => rw [memRegion_split (s0.sp + 40#64) 16 8 (by decide)]
  apply MultiPlacedLib.seq_codeLoaded (mid := heapPl12.base + 708#64) hcl
  refine SepWP.bind_sepPost
    (heapVecU8_pure_item_slow_error s0 first tail p 1#64 0 0 hf hb hfit
      hpc hrun hsp hcl hfp hx8)
    (F := memRegion (s0.sp + 56#64) 8 ∗ heapU8SavedRegs s0.sp entry ∗
      memRegion out 40 ∗ pointsToBytesRO (heapMpl.ρ heapErrorTableSym) alloyRlpHeapPlacedData1)
    (by sep_frame) ?_
  intro sm hpcm hrunm hm
  rcases hm with ⟨h19m, h2m, hstablem⟩
  have hspm := hstablem.1
  apply SepWP.done hpcm hrunm
  intro hclm
  apply MultiPlacedLib.seq_codeLoaded (mid := heapPl12.base + 260#64) hclm
  refine SepWP.bind_sepPost
    (heapVecU8_pure_cleanup_skip sm hpcm hrunm
      (by simpa only [State.spAligned, hspm] using hsp))
    (F := ((s0.sp + 8#64) ↦₆₄ 1#64) ∗ ((s0.sp + 16#64) ↦₆₄ 0#64) ∗
      memRegion (s0.sp + 24#64) 32 ∗ inputBytes p (first :: tail) ∗
      memRegion (s0.sp + 56#64) 8 ∗ heapU8SavedRegs s0.sp entry ∗
      memRegion out 40 ∗ pointsToBytesRO (heapMpl.ρ heapErrorTableSym) alloyRlpHeapPlacedData1)
    (by rw [hspm]; sep_frame) ?_
  intro sa hpca hruna ha
  rcases ha with ⟨h2a, h19a, hstablea⟩
  have hstable := heapU8CleanupStable_trans hstablem hstablea
  rcases hstable with ⟨hspa, h22a, h25a, h26a, h27a, h28a, hva, hproca⟩
  apply SepWP.done hpca hruna
  intro _
  refine SepWP.done_sepPost
    (heapVecU8_pure_error_return entry sa out (u8SlowTag (first :: tail))
      (by have := (u8_fallback_model _ hf).2; omega)
      hpca hruna (by simpa only [State.spAligned, hspa] using hsp)
      (h2a.trans (h2m.trans hx22)) (h19a.trans h19m)
      (h25a.trans hx25) (h26a.trans hx26) (h27a.trans hx27) (h28a.trans hx28)
      (hva.trans hv))
    (F := inputBytes p (first :: tail)) ?_ ?_ ?_
  · rw [hspa, hspm]
    apply Entails.trans (Q := memRegion s0.sp 64 ∗ heapU8SavedRegs s0.sp entry ∗
      memRegion out 40 ∗ pointsToBytesRO (heapMpl.ρ heapErrorTableSym)
        alloyRlpHeapPlacedData1 ∗ inputBytes p (first :: tail))
    · exact Entails.trans (by sep_entail)
        (sepConj_mono_left (heapU8_empty_error_frame s0.sp))
    · sep_entail
  · intro sf _ _ hret
    refine ⟨hret.1, by simpa only [hspa] using hret.2.1, hret.2.2.1, ?_⟩
    unfold MallocngProcPreserved at *
    simp_all
  · rw [hspa]
    sep_entail

end CaseStudies.AlloyRlp.Proofs
