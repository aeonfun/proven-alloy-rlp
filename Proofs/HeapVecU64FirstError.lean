module

public import CaseStudies.AlloyRlp.Proofs.HeapVecU64ItemError

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Empty RawVec cleanup skips free on the typed dangling data pointer. -/
theorem heapVecU64_cleanup_empty [RlpHeapPlaced] (s0 : State)
    (hpc : s0.pc = heapPl11.base + 268#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) :
    SepWP (heapPurePC11.rebase heapPl11.base (fun _ => none)) (heapPl11.base + 284#64) s0
      (s0.sp ↦₆₄ 0#64)
      (sepPost (fun sf => sf.readReg64 .x20 = s0.readReg64 .x20 ∧ heapU64CleanupStable s0 sf)
        (s0.sp ↦₆₄ 0#64)) := by
  unfold heapU64CleanupStable MallocngProcPreserved
  wp_steps
  wp_done

theorem heapU64_empty_error_frame (sp data : BitVec 64) :
    (sp ↦₆₄ 0#64) ∗ ((sp + 8#64) ↦₆₄ data) ∗ ((sp + 16#64) ↦₆₄ 0#64) ∗
      memRegion (sp + 24#64) 32 ∗ memRegion (sp + 56#64) 8 ⊢ memRegion sp 64 := by
  rw [memRegion_split sp 8 56 (by decide),
    memRegion_split (sp + 8#64) 8 48 (by decide),
    memRegion_split (sp + 8#64 + 8#64) 8 40 (by decide),
    memRegion_split (sp + 8#64 + 8#64 + 8#64) 32 8 (by decide)]
  sep_entail

/-- An error before the first allocation clears HeapOut and returns with the
whole decoder frame restored. Every scalar error uses the actual machine path,
including the outlined callee's real stack, and no allocator call is made. -/
theorem heapVecU64_first_error_return [RlpHeapPlaced] (entry s0 : State)
    (first : UInt8) (tail : List UInt8) (p data out : BitVec 64)
    (e : DecodeError) (he : decodeUInt 8 (first :: tail) = .error e)
    (hb : (first :: tail).length < 2^64) (hfit : p.toNat + (first :: tail).length ≤ 2^64)
    (hsps : 32 ≤ s0.sp.toNat)
    (hpc : s0.pc = heapPl11.base + 420#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hcl : alloyRlpHeapMultiLib.CodeLoaded heapMpl s0.mem)
    (hfp : s0.readReg64 .fp = s0.sp + 64#64)
    (hx8 : s0.readReg64 .x8 = BitVec.ofNat 64 (first :: tail).length)
    (hx20 : s0.readReg64 .x20 = 1#64) (hx19 : s0.readReg64 .x19 = out)
    (hx26 : s0.readReg64 .x26 = entry.readReg64 .x26)
    (hx27 : s0.readReg64 .x27 = entry.readReg64 .x27)
    (hx28 : s0.readReg64 .x28 = entry.readReg64 .x28)
    (hv : calleeSavedVRegs s0 = calleeSavedVRegs entry) :
    SepWP (heapPurePC11.rebase heapPl11.base (fun _ => none)) (entry.readReg64 .lr) s0
      ((heapU64LoopLocals s0.sp p data 0 0 (first :: tail).length ∗
        inputBytes p (first :: tail) ∗ memRegion (s0.sp + 40#64) 16 ∗
        memRegion (s0.sp - 32#64) 32) ∗
        memRegion (s0.sp + 56#64) 8 ∗ heapU64SavedRegs s0.sp entry ∗ memRegion out 40 ∗
        pointsToBytesRO (heapMpl.ρ heapErrorTableSym) alloyRlpHeapPlacedData1)
      (sepPost (fun sf => sf.readReg64 .x0 = BitVec.ofNat 64 e.code ∧
        sf.sp = s0.sp + 144#64 ∧ CalleeSavedPreserved entry sf ∧ MallocngProcPreserved s0 sf)
        (inputBytes p (first :: tail) ∗ memRegion s0.sp 144 ∗
          pointsToBytes out ((heapRecord 0 0 { error := e.code }).map UInt8.toBitVec) ∗
          pointsToBytesRO (heapMpl.ρ heapErrorTableSym) alloyRlpHeapPlacedData1 ∗
          memRegion (s0.sp - 32#64) 32)) := by
  apply MultiPlacedLib.seq_codeLoaded (mid := heapPl11.base + 268#64) hcl
  refine SepWP.bind_sepPost
    (heapVecU64_item_error s0 first tail p data 0 0 e he hb hfit hsps hpc hrun hsp hcl hfp hx8 hx20)
    (F := memRegion (s0.sp + 56#64) 8 ∗ heapU64SavedRegs s0.sp entry ∗ memRegion out 40 ∗
      pointsToBytesRO (heapMpl.ρ heapErrorTableSym) alloyRlpHeapPlacedData1) (by sep_frame) ?_
  intro sm hpcm hrunm hm
  rcases hm with ⟨⟨index, hi, hcode, h20m⟩, hstablem⟩
  rcases hstablem with ⟨hspm, h19m, h26m, h27m, h28m, hvm, hprocm⟩
  apply SepWP.done hpcm hrunm
  intro hclm
  apply MultiPlacedLib.seq_codeLoaded (mid := heapPl11.base + 284#64) hclm
  refine SepWP.bind_sepPost (heapVecU64_cleanup_empty sm hpcm hrunm
      (by simpa only [State.spAligned, hspm] using hsp))
    (F := ((s0.sp + 8#64) ↦₆₄ data) ∗ ((s0.sp + 16#64) ↦₆₄ 0#64) ∗
      memRegion (s0.sp + 24#64) 32 ∗ inputBytes p (first :: tail) ∗
      memRegion (s0.sp - 32#64) 32 ∗ memRegion (s0.sp + 56#64) 8 ∗
      heapU64SavedRegs s0.sp entry ∗ memRegion out 40 ∗
      pointsToBytesRO (heapMpl.ρ heapErrorTableSym) alloyRlpHeapPlacedData1)
    (by rw [hspm]; sep_frame) ?_
  intro st hpct hrunt ht
  rcases ht with ⟨h20t, hstablet⟩
  have hstable := heapU64CleanupStable_trans
    ⟨hspm, h19m, h26m, h27m, h28m, hvm, hprocm⟩ hstablet
  rcases hstable with ⟨hspt, h19t, h26t, h27t, h28t, hvt, hproct⟩
  apply SepWP.done hpct hrunt
  intro _
  have htail := heapVecU64_error_return entry st out index hi hpct hrunt
      (by simpa only [State.spAligned, hspt] using hsp)
      (h19t.trans hx19) (h20t.trans h20m) (h26t.trans hx26) (h27t.trans hx27) (h28t.trans hx28) (hvt.trans hv)
  refine SepWP.done_sepPost htail
    (F := inputBytes p (first :: tail) ∗ memRegion (s0.sp - 32#64) 32) ?_ ?_ ?_
  · rw [hspt, hspm]
    apply Entails.trans (Q := memRegion s0.sp 64 ∗ heapU64SavedRegs s0.sp entry ∗
      memRegion out 40 ∗ pointsToBytesRO (heapMpl.ρ heapErrorTableSym)
        alloyRlpHeapPlacedData1 ∗ inputBytes p (first :: tail) ∗ memRegion (s0.sp - 32#64) 32)
    · exact Entails.trans (by sep_entail)
        (sepConj_mono_left (heapU64_empty_error_frame s0.sp data))
    · sep_entail
  · intro sf _ _ hf
    rcases hf with ⟨h0f, hspf, hcsf, hprocf⟩
    refine ⟨by simpa only [hcode] using h0f, by simpa only [hspt] using hspf, hcsf, ?_⟩
    unfold MallocngProcPreserved at *
    simp_all
  · rw [hspt, hcode]
    sep_entail

end CaseStudies.AlloyRlp.Proofs
