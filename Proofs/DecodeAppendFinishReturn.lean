module

public import CaseStudies.AlloyRlp.Proofs.DecodeAppendGrowPure

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option Elab.async false

/-- Both actual allocator-return branches test the returned pointer before
initializing the success record and restoring the whole finish_grow frame. -/
theorem append_finish_allocator_return_pure [RlpTierCHeapPlaced] (realloc : Bool) (entry s0 : State)
    (out data : BitVec 64) (request : Nat)
    (hdata : data ≠ 0#64)
    (hpc : s0.pc = tchPl8.base + (if realloc then 176#64 else 200#64)) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx0 : s0.readReg64 .x0 = data)
    (hx19 : s0.readReg64 .x19 = out)
    (hx20 : s0.readReg64 .x20 = BitVec.ofNat 64 request)
    (hstable : appendFinishStable entry s0) :
    SepWP (tchPurePC8.rebase tchPl8.base (fun _ => none)) (entry.readReg64 .lr) s0
      (memRegion out 24 ∗ appendFinishSaved s0.sp entry)
      (sepPost (fun sf =>
        sf.sp = s0.sp + 48#64 ∧ CalleeSavedPreserved entry sf ∧
        sf.readReg64 .lr = entry.readReg64 .lr ∧ MallocngProcPreserved entry sf)
        ((out ↦₆₄ 0#64) ∗ ((out + 8#64) ↦₆₄ data) ∗
          ((out + 16#64) ↦₆₄ BitVec.ofNat 64 request) ∗ memRegion s0.sp 48)) := by
  simp only [Reg.x0, Reg.x19, Reg.x20] at hx0 hx19 hx20
  rcases hstable with ⟨h22, h23, h24, h25, h26, h27, h28, hv, hproc⟩
  unfold MallocngProcPreserved at hproc
  rcases hproc with ⟨hfs, htrace, htp, hstart, horacle, hsym, hsignal⟩
  wp_conv_pre => rw [memRegion_split out 8 16 (by decide),
    memRegion_split (out + 8#64) 8 8 (by decide)]
  simp only [memRegion_eight, sepExists_sepConj_left, sepExists_sepConj_right]
  repeat' (apply SepWP.exists_elim; intro)
  unfold appendFinishSaved
  cases realloc <;> simp only [Bool.false_eq_true, ↓reduceIte] at hpc
  all_goals wp_steps
  all_goals unfold CalleeSavedPreserved MallocngProcPreserved
  all_goals rw [memRegion_split s0.sp 8 40 (by decide),
    memRegion_split (s0.sp + 8#64) 8 32 (by decide),
    memRegion_split (s0.sp + 8#64 + 8#64) 8 24 (by decide),
    memRegion_split (s0.sp + 8#64 + 8#64 + 8#64) 8 16 (by decide),
    memRegion_split (s0.sp + 8#64 + 8#64 + 8#64 + 8#64) 8 8 (by decide)]
  all_goals wp_done


end CaseStudies.AlloyRlp.Proofs
