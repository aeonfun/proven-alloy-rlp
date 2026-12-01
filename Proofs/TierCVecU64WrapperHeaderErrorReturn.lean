module

public import CaseStudies.AlloyRlp.Proofs.TierCVecU64WrapperErrorReturn

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- The actual zero-capacity wrapper error dispatch, table lookup, all stores
and complete ABI return require no allocator call or premise. -/
theorem pure_tierCVecU64_wrapper_header_error_return [RlpTierCHeapPlaced] (entry s0 : State)
    (out : BitVec 64) (index : Nat) (hi : index < 10)
    (hpc : s0.pc = nestedPl12.base + 60#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hfp : s0.readReg64 .fp = s0.sp + 64#64)
    (hx19 : s0.readReg64 .x19 = out)
    (hstable : heapU64FinishStable entry s0)
 :
    SepWP (nestedPurePC12.rebase nestedPl12.base (fun _ => none)) (entry.readReg64 .lr) s0
      (memRegion s0.sp 16 ∗ ((s0.sp + 16#64) ↦₆₄ 0#64) ∗
        memRegion (s0.sp + 24#64) 16 ∗ ((s0.sp + 40#64) ↦₆₄ BitVec.ofNat 64 index) ∗
        memRegion (s0.sp + 48#64) 16 ∗ tierCU64WrapperSaved s0.sp entry ∗ memRegion out 40 ∗
        pointsToBytesRO (nestedMpl.ρ tierCU64ErrorTableSym) alloyRlpTierCHeapPlacedData4)
      (sepPost (fun sf => sf.readReg64 .x0 = BitVec.ofNat 64 (heapU8ErrorCode index) ∧
        sf.sp = s0.sp + 112#64 ∧ CalleeSavedPreserved entry sf ∧ MallocngProcPreserved s0 sf)
        (memRegion s0.sp 112 ∗ pointsToBytes out
          ((heapRecord 0 0 { error := heapU8ErrorCode index }).map UInt8.toBitVec) ∗
          pointsToBytesRO (nestedMpl.ρ tierCU64ErrorTableSym) alloyRlpTierCHeapPlacedData4)) := by
  have ht : alloyRlpTierCHeapPlacedData4.length = 80 := by decide
  simp only [Reg.x19, Reg.fp] at hx19 hfp
  rcases hstable with ⟨h22, h23, h24, h25, h26, h27, h28, hv, hproc⟩
  unfold MallocngProcPreserved at hproc
  rcases hproc with ⟨hfs, htrace, htp, hstart, horacle, hsym, hsignal⟩
  wp_conv_pre =>
    rw [memRegion_split out 8 32 (by decide), memRegion_split (out + 8#64) 8 24 (by decide),
      memRegion_split (out + 8#64 + 8#64) 8 16 (by decide),
      memRegion_split (out + 8#64 + 8#64 + 8#64) 8 8 (by decide)]
  simp only [memRegion_eight, sepExists_sepConj_left, sepExists_sepConj_right]
  repeat' (apply SepWP.exists_elim; intro)
  unfold tierCU64WrapperSaved
  have h : index = 0 ∨ index = 1 ∨ index = 2 ∨ index = 3 ∨ index = 4 ∨
      index = 5 ∨ index = 6 ∨ index = 7 ∨ index = 8 ∨ index = 9 := by omega
  rcases h with h | h | h | h | h | h | h | h | h | h <;> subst index
  all_goals
    wp_steps
    rw [heap_record_error _ _ (heapU8ErrorCode_nonzero _ hi), memRegion_split s0.sp 64 48 (by decide)]
    unfold heapU8ErrorCode CalleeSavedPreserved MallocngProcPreserved
    rw [memRegion_split (s0.sp + 64#64) 8 40 (by decide),
      memRegion_split (s0.sp + 64#64 + 8#64) 8 32 (by decide),
      memRegion_split (s0.sp + 64#64 + 8#64 + 8#64) 8 24 (by decide),
      memRegion_split (s0.sp + 64#64 + 8#64 + 8#64 + 8#64) 8 16 (by decide),
      memRegion_split (s0.sp + 64#64 + 8#64 + 8#64 + 8#64 + 8#64) 8 8 (by decide)]
    rw [memRegion_split s0.sp 16 48 (by decide),
      memRegion_split (s0.sp + 16#64) 8 40 (by decide),
      memRegion_split (s0.sp + 16#64 + 8#64) 16 24 (by decide),
      memRegion_split (s0.sp + 16#64 + 8#64 + 16#64) 8 16 (by decide)]
    wp_done

end CaseStudies.AlloyRlp.Proofs
