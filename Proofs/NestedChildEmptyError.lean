module

public import CaseStudies.AlloyRlp.Proofs.NestedChildErrorReturn

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Actual scalar-error result construction and zero-capacity free bypass,
through all saved-register restores and RET. Covers failure before the first
allocation; no free on the typed dangling pointer is assumed. -/
theorem pure_nestedChild_empty_error_return [RlpTierCHeapPlaced] (entry s0 : State)
    (out code : BitVec 64) (scratch : List (BitVec 8)) (hscratch : scratch.length = 15)
    (hpc : s0.pc = nestedChildPl10.base + 740#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx0 : s0.readReg64 .x0 = out) (hx19 : s0.readReg64 .x19 = code)
    (hx23 : s0.readReg64 .x23 = entry.readReg64 .x23)
    (hx24 : s0.readReg64 .x24 = entry.readReg64 .x24)
    (hx25 : s0.readReg64 .x25 = entry.readReg64 .x25)
    (hx26 : s0.readReg64 .x26 = entry.readReg64 .x26)
    (hx27 : s0.readReg64 .x27 = entry.readReg64 .x27)
    (hx28 : s0.readReg64 .x28 = entry.readReg64 .x28)
    (hv : calleeSavedVRegs s0 = calleeSavedVRegs entry) :
    SepWP (nestedChildPurePC10.rebase nestedChildPl10.base (fun _ => none)) (entry.readReg64 .lr) s0
      ((s0.sp ↦₆₄ 0#64) ∗ memRegion (s0.sp + 8#64) 32 ∗ pointsToBytes (s0.sp + 40#64) scratch ∗
        memRegion (s0.sp + 55#64) 25 ∗ nestedChildSaved s0.sp entry ∗ memRegion out 32)
      (sepPost (fun sf => sf.sp = s0.sp + 128#64 ∧ CalleeSavedPreserved entry sf ∧ MallocngProcPreserved s0 sf)
        (memRegion s0.sp 128 ∗ nestedChildErr out code)) := by
  simp only [Reg.x0, Reg.x19, Reg.x23, Reg.x24, Reg.x25, Reg.x26, Reg.x27, Reg.x28]
    at hx0 hx19 hx23 hx24 hx25 hx26 hx27 hx28
  rcases scratch with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ |
    ⟨b5, _ | ⟨b6, _ | ⟨b7, _ | ⟨b8, _ | ⟨b9, _ | ⟨b10, _ | ⟨b11, _ |
    ⟨b12, _ | ⟨b13, _ | ⟨b14, tail⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals try simp at hscratch
  subst tail
  wp_conv_pre =>
    rw [memRegion_split out 8 24 (by decide), memRegion_split (out + 8#64) 8 16 (by decide)]
  wp_conv_pre => rw [memRegion_eq_exists_bytes (out + 8#64 + 8#64) 16 (by decide)]
  simp only [memRegion_eight, sepExists_sepConj_left, sepExists_sepConj_right]
  apply SepWP.exists_elim
  intro outBytes
  apply SepWP.exists_elim
  intro old8
  apply SepWP.exists_elim
  intro old0
  wp_conv_pre =>
    rw [show ((s0.sp ↦₆₄ 0#64) ∗ memRegion (s0.sp + 8#64) 32 ∗
      pointsToBytes (s0.sp + 40#64) [b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14] ∗
      memRegion (s0.sp + 55#64) 25 ∗ nestedChildSaved s0.sp entry ∗
      (out ↦₆₄ old0) ∗ ((out + 8#64) ↦₆₄ old8) ∗ ⌜outBytes.length = 16⌝ ∗
      pointsToBytes (out + 8#64 + 8#64) outBytes) =
      (⌜outBytes.length = 16⌝ ∗ ((s0.sp ↦₆₄ 0#64) ∗ memRegion (s0.sp + 8#64) 32 ∗
      pointsToBytes (s0.sp + 40#64) [b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14] ∗
      memRegion (s0.sp + 55#64) 25 ∗ nestedChildSaved s0.sp entry ∗
      (out ↦₆₄ old0) ∗ ((out + 8#64) ↦₆₄ old8) ∗ pointsToBytes (out + 8#64 + 8#64) outBytes))
      from by ac_rfl]
  apply SepWP.pure_elim
  intro houtBytes
  unfold nestedChildSaved
  wp_steps
  unfold nestedChildErr CalleeSavedPreserved MallocngProcPreserved
  repeat' (first | wp_done | (wp_step; wp_steps))
  rw [memRegion_split s0.sp 8 120 (by decide),
    memRegion_split (s0.sp + 8#64) 32 88 (by decide),
    show s0.sp + 8#64 + 32#64 = s0.sp + 40#64 by bv_arith,
    memRegion_split (s0.sp + 40#64) 15 73 (by decide),
    memRegion_split (s0.sp + 40#64 + 15#64) 25 48 (by decide),
    memRegion_split (s0.sp + 40#64 + 15#64 + 25#64) 8 40 (by decide),
    memRegion_split (s0.sp + 40#64 + 15#64 + 25#64 + 8#64) 8 32 (by decide),
    memRegion_split (s0.sp + 40#64 + 15#64 + 25#64 + 8#64 + 8#64) 8 24 (by decide),
    memRegion_split (s0.sp + 40#64 + 15#64 + 25#64 + 8#64 + 8#64 + 8#64) 8 16 (by decide),
    memRegion_split (s0.sp + 40#64 + 15#64 + 25#64 + 8#64 + 8#64 + 8#64 + 8#64) 8 8 (by decide)]
  let scratchBytes := [b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14]
  let v0 := ByteSlice.readLE scratchBytes 0 8
  let v1 := ByteSlice.readLE scratchBytes 7 8
  let outByte := ByteSlice.write8 outBytes 0 (BitVec.zeroExtend 8 (s0.readReg64 .x20))
  have hbyte : outByte.length = 16 := by
    unfold outByte
    rw [ByteSlice.write8_length _ _ _ (by omega), houtBytes]
  let outFinal := ByteSlice.write64 (ByteSlice.write64 outByte 1 v0) 8 v1
  have hinner : (ByteSlice.write64 outByte 1 v0).length = 16 := by
    rw [ByteSlice.write64_length _ _ _ (by omega), hbyte]
  have hfinal : outFinal.length = 16 := by
    unfold outFinal
    rw [ByteSlice.write64_length _ _ _ (by omega), hinner]
  have hforget : pointsToBytes (out + 16#64) outFinal ⊢ memRegion (out + 16#64) 16 := by
    simpa only [hfinal] using pointsToBytes_entails_memRegion (out + 16#64) outFinal
  refine SepWP.weaken_pre
    (P' := memRegion s0.sp 8 ∗ memRegion (s0.sp + 8#64) 32 ∗ memRegion (s0.sp + 40#64) 15 ∗ memRegion (s0.sp + 55#64) 25 ∗
      memRegion (s0.sp + 80#64) 8 ∗ memRegion (s0.sp + 88#64) 8 ∗
      memRegion (s0.sp + 96#64) 8 ∗ memRegion (s0.sp + 104#64) 8 ∗
      memRegion (s0.sp + 112#64) 8 ∗ memRegion (s0.sp + 120#64) 8 ∗
      (out ↦₆₄ 1#64) ∗ ((out + 8#64) ↦₆₄ code) ∗ memRegion (out + 16#64) 16) ?_ ?_
  · simp only [sepConj_assoc]
    repeat' first
      | exact Entails.refl _
      | exact hforget
      | exact pointsTo64_entails_memRegion _ _
      | exact pointsToBytes_entails_memRegion _ _
      | apply sepConj_mono
    have hadd : out + 8#64 + 8#64 = out + 16#64 := by bv_arith
    rw [hadd]
    exact hforget
  · wp_done

end CaseStudies.AlloyRlp.Proofs
