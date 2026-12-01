module

public import CaseStudies.AlloyRlp.Proofs.NestedChildEmptyError
public import CaseStudies.AlloyRlp.Proofs.NestedChildFreeReturn

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Actual allocated-child error construction, capacity guard and original
RawVec pointer load/BL. Stops at real stock free with the Rust error result
already stored, retaining every owned scratch byte for subsequent cleanup. -/
theorem pure_nestedChild_error_free_request [RlpTierCHeapPlaced] (s0 : State)
    (out data code : BitVec 64) (capacity : Nat) (scratch : List (BitVec 8))
    (hc : 0 < capacity) (hb : capacity < 2^64) (hs : scratch.length = 15)
    (hpc : s0.pc = nestedChildPl10.base + 740#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx0 : s0.readReg64 .x0 = out) (hx19 : s0.readReg64 .x19 = code) :
    SepWP (nestedChildPurePC10.rebase nestedChildPl10.base (fun _ => none)) (nestedMpl.base 21) s0
      ((s0.sp ↦₆₄ BitVec.ofNat 64 capacity) ∗ ((s0.sp + 8#64) ↦₆₄ data) ∗
        pointsToBytes (s0.sp + 40#64) scratch ∗ memRegion out 32)
      (sepPost (fun sf => sf.readReg64 .x0 = data ∧
        sf.readReg64 .lr = nestedChildPl10.base + 784#64 ∧ nestedChildCleanupStable s0 sf)
        ((s0.sp ↦₆₄ BitVec.ofNat 64 capacity) ∗ ((s0.sp + 8#64) ↦₆₄ data) ∗
          pointsToBytes (s0.sp + 40#64) scratch ∗ nestedChildErr out code)) := by
  have hcap : BitVec.ofNat 64 capacity ≠ 0#64 := by bv_arith
  simp only [Reg.x0, Reg.x19] at hx0 hx19
  rcases scratch with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ |
    ⟨b5, _ | ⟨b6, _ | ⟨b7, _ | ⟨b8, _ | ⟨b9, _ | ⟨b10, _ | ⟨b11, _ |
    ⟨b12, _ | ⟨b13, _ | ⟨b14, tail⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals try simp at hs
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
    rw [show ((s0.sp ↦₆₄ BitVec.ofNat 64 capacity) ∗ ((s0.sp + 8#64) ↦₆₄ data) ∗
      pointsToBytes (s0.sp + 40#64) [b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14] ∗
      (out ↦₆₄ old0) ∗ ((out + 8#64) ↦₆₄ old8) ∗ ⌜outBytes.length = 16⌝ ∗
      pointsToBytes (out + 8#64 + 8#64) outBytes) =
      (⌜outBytes.length = 16⌝ ∗ ((s0.sp ↦₆₄ BitVec.ofNat 64 capacity) ∗
      ((s0.sp + 8#64) ↦₆₄ data) ∗
      pointsToBytes (s0.sp + 40#64) [b0,b1,b2,b3,b4,b5,b6,b7,b8,b9,b10,b11,b12,b13,b14] ∗
      (out ↦₆₄ old0) ∗ ((out + 8#64) ↦₆₄ old8) ∗ pointsToBytes (out + 8#64 + 8#64) outBytes))
      from by ac_rfl]
  apply SepWP.pure_elim
  intro houtBytes
  wp_steps
  unfold nestedChildErr nestedChildCleanupStable MallocngProcPreserved
  repeat' (first | wp_done | (wp_step; wp_steps))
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
    (P' := (s0.sp ↦₆₄ BitVec.ofNat 64 capacity) ∗ ((s0.sp + 8#64) ↦₆₄ data) ∗
      pointsToBytes (s0.sp + 40#64) scratchBytes ∗
      (out ↦₆₄ 1#64) ∗ ((out + 8#64) ↦₆₄ code) ∗ memRegion (out + 16#64) 16) ?_ ?_
  · have hadd : out + 8#64 + 8#64 = out + 16#64 := by bv_arith
    rw [hadd]
    try simp only [sepConj_assoc]
    repeat' first
      | exact Entails.refl _
      | exact hforget
      | apply sepConj_mono
  · dsimp only [scratchBytes]
    wp_done

end CaseStudies.AlloyRlp.Proofs
