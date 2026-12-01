module

public import CaseStudies.AlloyRlp.Proofs.TierCVecU64AppendScalarErrors

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false
attribute [local irreducible] u8SlowTag

@[simp, arm64_norm, wp_norm] theorem tierCU64AppendSlow_call [RlpTierCHeapPlaced] :
    nestedPl0.base + 564#64 +
      (nestedPl0.ρ "alloy_rlp::decode::decode_integer_slow::<8>" -
        nestedPl0.base - 564#64) = appendSlowPl2.base := by
  have hl : lookupBlockSym "alloy_rlp::decode::decode_integer_slow::<8>"
      alloyRlpTierCHeapMultiLib.blocks = some (2, 0) := by decide
  have ha : nestedPl0.ρ "alloy_rlp::decode::decode_integer_slow::<8>" = appendSlowPl2.base := by
    simp [nestedPl0, appendSlowPl2, MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, hl]
  rw [ha]
  bv_arith

/-- The caller's actual fallback guard reaches the real outlined call site.
Neither a failed decoder nor a runtime hook is assumed here. -/
theorem pure_tierCVecU64_append_fallback_enter [RlpTierCHeapPlaced] (s0 : State)
    (first : UInt8) (tail : List UInt8) (vec p data : BitVec 64) (capacity length : Nat)
    (hf : ScalarFallback 8 (first :: tail)) (hb : (first :: tail).length < 2^64)
    (hpc : s0.pc = nestedPl0.base + 340#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hx8 : s0.readReg64 .x8 = BitVec.ofNat 64 (first :: tail).length) :
    SepWP (nestedPurePC0.rebase nestedPl0.base (fun _ => none)) (nestedPl0.base + 552#64) s0
      (tierCU64AppendLocals s0.sp vec p data capacity length (first :: tail).length ∗
        inputBytes p (first :: tail))
      (sepPost (tierCU64AppendErrorStable s0)
        (tierCU64AppendLocals s0.sp vec p data capacity length (first :: tail).length ∗
          inputBytes p (first :: tail))) := by
  have hu : first.toNat < 256 := first.toBitVec.isLt
  have hv : first.toBitVec.toNat = first.toNat := rfl
  have hlo : 129 ≤ first.toNat := by unfold ScalarFallback at hf; omega
  have hsign : (BitVec.signExtend 32 first.toBitVec).getLsbD 31 = true := by bv_bits
  have hbyte : BitVec.zeroExtend 64 (BitVec.signExtend 32 first.toBitVec) &&& 255#64 =
      BitVec.ofNat 64 first.toNat := by bv_bits
  have hlow : BitVec.truncate 32 (BitVec.ofNat 64 first.toNat) &&& 127#32 =
      BitVec.ofNat 32 (first.toNat - 128) := by bv_bits
  have hnz : BitVec.ofNat 32 (first.toNat - 128) ≠ 0#32 := by bv_arith
  have hlow64 : BitVec.zeroExtend 64 first.toBitVec &&& 127#64 =
      BitVec.ofNat 64 (first.toNat - 128) := by bv_bits
  simp only [Reg.x8] at hx8
  unfold tierCU64AppendLocals tierCU64AppendErrorStable MallocngProcPreserved inputBytes
  simp only [List.map_cons, pointsToBytesRO_cons]
  rcases hf with hbig | ⟨_, hsmall, htrunc⟩
  · have hgt : (8#32).ult (BitVec.ofNat 32 (first.toNat - 128)) = true := by bv_arith
    have hgtActual : (8#64).ult (BitVec.zeroExtend 64 first.toBitVec &&& 127#64) = true := by
      rw [hlow64]; bv_arith
    repeat' (first | wp_done | wp_step)
  · have hgt : (8#32).ult (BitVec.ofNat 32 (first.toNat - 128)) = false := by bv_arith
    have hfit : (BitVec.ofNat 64 (first :: tail).length).ule
        (BitVec.ofNat 64 (first.toNat - 128)) = true := by
      simp only [List.length_cons] at *; bv_arith
    have hgtActual : (8#64).ult (BitVec.zeroExtend 64 first.toBitVec &&& 127#64) = false := by
      rw [hlow64]; bv_arith
    have hfitActual : (BitVec.ofNat 64 (first :: tail).length).ule
        (BitVec.zeroExtend 64 first.toBitVec &&& 127#64) = true := by
      rw [hlow64]; exact hfit
    repeat' (first | wp_done | wp_step)

/-- Real outlined scalar call, Rust error extraction and branch to the
callee error-return stores. Every caller scratch byte remains owned. -/
theorem pure_tierCVecU64_append_fallback_call [RlpTierCHeapPlaced] (s0 : State)
    (bytes : List UInt8) (vec p data : BitVec 64) (capacity length : Nat)
    (hf : ScalarFallback 8 bytes) (hb : bytes.length < 2^64)
    (hfit : p.toNat + bytes.length ≤ 2^64) (hsps : 32 ≤ s0.sp.toNat)
    (hpc : s0.pc = nestedPl0.base + 552#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem) :
    SepWP (nestedPurePC0.rebase nestedPl0.base (fun _ => none)) (nestedPl0.base + 756#64) s0
      (tierCU64AppendLocals s0.sp vec p data capacity length bytes.length ∗ inputBytes p bytes ∗
        memRegion (s0.sp + 24#64) 24 ∗ memRegion (s0.sp - 32#64) 32)
      (sepPost (fun sf => sf.readReg64 .x19 = BitVec.ofNat 64 (u8SlowTag bytes) ∧
          tierCU64AppendErrorStable s0 sf)
        ((vec ↦₆₄ BitVec.ofNat 64 capacity) ∗ ((vec + 8#64) ↦₆₄ data) ∗
          ((vec + 16#64) ↦₆₄ BitVec.ofNat 64 length) ∗
          memRegion (s0.sp + 8#64) 40 ∗ inputBytes p bytes ∗
          memRegion (s0.sp - 32#64) 32)) := by
  have htag := (scalar_fallback_model 8 (by decide) bytes hf).2
  have hsentinel : BitVec.ofNat 64 (u8SlowTag bytes) + 1#64 ≠ 0#64 := by bv_arith
  unfold tierCU64AppendLocals
  wp_conv_pre => rw [memRegion_split (s0.sp + 24#64) 16 8 (by decide)]
  wp_cut_codeLoaded
  wp_steps
  apply SepWP.done
  · wp_norm_lhs
  · wp_norm_lhs
  intro _
  wp_call (appendU64Slow_cross (nestedPurePC0.rebase nestedPl0.base (fun _ => none))
    (fun _ => PlacedLib.externAt?_program_rebase_none _ _ _ _) bytes)
    ⟨p, s0.sp + 8#64, s0.sp + 24#64, s0.sp⟩
  wp_steps
  repeat' (first | wp_done | wp_step)

end CaseStudies.AlloyRlp.Proofs
