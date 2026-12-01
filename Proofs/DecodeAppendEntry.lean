module

public import CaseStudies.AlloyRlp.Proofs.DecodeAppendReturn

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Canonical nonempty short-list header through the actual payload-loop
entry. The outer cursor advances past the full list before child decoding;
the local payload cursor starts immediately after the header. -/
theorem appendCore_shortList_enter [RlpTierCHeapPlaced] (s0 : State)
    (first : UInt8) (payload suffix : List UInt8) (p cursor out vec : BitVec 64)
    (hp : first.toNat = 192 + payload.length) (hn : payload ≠ []) (hs : payload.length ≤ 55)
    (hb : (first :: (payload ++ suffix)).length < 2^64)
    (hpc : s0.pc = tchPl0.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx0 : s0.readReg64 .x0 = out)
    (hx1 : s0.readReg64 .x1 = cursor) (hx2 : s0.readReg64 .x2 = vec) :
    SepWP (tchPC0.rebase tchPl0.base (fun _ => none)) (tchPl0.base + 340#64) s0
      (inputBytes p (first :: (payload ++ suffix)) ∗ (cursor ↦₆₄ p) ∗
        ((cursor + 8#64) ↦₆₄ BitVec.ofNat 64 (first :: (payload ++ suffix)).length) ∗
        memRegion (s0.sp - 112#64) 112)
      (sepPost (fun sf =>
        sf.sp = s0.sp - 112#64 ∧ sf.readReg64 .fp = s0.sp - 64#64 ∧
        sf.readReg64 .x0 = out ∧ sf.readReg64 .x1 = cursor ∧ sf.readReg64 .x2 = vec ∧
        sf.readReg64 .x8 = BitVec.ofNat 64 payload.length ∧
        sf.readReg64 .x19 = 1#64 ∧ sf.readReg64 .x21 = vec ∧
        sf.readReg64 .x24 = s0.readReg64 .x24 ∧ sf.readReg64 .x25 = s0.readReg64 .x25 ∧
        sf.readReg64 .x26 = s0.readReg64 .x26 ∧ sf.readReg64 .x27 = s0.readReg64 .x27 ∧
        sf.readReg64 .x28 = s0.readReg64 .x28 ∧
        calleeSavedVRegs sf = calleeSavedVRegs s0 ∧ MallocngProcPreserved s0 sf)
        (inputBytes p (first :: (payload ++ suffix)) ∗
          (cursor ↦₆₄ (p + BitVec.ofNat 64 (1 + payload.length))) ∗
          ((cursor + 8#64) ↦₆₄ BitVec.ofNat 64 suffix.length) ∗
          memRegion (s0.sp - 112#64) 8 ∗
          ((s0.sp - 104#64) ↦₆₄ (p + 1#64)) ∗
          ((s0.sp - 96#64) ↦₆₄ BitVec.ofNat 64 payload.length) ∗
          memRegion (s0.sp - 88#64) 24 ∗ appendCoreSaved (s0.sp - 112#64) s0)) := by
  have hu : first.toBitVec.toNat = first.toNat := rfl
  have hfirstBound : first.toNat < 256 := first.toBitVec.isLt
  have hpos : 0 < payload.length := List.length_pos_iff.mpr hn
  have hlen : (first :: (payload ++ suffix)).length = payload.length + suffix.length + 1 := by
    simp only [List.length_cons, List.length_append]
  have hne : BitVec.ofNat 64 (first :: (payload ++ suffix)).length ≠ 0#64 := by bv_arith
  have hsign : (BitVec.signExtend 32 first.toBitVec).getLsbD 31 = true := by bv_bits
  have hbyte : BitVec.zeroExtend 64 (BitVec.signExtend 32 first.toBitVec) &&& 255#64 =
      BitVec.ofNat 64 first.toNat := by bv_bits
  have hcmp : (184#32).ule (BitVec.truncate 32 (BitVec.ofNat 64 first.toNat)) = true := by bv_arith
  have hshortActual : (200#32).ule (BitVec.truncate 32
      (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 first.toBitVec + 8#32) &&& 255#64)) = true := by bv_bits
  have hshort : (200#32).ule (BitVec.truncate 32
      (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 first.toNat) + 8#32) &&&
        255#64)) = true := by bv_bits
  have hsize : BitVec.zeroExtend 64 (BitVec.zeroExtend 32 first.toBitVec + 64#32) &&&
      255#64 = BitVec.ofNat 64 payload.length := by bv_bits
  have hremaining : BitVec.ofNat 64 (first :: (payload ++ suffix)).length - 1#64 -
      BitVec.ofNat 64 payload.length = BitVec.ofNat 64 suffix.length := by bv_arith
  have hfit : (BitVec.ofNat 64 payload.length).ule
      (BitVec.ofNat 64 (first :: (payload ++ suffix)).length - 1#64) = true := by bv_arith
  have hpayload : BitVec.ofNat 64 payload.length ≠ 0#64 := by bv_arith
  have hcursor : p + 1#64 + BitVec.ofNat 64 payload.length =
      p + BitVec.ofNat 64 (1 + payload.length) := by bv_arith
  simp only [Reg.x0, Reg.x1, Reg.x2] at hx0 hx1 hx2
  simp only [inputBytes, List.map_cons, pointsToBytesRO_cons]
  wp_conv_pre => rw [memRegion_split_sub s0.sp 112 8 104,
    memRegion_split_sub s0.sp 104 8 96,
    memRegion_split_sub s0.sp 96 8 88,
    memRegion_split_sub s0.sp 88 24 64,
    memRegion_split_sub s0.sp 64 8 56,
    memRegion_split_sub s0.sp 56 8 48,
    memRegion_split_sub s0.sp 48 8 40,
    memRegion_split_sub s0.sp 40 8 32,
    memRegion_split_sub s0.sp 32 8 24,
    memRegion_split_sub s0.sp 24 8 16,
    memRegion_split_sub s0.sp 16 8 8]
  wp_conv_pre => rw [memRegion_eight (s0.sp - 104#64), memRegion_eight (s0.sp - 96#64),
    memRegion_eight (s0.sp - 64#64), memRegion_eight (s0.sp - 56#64),
    memRegion_eight (s0.sp - 48#64), memRegion_eight (s0.sp - 32#64),
    memRegion_eight (s0.sp - 24#64), memRegion_eight (s0.sp - 16#64),
    memRegion_eight (s0.sp - 8#64)]
  simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  repeat' (apply SepWP.exists_elim; intro)
  unfold appendCoreSaved MallocngProcPreserved
  -- Start each instruction with a fresh simplifier cache: speculative WP
  -- normalization can otherwise retain an auxiliary lemma after rollback.
  iterate 33
    run_tac do
      let ref ← getOrCreateWpNormSimpCacheRef
      ref.set none
      wpNormBaseSimpCacheRef.set none
    wp_step
  run_tac do
    let ref ← getOrCreateWpNormSimpCacheRef
    ref.set none
    wpNormBaseSimpCacheRef.set none
  wp_done

end CaseStudies.AlloyRlp.Proofs
