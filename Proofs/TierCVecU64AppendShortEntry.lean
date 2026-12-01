module

public import CaseStudies.AlloyRlp.Proofs.TierCVecU64AppendFrame

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Original decode_append entry for every canonical nonempty short-list
header. The actual parser commits the caller cursor past the enclosing list,
keeps the item cursor/remaining length in its real frame and reaches +340.
The external RawVec is untouched and may have any prior capacity/content. -/
theorem pure_tierCVecU64_append_short_enter [RlpTierCHeapPlaced] (s0 : State)
    (first : UInt8) (payload suffix : List UInt8) (cursor p vec : BitVec 64)
    (hp : first.toNat = 192 + payload.length) (hn : payload ≠ []) (hs : payload.length ≤ 55)
    (hb : (first :: (payload ++ suffix)).length < 2^64)
    (hpc : s0.pc = nestedPl0.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx1 : s0.readReg64 .x1 = cursor)
    (hx2 : s0.readReg64 .x2 = vec) :
    SepWP (nestedPurePC0.rebase nestedPl0.base (fun _ => none)) (nestedPl0.base + 340#64) s0
      (inputBytes p (first :: (payload ++ suffix)) ∗ (cursor ↦₆₄ p) ∗
        ((cursor + 8#64) ↦₆₄ BitVec.ofNat 64 (first :: (payload ++ suffix)).length) ∗
        memRegion (s0.sp - 112#64) 112)
      (sepPost (fun sf => sf.sp = s0.sp - 112#64 ∧ sf.readReg64 .fp = s0.sp - 64#64 ∧
        sf.readReg64 .x8 = BitVec.ofNat 64 payload.length ∧
        sf.readReg64 .x0 = s0.readReg64 .x0 ∧ sf.readReg64 .x2 = vec ∧
        sf.readReg64 .x19 = 1#64 ∧ sf.readReg64 .x21 = vec ∧
        sf.readReg64 .x24 = s0.readReg64 .x24 ∧ sf.readReg64 .x25 = s0.readReg64 .x25 ∧
        sf.readReg64 .x26 = s0.readReg64 .x26 ∧ sf.readReg64 .x27 = s0.readReg64 .x27 ∧
        sf.readReg64 .x28 = s0.readReg64 .x28 ∧
        calleeSavedVRegs sf = calleeSavedVRegs s0 ∧ MallocngProcPreserved s0 sf)
        (inputBytes p (first :: (payload ++ suffix)) ∗
          (cursor ↦₆₄ (p + BitVec.ofNat 64 (1 + payload.length))) ∗
          ((cursor + 8#64) ↦₆₄ BitVec.ofNat 64 suffix.length) ∗
          ((s0.sp - 104#64) ↦₆₄ (p + 1#64)) ∗
          ((s0.sp - 96#64) ↦₆₄ BitVec.ofNat 64 payload.length) ∗
          memRegion (s0.sp - 112#64) 8 ∗ memRegion (s0.sp - 88#64) 24 ∗
          tierCU64AppendSaved (s0.sp - 112#64) s0)) := by
  have hpos : 0 < payload.length := by cases payload <;> simp_all
  have hu : first.toNat < 256 := first.toBitVec.isLt
  have hv : first.toBitVec.toNat = first.toNat := rfl
  have hsign : (BitVec.signExtend 32 first.toBitVec).getLsbD 31 = true := by bv_bits
  have hnonzero : BitVec.ofNat 64 (first :: (payload ++ suffix)).length ≠ 0#64 := by
    simp only [List.length_cons, List.length_append] at *; bv_arith
  have hmask : BitVec.zeroExtend 64 (BitVec.signExtend 32 first.toBitVec) &&& 255#64 =
      BitVec.ofNat 64 first.toNat := by bv_bits
  have hcmp : (184#32).ule (BitVec.truncate 32 (BitVec.ofNat 64 first.toNat)) = true := by bv_arith
  have hlist : (200#32).ule (BitVec.truncate 32
      (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 first.toNat) + 8#32) &&& 255#64)) = true := by bv_arith
  have hlistActual : (200#32).ule (BitVec.truncate 32
      (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 first.toBitVec + 8#32) &&& 255#64)) = true := by bv_bits
  have hsize : BitVec.zeroExtend 64 (BitVec.zeroExtend 32 first.toBitVec + 64#32) &&& 255#64 =
      BitVec.ofNat 64 payload.length := by bv_bits
  have hfit : (BitVec.ofNat 64 payload.length).ule
      (BitVec.ofNat 64 (first :: (payload ++ suffix)).length - 1#64) = true := by
    simp only [List.length_cons, List.length_append] at *; bv_arith
  have hne : BitVec.ofNat 64 payload.length ≠ 0#64 := by bv_arith
  have hrem : BitVec.ofNat 64 (first :: (payload ++ suffix)).length - 1#64 -
      BitVec.ofNat 64 payload.length = BitVec.ofNat 64 suffix.length := by
    simp only [List.length_cons, List.length_append]; bv_arith
  have hnext : p + 1#64 + BitVec.ofNat 64 payload.length =
      p + BitVec.ofNat 64 (1 + payload.length) := by bv_arith
  simp only [Reg.x1, Reg.x2] at hx1 hx2
  unfold inputBytes tierCU64AppendSaved MallocngProcPreserved
  simp only [List.map_cons, pointsToBytesRO_cons]
  repeat' (first | wp_done | wp_step)

theorem tierCVecU64_append_short_enter [RlpTierCHeapPlaced] (s0 : State)
    (first : UInt8) (payload suffix : List UInt8) (cursor p vec : BitVec 64)
    (hp : first.toNat = 192 + payload.length) (hn : payload ≠ []) (hs : payload.length ≤ 55)
    (hb : (first :: (payload ++ suffix)).length < 2^64)
    (hpc : s0.pc = nestedPl0.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx1 : s0.readReg64 .x1 = cursor)
    (hx2 : s0.readReg64 .x2 = vec) :
    SepWP (nestedPC0.rebase nestedPl0.base (fun _ => none)) (nestedPl0.base + 340#64) s0
      (inputBytes p (first :: (payload ++ suffix)) ∗ (cursor ↦₆₄ p) ∗
        ((cursor + 8#64) ↦₆₄ BitVec.ofNat 64 (first :: (payload ++ suffix)).length) ∗
        memRegion (s0.sp - 112#64) 112)
      (fun sf Q => ProofLib.NonSyscallPreserved s0 sf ∧
        sepPost (fun sf => sf.sp = s0.sp - 112#64 ∧ sf.readReg64 .fp = s0.sp - 64#64 ∧
          sf.readReg64 .x8 = BitVec.ofNat 64 payload.length ∧
          sf.readReg64 .x0 = s0.readReg64 .x0 ∧ sf.readReg64 .x2 = vec ∧
          sf.readReg64 .x19 = 1#64 ∧ sf.readReg64 .x21 = vec ∧
          sf.readReg64 .x24 = s0.readReg64 .x24 ∧ sf.readReg64 .x25 = s0.readReg64 .x25 ∧
          sf.readReg64 .x26 = s0.readReg64 .x26 ∧ sf.readReg64 .x27 = s0.readReg64 .x27 ∧
          sf.readReg64 .x28 = s0.readReg64 .x28 ∧
          calleeSavedVRegs sf = calleeSavedVRegs s0 ∧ MallocngProcPreserved s0 sf)
          (inputBytes p (first :: (payload ++ suffix)) ∗
            (cursor ↦₆₄ (p + BitVec.ofNat 64 (1 + payload.length))) ∗
            ((cursor + 8#64) ↦₆₄ BitVec.ofNat 64 suffix.length) ∗
            ((s0.sp - 104#64) ↦₆₄ (p + 1#64)) ∗
            ((s0.sp - 96#64) ↦₆₄ BitVec.ofNat 64 payload.length) ∗
            memRegion (s0.sp - 112#64) 8 ∗ memRegion (s0.sp - 88#64) 24 ∗
            tierCU64AppendSaved (s0.sp - 112#64) s0) sf Q) := by
  apply SepWP.lift_noSyscalls
    (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _)
  exact pure_tierCVecU64_append_short_enter s0 first payload suffix cursor p vec hp hn hs hb
    hpc hrun hsp hx1 hx2

end CaseStudies.AlloyRlp.Proofs
