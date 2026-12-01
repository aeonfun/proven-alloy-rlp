module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorGroupPrepare
import VerifiedLibraries.Mallocng.Proofs.PlacedMallocImplStage2

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib ProofLib.ProgramReflection ProofLib.GenPlacedFetches
open VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
set_option Elab.async false

/-- Actual group prefix at +640, reached after singleton dequeue has already
saved the extra register pairs. The stored words are retained through real
size-class/stride selection to the metadata BL. -/
theorem tierCAllocatorVm_group_prepare_saved [RlpTierCHeapPlaced]
    (s0 : State) (sc : Nat)
    (hsc : sc < 48) (h23 : s0.readReg64 .x23 = BitVec.ofNat 64 sc)
    (hpc : s0.pc = tierCGroupPrepPl26.base + 640#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) :
    SepWP (tierCGroupPrepPC26.rebase tierCGroupPrepPl26.base (fun _ => none))
      (tierCGroupPrepPl26.base + 660#64) s0
      (((s0.sp + 16#64) ↦₆₄ s0.readReg64 .x19) ∗ ((s0.sp + 24#64) ↦₆₄ s0.readReg64 .x20) ∗
       ((s0.sp + 80#64) ↦₆₄ s0.readReg64 .x27) ∗ ((s0.sp + 88#64) ↦₆₄ s0.readReg64 .x28) ∗
       (tierCEnframeStoreAddrs.sizeClasses ↦ᵣ sizeClassBytes))
      (sepPost (fun sf => sf.sp = s0.sp ∧ sf.brk = s0.brk ∧
        sf.mem.perm = s0.mem.perm ∧ sf.physMemAvail = s0.physMemAvail ∧
        MallocngProcPreserved s0 sf ∧
        sf.readReg64 .x19 = s0.readReg64 .x19 ∧ sf.readReg64 .x20 = s0.readReg64 .x20 ∧
        sf.readReg64 .x21 = s0.readReg64 .x21 ∧ sf.readReg64 .x22 = s0.readReg64 .x22 ∧
        sf.readReg64 .x23 = s0.readReg64 .x23 ∧ sf.readReg64 .x25 = s0.readReg64 .x25 ∧
        sf.readReg64 .x28 = s0.readReg64 .x28 ∧ sf.readReg64 .lr = s0.readReg64 .lr ∧
        sf.readReg64 .x24 = BitVec.ofNat 64 (slotStride sc) ∧
        sf.readReg64 .x27 = BitVec.ofNat 64 (slotStride sc) ∧
        sf.readReg64 .x26 = pageOf tierCEnframeStoreAddrs.sizeClasses ∧
        calleeSavedVRegs sf = calleeSavedVRegs s0)
        (((s0.sp + 16#64) ↦₆₄ s0.readReg64 .x19) ∗ ((s0.sp + 24#64) ↦₆₄ s0.readReg64 .x20) ∗
         ((s0.sp + 80#64) ↦₆₄ s0.readReg64 .x27) ∗ ((s0.sp + 88#64) ↦₆₄ s0.readReg64 .x28) ∗
         (tierCEnframeStoreAddrs.sizeClasses ↦ᵣ sizeClassBytes))) := by
  have hLen : sizeClassBytes.length = 96 := sizeClassBytes_length
  have hRead : ByteSlice.readLE sizeClassBytes (2 * sc) 2 =
      BitVec.zeroExtend 64 (BitVec.ofNat 16 (sizeClass sc)) := by
    rw [ByteSlice.readLE_two, pack16_sizeClassBytes hsc]
  have hAddr : BitVec.ofNat 64 sc <<< 1 = BitVec.ofNat 64 (2 * sc) := by
    apply BitVec.eq_of_toNat_eq; simp [Nat.shiftLeft_eq, Nat.mul_comm]
  have hSz := sizeClass_bounds hsc
  have hStride : BitVec.zeroExtend 64 (BitVec.ofNat 16 (sizeClass sc)) <<< 4 =
      BitVec.ofNat 64 (slotStride sc) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.shiftLeft_eq, slotStride]
    omega
  have hStride32 : BitVec.zeroExtend 64
      (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.ofNat 16 (sizeClass sc)) <<< 4)) =
      BitVec.ofNat 64 (slotStride sc) := by
    rw [hStride]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, slotStride]
    omega
  have hMask : BitVec.zeroExtend 64 (BitVec.ofNat 16 (sizeClass sc)) &&& 65535#64 =
      BitVec.zeroExtend 64 (BitVec.ofNat 16 (sizeClass sc)) := by bv_bits
  have hRound : BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 (slotStride sc))) =
      BitVec.ofNat 64 (slotStride sc) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, slotStride]
    omega
  wp_steps
  let sm := ((((s0.writeReg64 .x26 (pageOf tierCEnframeStoreAddrs.sizeClasses)).writeReg64 .x0
      tierCEnframeStoreAddrs.sizeClasses).setPC (tierCGroupPrepPl26.base + 648#64)))
  change SepWP _ _ sm _ _ _
  refine SepWP.step_ldr16 (pc := tierCGroupPrepPl26.base + 648#64)
    (s' := (sm.writeReg64 .x1 (BitVec.zeroExtend 64 (BitVec.ofNat 16 (sizeClass sc)))).setPC
      (tierCGroupPrepPl26.base + 652#64))
    rfl hrun (by simp only [sm, arm64_norm]; rfl) rfl
    (ea := tierCEnframeStoreAddrs.sizeClasses + BitVec.ofNat 64 (2 * sc)) (wb := none)
    (by simp [sm, evalAddrMode, extendVal, arm64_norm, h23, hAddr])
    (SepLoad16.right (SepLoad16.right (SepLoad16.right
      (SepLoad16.of_pointsToBytesRO (base := tierCEnframeStoreAddrs.sizeClasses) (bs := sizeClassBytes) (off := 2 * sc)
        (F := (s0.sp + 88#64) ↦₆₄ s0.readReg64 .x28) (by rw [sepConj_comm]) (by omega) rfl))))
    (by simp [applyWriteback, ByteSlice.readLE_two] at hRead ⊢; rw [hRead]) ?_
  wp_steps
  apply SepWP.done
  · rfl
  · exact hrun
  · refine ⟨⟨rfl, rfl, rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
      by simp only [sm, arm64_norm], by simp only [sm, arm64_norm], by simp only [sm, arm64_norm],
      by simp only [sm, arm64_norm], by simp only [sm, arm64_norm], by simp only [sm, arm64_norm],
      by simp only [sm, arm64_norm], by simp only [sm, arm64_norm], ?_, ?_,
      by simp only [sm, arm64_norm], by simp [sm, calleeSavedVRegs]⟩, Entails.refl _⟩
    · simpa only [arm64_norm, hRead, hMask] using hStride
    · simpa only [arm64_norm, hRead] using hRound

end CaseStudies.AlloyRlp.Proofs
