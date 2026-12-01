module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawNoAlloc

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 12000000
set_option Elab.async false

/-- Exact six-pair prologue frame, separate from the 560-byte local area. -/
def rawSavedRegs (save : BitVec 64) (entry : State) : SepProp :=
  (save ↦₆₄ entry.readReg64 .x29) ∗ ((save + 8#64) ↦₆₄ entry.readReg64 .lr) ∗
  ((save + 16#64) ↦₆₄ entry.readReg64 .x28) ∗ ((save + 24#64) ↦₆₄ entry.readReg64 .x27) ∗
  ((save + 32#64) ↦₆₄ entry.readReg64 .x26) ∗ ((save + 40#64) ↦₆₄ entry.readReg64 .x25) ∗
  ((save + 48#64) ↦₆₄ entry.readReg64 .x24) ∗ ((save + 56#64) ↦₆₄ entry.readReg64 .x23) ∗
  ((save + 64#64) ↦₆₄ entry.readReg64 .x22) ∗ ((save + 72#64) ↦₆₄ entry.readReg64 .x21) ∗
  ((save + 80#64) ↦₆₄ entry.readReg64 .x20) ∗ ((save + 88#64) ↦₆₄ entry.readReg64 .x19)

/-- Shared record stores and epilogue through the actual RET, for arbitrary
successful or error records. Heap ownership can remain in the separating frame. -/
theorem raw_return [RlpRawPlaced] (entry s0 : State) (out data : BitVec 64)
    (capacity : Nat) (r : RawResult) (he : r.error < 2^32)
    (hx2 : s0.readReg64 .x2 = out)
    (hx8 : s0.readReg64 .x8 = BitVec.ofNat 64 r.error)
    (hx9 : s0.readReg64 .x9 = BitVec.ofNat 64 r.length)
    (hx10 : s0.readReg64 .x10 = BitVec.ofNat 64 r.offset)
    (hx11 : s0.readReg64 .x11 = BitVec.ofNat 64 r.kind)
    (hx20 : s0.readReg64 .x20 = data)
    (hx21 : s0.readReg64 .x21 = BitVec.ofNat 64 r.consumed)
    (hx22 : s0.readReg64 .x22 = BitVec.ofNat 64 capacity)
    (hv : calleeSavedVRegs s0 = calleeSavedVRegs entry)
    (hsp : (s0.sp &&& 15#64 == 0#64) = true)
    (hpc : s0.pc = rawPl16.base + 352#64) (hrun : s0.status = .Running) :
    SepWP (rawPurePC16.rebase rawPl16.base (fun _ => none)) (entry.readReg64 .lr) s0
      (memRegion out 56 ∗ memRegion s0.sp 560 ∗ rawSavedRegs (s0.sp + 560#64) entry)
      (sepPost (fun sf => sf.readReg64 .x0 = BitVec.ofNat 64 r.error ∧
        sf.sp = s0.sp + 656#64 ∧ CalleeSavedPreserved entry sf ∧ MallocngProcPreserved s0 sf)
        (pointsToBytes out ((rawRecord data.toNat capacity r).map UInt8.toBitVec) ∗ memRegion s0.sp 656)) := by
  have hret : BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 r.error)) =
      BitVec.ofNat 64 r.error := by bv_arith
  unfold rawSavedRegs
  wp_conv_pre => rw [memRegion_split out 8 48 (by decide),
    memRegion_split (out + 8#64) 8 40 (by decide),
    memRegion_split (out + 8#64 + 8#64) 8 32 (by decide),
    memRegion_split (out + 8#64 + 8#64 + 8#64) 8 24 (by decide),
    memRegion_split (out + 8#64 + 8#64 + 8#64 + 8#64) 8 16 (by decide),
    memRegion_split (out + 8#64 + 8#64 + 8#64 + 8#64 + 8#64) 8 8 (by decide)]
  simp only [memRegion_eight, sepExists_sepConj_left, sepExists_sepConj_right]
  repeat' (apply SepWP.exists_elim; intro)
  iterate 13 wp_step
  unfold sepPost CalleeSavedPreserved MallocngProcPreserved
  simp only [raw_record_words]
  wp_conv_post => rw [memRegion_split s0.sp 560 96 (by decide),
    memRegion_split (s0.sp + 560#64) 8 88 (by decide),
    memRegion_split (s0.sp + 560#64 + 8#64) 8 80 (by decide),
    memRegion_split (s0.sp + 560#64 + 8#64 + 8#64) 8 72 (by decide),
    memRegion_split (s0.sp + 560#64 + 8#64 + 8#64 + 8#64) 8 64 (by decide),
    memRegion_split (s0.sp + 560#64 + 8#64 + 8#64 + 8#64 + 8#64) 8 56 (by decide),
    memRegion_split (s0.sp + 560#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64) 8 48 (by decide),
    memRegion_split (s0.sp + 560#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64) 8 40 (by decide),
    memRegion_split (s0.sp + 560#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64) 8 32 (by decide),
    memRegion_split (s0.sp + 560#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64) 8 24 (by decide),
    memRegion_split (s0.sp + 560#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64) 8 16 (by decide),
    memRegion_split (s0.sp + 560#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64) 8 8 (by decide)]
  wp_done

end CaseStudies.AlloyRlp.Proofs.Raw
