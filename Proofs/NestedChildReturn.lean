module

public import CaseStudies.AlloyRlp.Proofs.NestedChildLoop

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Exact six words saved by the actual child decoder's 128-byte frame. -/
def nestedChildSaved (sp : BitVec 64) (entry : State) : SepProp :=
  ((sp + 80#64) ↦₆₄ entry.readReg64 .fp) ∗
    ((sp + 88#64) ↦₆₄ entry.readReg64 .lr) ∗
    ((sp + 96#64) ↦₆₄ entry.readReg64 .x22) ∗
    ((sp + 104#64) ↦₆₄ entry.readReg64 .x21) ∗
    ((sp + 112#64) ↦₆₄ entry.readReg64 .x20) ∗
    ((sp + 120#64) ↦₆₄ entry.readReg64 .x19)

/-- Rust Result::Ok<Vec<u8>> returned to the outer decoder's sret slot. -/
def nestedChildOk (out data : BitVec 64) (capacity length : Nat) : SepProp :=
  (out ↦₆₄ 0#64) ∗ ((out + 8#64) ↦₆₄ BitVec.ofNat 64 capacity) ∗
    ((out + 16#64) ↦₆₄ data) ∗ ((out + 24#64) ↦₆₄ BitVec.ofNat 64 length)

/-- Actual SIMD raw-parts transfer, discriminant/length stores, every saved
register, full frame restoration and RET. Heap storage stays framed. -/
theorem nestedChild_return [RlpTierCHeapPlaced] (entry s0 : State)
    (out cursor data : BitVec 64) (capacity length : Nat)
    (hpc : s0.pc = nestedChildPl10.base + 596#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx0 : s0.readReg64 .x0 = out)
    (hx23 : s0.readReg64 .x23 = entry.readReg64 .x23)
    (hx24 : s0.readReg64 .x24 = entry.readReg64 .x24)
    (hx25 : s0.readReg64 .x25 = entry.readReg64 .x25)
    (hx26 : s0.readReg64 .x26 = entry.readReg64 .x26)
    (hx27 : s0.readReg64 .x27 = entry.readReg64 .x27)
    (hx28 : s0.readReg64 .x28 = entry.readReg64 .x28)
    (hv : calleeSavedVRegs s0 = calleeSavedVRegs entry) :
    SepWP (nestedChildPC10.rebase nestedChildPl10.base (fun _ => none)) (entry.readReg64 .lr) s0
      (heapU8LoopLocals s0.sp cursor data capacity length 0 ∗
        memRegion (s0.sp + 40#64) 40 ∗ nestedChildSaved s0.sp entry ∗ memRegion out 32)
      (sepPost (fun sf => sf.sp = s0.sp + 128#64 ∧
        CalleeSavedPreserved entry sf ∧ MallocngProcPreserved s0 sf)
        (memRegion s0.sp 128 ∗ nestedChildOk out data capacity length)) := by
  simp only [Reg.x0, Reg.x23, Reg.x24, Reg.x25, Reg.x26, Reg.x27, Reg.x28]
    at hx0 hx23 hx24 hx25 hx26 hx27 hx28
  wp_conv_pre =>
    rw [memRegion_split out 8 24 (by decide),
      memRegion_split (out + 8#64) 8 16 (by decide),
      memRegion_split (out + 8#64 + 8#64) 8 8 (by decide)]
  simp only [memRegion_eight, sepExists_sepConj_left, sepExists_sepConj_right]
  repeat' (apply SepWP.exists_elim; intro)
  unfold heapU8LoopLocals nestedChildSaved
  wp_step
  wp_steps
  unfold nestedChildOk CalleeSavedPreserved MallocngProcPreserved
  rw [memRegion_split s0.sp 8 120 (by decide),
    memRegion_split (s0.sp + 8#64) 8 112 (by decide),
    memRegion_split (s0.sp + 8#64 + 8#64) 8 104 (by decide),
    memRegion_split (s0.sp + 8#64 + 8#64 + 8#64) 8 96 (by decide),
    memRegion_split (s0.sp + 8#64 + 8#64 + 8#64 + 8#64) 8 88 (by decide),
    memRegion_split (s0.sp + 8#64 + 8#64 + 8#64 + 8#64 + 8#64) 40 48 (by decide),
    memRegion_split (s0.sp + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 + 40#64) 8 40 (by decide),
    memRegion_split (s0.sp + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 + 40#64 + 8#64) 8 32 (by decide),
    memRegion_split (s0.sp + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 + 40#64 + 8#64 + 8#64) 8 24 (by decide),
    memRegion_split (s0.sp + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 + 40#64 + 8#64 + 8#64 + 8#64) 8 16 (by decide),
    memRegion_split (s0.sp + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 + 40#64 + 8#64 + 8#64 + 8#64 + 8#64) 8 8 (by decide)]
  wp_done

end CaseStudies.AlloyRlp.Proofs
