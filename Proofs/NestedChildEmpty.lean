module

public import CaseStudies.AlloyRlp.Proofs.NestedChildReturn

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- The actual Rust child decoder on an empty list. The borrowed cursor
advances by exactly one byte; capacity/length are zero, data is typed dangling
one, and the full frame and ABI return without any allocation. -/
theorem pure_nestedChild_empty [RlpTierCHeapPlaced] (s0 : State)
    (suffix : List UInt8) (p out slice : BitVec 64) (hb : suffix.length + 1 < 2^64)
    (hpc : s0.pc = nestedChildPl10.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hx0 : s0.readReg64 .x0 = out) (hx1 : s0.readReg64 .x1 = slice) :
    SepWP (nestedChildPurePC10.rebase nestedChildPl10.base (fun _ => none)) (s0.readReg64 .lr) s0
      (inputBytes p (192 :: suffix) ∗ memRegion (s0.sp - 128#64) 128 ∗ memRegion out 32 ∗
        (slice ↦₆₄ p) ∗ ((slice + 8#64) ↦₆₄ BitVec.ofNat 64 (suffix.length + 1)))
      (sepPost (fun sf => sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧ MallocngProcPreserved s0 sf)
        (inputBytes p (192 :: suffix) ∗ memRegion (s0.sp - 128#64) 128 ∗ nestedChildOk out 1#64 0 0 ∗
          (slice ↦₆₄ (p + 1#64)) ∗ ((slice + 8#64) ↦₆₄ BitVec.ofNat 64 suffix.length))) := by
  have hlen : BitVec.ofNat 64 (suffix.length + 1) ≠ 0#64 := by bv_arith
  have hsub : BitVec.ofNat 64 (suffix.length + 1) - 1#64 = BitVec.ofNat 64 suffix.length := by bv_arith
  simp only [Reg.x0, Reg.x1] at hx0 hx1
  wp_conv_pre =>
    rw [memRegion_split out 8 24 (by decide), memRegion_split (out + 8#64) 8 16 (by decide),
      memRegion_split (out + 8#64 + 8#64) 8 8 (by decide)]
  simp only [memRegion_eight, sepExists_sepConj_left, sepExists_sepConj_right]
  repeat' (apply SepWP.exists_elim; intro)
  unfold inputBytes
  simp only [List.map_cons, pointsToBytesRO_cons]
  wp_steps
  unfold nestedChildOk CalleeSavedPreserved MallocngProcPreserved
  repeat' (first | wp_done | (wp_step; wp_steps))

end CaseStudies.AlloyRlp.Proofs
