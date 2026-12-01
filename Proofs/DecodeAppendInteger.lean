module

public import CaseStudies.AlloyRlp.Proofs.DecodeAppendBigEndian
public import CaseStudies.AlloyRlp.Proofs.U64Model

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- The actual short-buffer branch initializes the narrow byte loop from the
validated integer width. No payload value is assumed. -/
theorem appendCore_narrow_enter [RlpTierCHeapPlaced] (s0 : State) (width remaining : Nat)
    (hb : remaining ≤ 8) (hpc : s0.pc = tchPl0.base + 616#64)
    (hrun : s0.status = .Running)
    (hx8 : s0.readReg64 .x8 = BitVec.ofNat 64 remaining)
    (hx10 : s0.readReg64 .x10 = BitVec.ofNat 64 width) :
    SepWP (tchPC0.rebase tchPl0.base (fun _ => none)) (tchPl0.base + 656#64) s0 emp
      (sepPost (fun sf => sf.readReg64 .x20 = 0#64 ∧
        sf.readReg64 .x12 = BitVec.ofNat 64 width ∧
        sf.readReg64 .x11 = s0.readReg64 .x11 ∧ appendFoldStable s0 sf) emp) := by
  have hcmp : (BitVec.ofNat 64 remaining).ule 8#64 = true := by bv_arith
  simp only [Reg.x8, Reg.x10] at hx8 hx10
  unfold appendFoldStable appendItemStable MallocngProcPreserved
  wp_steps 4
  wp_done

/-- The actual wide-load path for all eight integer widths. Its eight-byte
read is separately owned; callers derive that ownership from the checked
remaining input extent. Bytes past the integer are retained and ignored. -/
theorem appendCore_wide_decode [RlpTierCHeapPlaced] (s0 : State) (p : BitVec 64)
    (a b c d e f g h : UInt8) (width remaining : Nat)
    (hw : 1 ≤ width ∧ width ≤ 8) (hr : 8 < remaining ∧ remaining < 2^64)
    (hpc : s0.pc = tchPl0.base + 616#64) (hrun : s0.status = .Running)
    (hx8 : s0.readReg64 .x8 = BitVec.ofNat 64 remaining)
    (hx10 : s0.readReg64 .x10 = BitVec.ofNat 64 width)
    (hx11 : s0.readReg64 .x11 = p) :
    SepWP (tchPC0.rebase tchPl0.base (fun _ => none)) (tchPl0.base + 672#64) s0
      (p ↦₆₄ᵣ (h.toBitVec ++ g.toBitVec ++ f.toBitVec ++ e.toBitVec ++
        d.toBitVec ++ c.toBitVec ++ b.toBitVec ++ a.toBitVec))
      (sepPost (fun sf =>
        sf.readReg64 .x20 = BitVec.ofNat 64 (bigEndian ([a,b,c,d,e,f,g,h].take width)) ∧
        appendFoldStable s0 sf)
        (p ↦₆₄ᵣ (h.toBitVec ++ g.toBitVec ++ f.toBitVec ++ e.toBitVec ++
          d.toBitVec ++ c.toBitVec ++ b.toBitVec ++ a.toBitVec))) := by
  have hcmp : (BitVec.ofNat 64 remaining).ule 8#64 = false := by bv_arith
  have hcases : width = 1 ∨ width = 2 ∨ width = 3 ∨ width = 4 ∨
      width = 5 ∨ width = 6 ∨ width = 7 ∨ width = 8 := by omega
  have h1 := u64_wide_1 a b c d e f g h
  have h2 := u64_wide_2 a b c d e f g h
  have h3 := u64_wide_3 a b c d e f g h
  have h4 := u64_wide_4 a b c d e f g h
  have h5 := u64_wide_5 a b c d e f g h
  have h6 := u64_wide_6 a b c d e f g h
  have h7 := u64_wide_7 a b c d e f g h
  have h8 := u64_wide_8 a b c d e f g h
  simp only [Reg.x8, Reg.x10, Reg.x11] at hx8 hx10 hx11
  rcases hcases with he | he | he | he | he | he | he | he
  all_goals
    subst width
    unfold appendFoldStable appendItemStable MallocngProcPreserved
    simp only [List.take_succ_cons, List.take_zero, bigEndian, List.foldl_cons,
      List.foldl_nil, Nat.mul_zero, Nat.zero_add]
    wp_steps 8
    wp_done

/-- After decoding a multi-byte integer, execute the actual cursor stores
and capacity test. The target is exactly the push or grow-one call setup. -/
theorem appendCore_advance_to_push [RlpTierCHeapPlaced] (s0 : State)
    (p vec data : BitVec 64) (capacity length width remaining : Nat)
    (hb : remaining < 2^64) (hw : width + 1 ≤ remaining)
    (hcap : capacity < 2^64) (hlen : length < 2^64)
    (hpc : s0.pc = tchPl0.base + 672#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx2 : s0.readReg64 .x2 = vec)
    (hx8 : s0.readReg64 .x8 = BitVec.ofNat 64 remaining)
    (hx9 : s0.readReg64 .x9 = p) (hx10 : s0.readReg64 .x10 = BitVec.ofNat 64 width) :
    SepWP (tchPC0.rebase tchPl0.base (fun _ => none))
      (tchPl0.base + (if length = capacity then 504#64 else 396#64)) s0
      (appendRawVec vec data capacity length ∗
        ((s0.sp + 8#64) ↦₆₄ p) ∗ ((s0.sp + 16#64) ↦₆₄ BitVec.ofNat 64 remaining))
      (sepPost (fun sf =>
        sf.readReg64 .x22 = BitVec.ofNat 64 length ∧
        sf.readReg64 .x20 = s0.readReg64 .x20 ∧ appendItemStable s0 sf)
        (appendRawVec vec data capacity length ∗
          ((s0.sp + 8#64) ↦₆₄ (p + BitVec.ofNat 64 (width + 1))) ∗
          ((s0.sp + 16#64) ↦₆₄ BitVec.ofNat 64 (remaining - (width + 1))))) := by
  have hinc : BitVec.ofNat 64 width + 1#64 = BitVec.ofNat 64 (width + 1) := by bv_arith
  have hremaining : BitVec.ofNat 64 remaining - BitVec.ofNat 64 (width + 1) =
      BitVec.ofNat 64 (remaining - (width + 1)) := by bv_arith
  simp only [Reg.x2, Reg.x8, Reg.x9, Reg.x10] at hx2 hx8 hx9 hx10
  by_cases hf : length = capacity
  all_goals
    have hguard : (BitVec.ofNat 64 length == BitVec.ofNat 64 capacity) = decide (length = capacity) := by
      by_cases he : length = capacity
      · simp [he]
      · have hne : BitVec.ofNat 64 length ≠ BitVec.ofNat 64 capacity := by bv_arith
        simp [he, hne]
    simp only [hf, decide_true, decide_false] at hguard
    simp only [hf, ↓reduceIte]
    unfold appendRawVec appendItemStable MallocngProcPreserved
    first | (wp_steps 8; wp_done) | (wp_steps 9; wp_done)

end CaseStudies.AlloyRlp.Proofs
