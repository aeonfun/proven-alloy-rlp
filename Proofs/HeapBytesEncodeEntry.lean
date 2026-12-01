module

public import CaseStudies.AlloyRlp.Proofs.HeapBytesEncodePlaced
public import CaseStudies.AlloyRlp.Proofs.HeapBytesEncodeModel

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

@[local arm64_norm] theorem heapBytesEncode_add_sign (n k : Nat)
    (hn : n < 2^59) (hk : k ≤ 9) :
    ConditionHolds .MI (addsPState64 (BitVec.ofNat 64 k) (BitVec.ofNat 64 n)) = false := by
  rw [conditionHolds_mi_addsPState64, BitVec.msb_eq_getLsbD_last]
  bv_bits

/-- The encoder's actual 112-byte frame. The eight bytes at offset 56
are the later big-endian header temporary, not a saved register. -/
def heapBytesEncodeSaved (sp : BitVec 64) (entry : State) : SepProp :=
  ((sp + 32#64) ↦₆₄ entry.readReg64 .fp) ∗
  ((sp + 40#64) ↦₆₄ entry.readReg64 .lr) ∗
  ((sp + 48#64) ↦₆₄ entry.readReg64 .x25) ∗
  ((sp + 64#64) ↦₆₄ entry.readReg64 .x24) ∗
  ((sp + 72#64) ↦₆₄ entry.readReg64 .x23) ∗
  ((sp + 80#64) ↦₆₄ entry.readReg64 .x22) ∗
  ((sp + 88#64) ↦₆₄ entry.readReg64 .x21) ∗
  ((sp + 96#64) ↦₆₄ entry.readReg64 .x20) ∗
  ((sp + 104#64) ↦₆₄ entry.readReg64 .x19)

def heapBytesEncodeFrame (sp : BitVec 64) (entry : State) : SepProp :=
  memRegion sp 32 ∗ memRegion (sp + 56#64) 8 ∗ heapBytesEncodeSaved sp entry

def heapBytesEncodeEntryRegs (entry sf : State) (p out : BitVec 64)
    (length request : Nat) : Prop :=
  sf.sp = entry.sp - 112#64 ∧ sf.readReg64 .fp = entry.sp - 80#64 ∧
  sf.readReg64 .x19 = out ∧ sf.readReg64 .x20 = BitVec.ofNat 64 length ∧
  sf.readReg64 .x21 = p ∧ sf.readReg64 .x22 = BitVec.ofNat 64 request ∧
  sf.readReg64 .x23 = entry.readReg64 .x23 ∧
  sf.readReg64 .x24 = entry.readReg64 .x24 ∧
  sf.readReg64 .x25 = entry.readReg64 .x25 ∧
  sf.readReg64 .x26 = entry.readReg64 .x26 ∧
  sf.readReg64 .x27 = entry.readReg64 .x27 ∧
  sf.readReg64 .x28 = entry.readReg64 .x28 ∧
  calleeSavedVRegs sf = calleeSavedVRegs entry ∧ MallocngProcPreserved entry sf

/-- The real prologue and length computation stop at the BL of the compiler
allocation marker. No allocator or growth behavior is a premise. -/
theorem heapBytesEncode_pure_enter [RlpHeapPlaced] (s0 : State)
    (bytes : List UInt8) (p out : BitVec 64) (hb : bytes.length < 2^59)
    (hpc : s0.pc = heapPl13.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hx0 : s0.readReg64 .x0 = p)
    (hx1 : s0.readReg64 .x1 = BitVec.ofNat 64 bytes.length)
    (hx2 : s0.readReg64 .x2 = out) :
    SepWP (heapPurePC13.rebase heapPl13.base (fun _ => none))
      (heapPl13.base + 92#64) s0
      (inputBytes p bytes ∗ memRegion (s0.sp - 112#64) 112)
      (sepPost (fun sf => heapBytesEncodeEntryRegs s0 sf p out bytes.length
        (encodeBytes bytes).length)
        (inputBytes p bytes ∗ heapBytesEncodeFrame (s0.sp - 112#64) s0)) := by
  simp only [Reg.x0, Reg.x1, Reg.x2] at hx0 hx1 hx2
  unfold heapBytesEncodeEntryRegs heapBytesEncodeFrame heapBytesEncodeSaved MallocngProcPreserved
  by_cases hn : bytes.length = 1
  · obtain ⟨b, rfl⟩ := List.length_eq_one_iff.mp hn
    by_cases hl : b.toNat < 128
    all_goals
      have hsign := heapBytesEncode_add_sign 1 1 (by omega) (by omega)
      simp only [encodeBytes, hl, ↓reduceIte, List.length_cons, List.length_nil,
        inputBytes, List.map_cons, List.map_nil, pointsToBytesRO_cons, pointsToBytesRO_nil,
        sepConj_emp]
      wp_steps
      repeat' (first | wp_done | (wp_step; wp_steps))
  · have hm : (encodeBytes bytes).length = headerLength ⟨false, bytes.length⟩ + bytes.length := by
      simp only [encodeBytes_not_one bytes hn, List.length_append, headerLength]
    rw [hm]
    by_cases hs : bytes.length < 56
    · rw [headerLength_short false bytes.length hs]
      have hcmp : (56#64).ule (BitVec.ofNat 64 bytes.length) = false := by bv_arith
      have hsign := heapBytesEncode_add_sign bytes.length 1 hb (by omega)
      wp_steps
      repeat' (first | wp_done | (wp_step; wp_steps))
    · have hv : (BitVec.ofNat 64 bytes.length).toNat = bytes.length := by bv_arith
      have hz : (BitVec.ofNat 64 bytes.length).toNat ≠ 0 := by omega
      have hlog : bytes.length.log2 < 64 := (Nat.log2_lt (by omega)).2 (by omega)
      have hshift := clz_bytes (BitVec.ofNat 64 bytes.length) hz
      simp only [hv] at hshift
      have hcmp : (56#64).ule (BitVec.ofNat 64 bytes.length) = true := by bv_arith
      have hhead : 9#64 - BitVec.ofNat 64 (7 - bytes.length.log2 / 8) =
          BitVec.ofNat 64 (bytes.length.log2 / 8 + 2) := by bv_arith
      have hsign := heapBytesEncode_add_sign bytes.length (bytes.length.log2 / 8 + 2)
        hb (by omega)
      rw [headerLength_long false bytes.length (by omega)]
      wp_steps
      repeat' (first | wp_done | (wp_step; wp_steps))

/-- Lift the checked no-syscall execution to the shipped program, retaining
the permission/physical-memory/break facts needed at the malloc boundary. -/
theorem heapBytesEncode_enter [RlpHeapPlaced] (s0 : State)
    (bytes : List UInt8) (p out : BitVec 64) (hb : bytes.length < 2^59)
    (hpc : s0.pc = heapPl13.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hx0 : s0.readReg64 .x0 = p)
    (hx1 : s0.readReg64 .x1 = BitVec.ofNat 64 bytes.length)
    (hx2 : s0.readReg64 .x2 = out) :
    SepWP (heapPC13.rebase heapPl13.base (fun _ => none))
      (heapPl13.base + 92#64) s0
      (inputBytes p bytes ∗ memRegion (s0.sp - 112#64) 112)
      (fun sf Q => ProofLib.NonSyscallPreserved s0 sf ∧
        sepPost (fun sf => heapBytesEncodeEntryRegs s0 sf p out bytes.length
          (encodeBytes bytes).length)
          (inputBytes p bytes ∗ heapBytesEncodeFrame (s0.sp - 112#64) s0) sf Q) := by
  apply SepWP.lift_noSyscalls
    (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _)
  exact heapBytesEncode_pure_enter s0 bytes p out hb hpc hrun hsp hx0 hx1 hx2

end CaseStudies.AlloyRlp.Proofs
