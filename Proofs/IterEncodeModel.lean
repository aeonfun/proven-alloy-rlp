module

public import CaseStudies.AlloyRlp.Proofs.IterEncodePlaced

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Iter
open Arm64 ProofLib

def u64Payload (vs : List (BitVec 64)) : List UInt8 :=
  (vs.map fun v => encodeU64 v.toNat).flatten

@[simp] theorem u64Payload_nil : u64Payload [] = [] := rfl
@[simp] theorem u64Payload_cons (v : BitVec 64) (vs : List (BitVec 64)) :
    u64Payload (v :: vs) = encodeU64 v.toNat ++ u64Payload vs := rfl
@[simp] theorem u64Payload_length (vs : List (BitVec 64)) :
    (u64Payload vs).length = u64PayloadLength vs := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    simp only [u64Payload_cons, List.length_append, ih, u64PayloadLength_cons, u64Length]

theorem encodeListU64_model (vs : List (BitVec 64)) :
    encodeListU64 (vs.map BitVec.toNat) =
      encodeHeader ⟨true, u64PayloadLength vs⟩ ++ u64Payload vs := by
  have hm : ((vs.map BitVec.toNat).map encodeU64).flatten = u64Payload vs := by
    simp only [u64Payload, List.map_map, Function.comp_def]
  simp only [encodeListU64, hm, u64Payload_length]

def listEncodeStable (s0 sf : State) : Prop :=
  sf.sp = s0.sp ∧
  sf.readReg64 .x19 = s0.readReg64 .x19 ∧
  sf.readReg64 .fp = s0.readReg64 .fp ∧
  sf.readReg64 .x25 = s0.readReg64 .x25 ∧
  sf.readReg64 .x26 = s0.readReg64 .x26 ∧
  sf.readReg64 .x27 = s0.readReg64 .x27 ∧
  sf.readReg64 .x28 = s0.readReg64 .x28 ∧
  calleeSavedVRegs sf = calleeSavedVRegs s0 ∧ NonHeapProcPreserved s0 sf

theorem list_short_prefix (n : Nat) (hn : n < 56) :
    BitVec.zeroExtend 8
      (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 n)) ||| 824633721024#64) =
      (UInt8.ofNat (192 + n)).toBitVec := by
  rw [encode_byte_ofNat]
  bv_bits

theorem list_long_prefix (k : Nat) (hk : k ≤ 7) :
    BitVec.truncate 8 (BitVec.truncate 32 (8#64 - BitVec.ofNat 64 k) - 9#32) =
      247#8 + BitVec.ofNat 8 (8 - k) := by bv_bits

end CaseStudies.AlloyRlp.Proofs.Iter
