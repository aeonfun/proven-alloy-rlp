module

public import CaseStudies.AlloyRlp.Proofs.DecodeAppendChildSuccess
public import CaseStudies.AlloyRlp.Proofs.DecodeAppendOwnership

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude

/-- A successful actual child reissues the full reviewed vector ownership,
including its allocation token, old initialized bytes and every spare byte. -/
theorem appendCore_owned_child_success_pure [RlpTierCHeapPlaced] (h : HeapContext) (s0 : State)
    (bytes payload : List UInt8) (value consumed : Nat) (p vec data : BitVec 64)
    (capacity length : Nat) (hd : decodeU64 bytes = .ok (value, consumed))
    (hroom : length < capacity) (hb : bytes.length < 2^64)
    (hpc : s0.pc = tchPl0.base + 340#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx2 : s0.readReg64 .x2 = vec)
    (hx8 : s0.readReg64 .x8 = BitVec.ofNat 64 bytes.length) :
    SepWP (tchPurePC0.rebase tchPl0.base (fun _ => none))
      (tchPl0.base + (if (bytes.drop consumed).length = 0 then 708#64 else 340#64)) s0
      (tierCOwnedVec h data 8 8 length capacity payload ∗
        appendRawVec vec data capacity length ∗ ((s0.sp + 8#64) ↦₆₄ p) ∗
        ((s0.sp + 16#64) ↦₆₄ BitVec.ofNat 64 bytes.length) ∗ inputBytes p bytes)
      (sepPost (fun sf => sf.readReg64 .x8 = BitVec.ofNat 64 (bytes.drop consumed).length ∧
        appendItemStable s0 sf)
        (tierCOwnedVec h data 8 8 (length + 1) capacity (payload ++ wordLE value) ∗
          appendRawVec vec data capacity (length + 1) ∗
          ((s0.sp + 8#64) ↦₆₄ (p + BitVec.ofNat 64 consumed)) ∗
          ((s0.sp + 16#64) ↦₆₄ BitVec.ofNat 64 (bytes.drop consumed).length) ∗
          inputBytes p bytes)) := by
  wp_conv_pre => unfold tierCOwnedVec
  wp_conv_pre => rw [sepConj_assoc]
  apply SepWP.pure_elim
  intro hshape
  wp_conv_pre => rw [append_storage_split_slot h data capacity length payload hshape.1 hroom (by omega)]
  refine SepWP.done_sepPost
    (appendCore_child_success_pure s0 bytes value consumed p vec data capacity length hd hroom
      (by omega) hb hpc hrun hsp hx2 hx8)
    (F := h.iface.Block h.γ data (8 * capacity) ∗
      pointsToBytes data (payload.map UInt8.toBitVec) ∗
      memRegion (data + BitVec.ofNat 64 (8 * (length + 1))) (8 * (capacity - (length + 1))))
    (by sep_frame) ?_ ?_
  · intro sf _ _ hf; exact hf
  · let G := appendRawVec vec data capacity (length + 1) ∗
      ((s0.sp + 8#64) ↦₆₄ (p + BitVec.ofNat 64 consumed)) ∗
      ((s0.sp + 16#64) ↦₆₄ BitVec.ofNat 64 (bytes.drop consumed).length) ∗ inputBytes p bytes
    refine Entails.trans (Q :=
      (h.iface.Block h.γ data (8 * capacity) ∗ pointsToBytes data (payload.map UInt8.toBitVec) ∗
        ((data + BitVec.ofNat 64 (8 * length)) ↦₆₄ BitVec.ofNat 64 value) ∗
        memRegion (data + BitVec.ofNat 64 (8 * (length + 1))) (8 * (capacity - (length + 1)))) ∗ G)
      ?_ ?_
    · dsimp only [G]; sep_entail
    · exact sepConj_mono_left (append_owned_after_store h data capacity length value payload hshape hroom)

end CaseStudies.AlloyRlp.Proofs
