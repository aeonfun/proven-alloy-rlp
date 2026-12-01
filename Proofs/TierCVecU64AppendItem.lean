module

public import CaseStudies.AlloyRlp.Proofs.TierCVecU64AppendItems

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Every successful u64 item iteration: parsing, checked available
capacity, the real u64 store, length update and next-item/return branch. -/
theorem tierCVecU64_append_item_of_decode [RlpTierCHeapPlaced] (s0 : State)
    (first : UInt8) (tail : List UInt8) (value consumed : Nat) (vec p data : BitVec 64) (capacity length : Nat)
    (ho : decodeUInt 8 (first :: tail) = .ok (value, consumed))
    (hroom : length < capacity) (hcap : capacity < 2^64)
    (hb : (first :: tail).length < 2^64)
    (hpc : s0.pc = nestedPl0.base + 340#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx2 : s0.readReg64 .x2 = vec)
    (hx8 : s0.readReg64 .x8 = BitVec.ofNat 64 (first :: tail).length) :
    SepWP (nestedPC0.rebase nestedPl0.base (fun _ => none))
      (nestedPl0.base + (if ((first :: tail).drop consumed).length = 0 then 708#64 else 340#64)) s0
      (tierCU64AppendLocals s0.sp vec p data capacity length (first :: tail).length ∗
        inputBytes p (first :: tail) ∗ memRegion (data + BitVec.ofNat 64 (8 * length)) 8)
      (sepPost (fun sf =>
        sf.readReg64 .x8 = BitVec.ofNat 64 ((first :: tail).drop consumed).length ∧
        sf.readReg64 .x22 = BitVec.ofNat 64 length ∧ tierCU64AppendStable s0 sf)
        (tierCU64AppendLocals s0.sp vec (p + BitVec.ofNat 64 consumed) data capacity (length + 1) ((first :: tail).drop consumed).length ∗
          inputBytes p (first :: tail) ∗
          ((data + BitVec.ofNat 64 (8 * length)) ↦₆₄
            BitVec.ofNat 64 value))) := by
  refine SepWP.bind_sepPost
    (tierCVecU64_append_inline_of_decode s0 first tail value consumed vec p data capacity length ho hroom hcap hb
      hpc hrun hsp hx2 hx8)
    (F := memRegion (data + BitVec.ofNat 64 (8 * length)) 8) (by sep_frame) ?_
  intro sm hpcm hrunm hm
  rcases hm with ⟨hvalue, h22m, hstable⟩
  have hspm := hstable.1
  refine SepWP.done_sepPost
    (tierCVecU64_append_push sm vec (p + BitVec.ofNat 64 consumed) data
      (BitVec.ofNat 64 value) capacity length
      ((first :: tail).drop consumed).length (by simp only [List.length_cons, List.length_drop] at *; omega)
      hpcm hrunm (by simpa only [State.spAligned, hspm] using hsp) ?_ hvalue h22m)
    (F := inputBytes p (first :: tail)) (by rw [hspm]; sep_frame) ?_ ?_
  · exact hstable.2.2.1.trans hx2
  · intro sf _ _ hf
    exact ⟨hf.1, hf.2.1, tierCU64AppendStable_trans hstable hf.2.2⟩
  · rw [hspm]
    sep_entail

end CaseStudies.AlloyRlp.Proofs
