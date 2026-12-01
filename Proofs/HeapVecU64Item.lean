module

public import CaseStudies.AlloyRlp.Proofs.HeapVecU64Items

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Every successful u64 item iteration: parsing, checked available
capacity, the real u64 store, length update and next-item/return branch. -/
theorem heapVecU64_item_of_decode [RlpHeapPlaced] (s0 : State)
    (first : UInt8) (tail : List UInt8) (value consumed : Nat) (p data : BitVec 64) (capacity length : Nat)
    (ho : decodeUInt 8 (first :: tail) = .ok (value, consumed))
    (hroom : length < capacity) (hcap : capacity < 2^64)
    (hb : (first :: tail).length < 2^64)
    (hpc : s0.pc = heapPl11.base + 420#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hx8 : s0.readReg64 .x8 = BitVec.ofNat 64 (first :: tail).length)
    (hx22 : s0.readReg64 .x22 = BitVec.ofNat 64 length)
    (hx24 : s0.readReg64 .x24 = data) :
    SepWP (heapPC11.rebase heapPl11.base (fun _ => none))
      (heapPl11.base + (if ((first :: tail).drop consumed).length = 0 then 692#64 else 420#64)) s0
      (heapU64LoopLocals s0.sp p data capacity length (first :: tail).length ∗
        inputBytes p (first :: tail) ∗ memRegion (data + BitVec.ofNat 64 (8 * length)) 8)
      (sepPost (fun sf =>
        sf.readReg64 .x8 = BitVec.ofNat 64 ((first :: tail).drop consumed).length ∧
        sf.readReg64 .x22 = BitVec.ofNat 64 (length + 1) ∧ heapU64ItemStable s0 sf)
        (heapU64LoopLocals s0.sp (p + BitVec.ofNat 64 consumed) data capacity (length + 1) ((first :: tail).drop consumed).length ∗
          inputBytes p (first :: tail) ∗
          ((data + BitVec.ofNat 64 (8 * length)) ↦₆₄
            BitVec.ofNat 64 value))) := by
  refine SepWP.bind_sepPost
    (heapVecU64_inline_of_decode s0 first tail value consumed p data capacity length ho hroom hcap hb
      hpc hrun hsp hx8 hx22)
    (F := memRegion (data + BitVec.ofNat 64 (8 * length)) 8) (by sep_frame) ?_
  intro sm hpcm hrunm hm
  rcases hm with ⟨hvalue, h22m, hstable⟩
  have hspm := hstable.1
  refine SepWP.done_sepPost
    (heapVecU64_push sm (p + BitVec.ofNat 64 consumed) data
      (BitVec.ofNat 64 value) capacity length
      ((first :: tail).drop consumed).length (by simp only [List.length_cons, List.length_drop] at *; omega)
      hpcm hrunm (by simpa only [State.spAligned, hspm] using hsp) h22m ?_ hvalue)
    (F := inputBytes p (first :: tail)) (by rw [hspm]; sep_frame) ?_ ?_
  · exact hstable.2.2.2.2.2.2.2.2.1.trans hx24
  · intro sf _ _ hf
    exact ⟨hf.1, hf.2.1, heapU64ItemStable_trans hstable hf.2.2⟩
  · rw [hspm]
    sep_entail

end CaseStudies.AlloyRlp.Proofs
