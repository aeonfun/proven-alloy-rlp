module

public import CaseStudies.AlloyRlp.Proofs.HeapVecU64Inline

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Complete one-byte canonical item iteration: parsing, checked available
capacity, the real u64 store, length update and next-item/return branch. -/
theorem heapVecU64_one_item [RlpHeapPlaced] (s0 : State)
    (first : UInt8) (rest : List UInt8) (p data : BitVec 64) (capacity length : Nat)
    (hp : 0 < first.toNat ∧ first.toNat ≤ 128)
    (hroom : length < capacity) (hcap : capacity < 2^64)
    (hb : (first :: rest).length < 2^64)
    (hpc : s0.pc = heapPl11.base + 420#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hx8 : s0.readReg64 .x8 = BitVec.ofNat 64 (first :: rest).length)
    (hx22 : s0.readReg64 .x22 = BitVec.ofNat 64 length)
    (hx24 : s0.readReg64 .x24 = data) :
    SepWP (heapPC11.rebase heapPl11.base (fun _ => none))
      (heapPl11.base + (if rest.length = 0 then 692#64 else 420#64)) s0
      (heapU64LoopLocals s0.sp p data capacity length (first :: rest).length ∗
        inputBytes p (first :: rest) ∗ memRegion (data + BitVec.ofNat 64 (8 * length)) 8)
      (sepPost (fun sf =>
        sf.readReg64 .x8 = BitVec.ofNat 64 rest.length ∧
        sf.readReg64 .x22 = BitVec.ofNat 64 (length + 1) ∧ heapU64ItemStable s0 sf)
        (heapU64LoopLocals s0.sp (p + 1#64) data capacity (length + 1) rest.length ∗
          inputBytes p (first :: rest) ∗
          ((data + BitVec.ofNat 64 (8 * length)) ↦₆₄
            BitVec.ofNat 64 (if first.toNat = 128 then 0 else first.toNat)))) := by
  refine SepWP.bind_sepPost
    (heapVecU64_inline_one s0 first rest p data capacity length hp hroom hcap hb
      hpc hrun hsp hx8 hx22)
    (F := memRegion (data + BitVec.ofNat 64 (8 * length)) 8) (by sep_frame) ?_
  intro sm hpcm hrunm hm
  rcases hm with ⟨hvalue, h22m, hstable⟩
  have hspm := hstable.1
  refine SepWP.done_sepPost
    (heapVecU64_push sm (p + 1#64) data
      (BitVec.ofNat 64 (if first.toNat = 128 then 0 else first.toNat)) capacity length
      rest.length (by simp only [List.length_cons] at hb; omega)
      hpcm hrunm (by simpa only [State.spAligned, hspm] using hsp) h22m ?_ hvalue)
    (F := inputBytes p (first :: rest)) (by rw [hspm]; sep_frame) ?_ ?_
  · exact hstable.2.2.2.2.2.2.2.2.1.trans hx24
  · intro sf _ _ hf
    exact ⟨hf.1, hf.2.1, heapU64ItemStable_trans hstable hf.2.2⟩
  · rw [hspm]
    sep_entail

end CaseStudies.AlloyRlp.Proofs
