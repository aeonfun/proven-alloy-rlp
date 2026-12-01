module

public import CaseStudies.AlloyRlp.Proofs.NestedVecEncodeWriteEmpty

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

set_option maxHeartbeats 8000000
set_option Elab.async false

/-- All-input actual output-writing continuation after successful stock malloc.
Both empty and nonempty outer vectors write exactly the reviewed canonical
nested-list model and preserve all source fields/bytes and VM metadata. -/
theorem nestedVec_encode_write [RlpTierCHeapPlaced] (s0 : State)
    (children : List (List UInt8 × BitVec 64)) (data copy out : BitVec 64)
    (hb : 24 * children.length < 2^64) (hdata : data ≠ 0#64)
    (hchildren : ∀ child ∈ children,
      child.1.length < 2^64 ∧ byteListPayloadLength child.1 < 2^64)
    (hcap : headerLength ⟨true, nestedListPayloadLength (children.map Prod.fst)⟩ +
      nestedListPayloadLength (children.map Prod.fst) < 2^64)
    (hpc : s0.pc = nestedPl15.base + 248#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hfp : s0.readReg64 .fp = s0.sp + 80#64)
    (hx0 : s0.readReg64 .x0 = data) (hx19 : s0.readReg64 .x19 = out)
    (hx21 : s0.readReg64 .x21 = BitVec.ofNat 64
      (headerLength ⟨true, nestedListPayloadLength (children.map Prod.fst)⟩ +
        nestedListPayloadLength (children.map Prod.fst)))
    (hx23 : s0.readReg64 .x23 = BitVec.ofNat 64 children.length)
    (hx24 : s0.readReg64 .x24 = copy + BitVec.ofNat 64 (24 * children.length))
    (hx25 : s0.readReg64 .x25 = copy)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem) :
    let payload := nestedListPayloadLength (children.map Prod.fst)
    let capacity := headerLength ⟨true, payload⟩ + payload
    SepWP (nestedPC15.rebase nestedPl15.base (fun _ => none)) (nestedPl15.base + 1068#64) s0
      (((memRegion (s0.sp + 8#64) 8 ∗ memRegion (s0.sp + 48#64) 24) ∗
        nestedLengthChildren copy children) ∗ memRegion (s0.sp + 16#64) 8 ∗
        memRegion (s0.sp + 72#64) 8 ∗ memRegion data capacity)
      (sepPost (fun sf => ProofLib.NonSyscallPreserved s0 sf ∧
        sf.readReg64 .x21 = BitVec.ofNat 64 capacity ∧ nestedEncodeWriteStable s0 sf)
        (nestedLengthChildren copy children ∗
          ((s0.sp + 8#64) ↦₆₄ out) ∗ ((s0.sp + 16#64) ↦₆₄ copy) ∗
          ((s0.sp + 48#64) ↦₆₄ BitVec.ofNat 64 capacity) ∗ ((s0.sp + 56#64) ↦₆₄ data) ∗
          ((s0.sp + 64#64) ↦₆₄ BitVec.ofNat 64 capacity) ∗ memRegion (s0.sp + 72#64) 8 ∗
          pointsToBytes data ((encodeVecVecU8 (children.map Prod.fst)).map UInt8.toBitVec))) := by
  by_cases he : children = []
  · subst children
    have h := nestedVec_encode_write_empty s0 data copy out hdata hpc hrun hsp hfp
      hx0 hx19 (by simpa only [List.map_nil, nestedListPayloadLength_nil,
        headerLength_short true 0 (by decide), Nat.add_zero] using hx21)
      hx23 (by simpa using hx24) hx25
    simpa only [List.map_nil, List.length_nil, nestedLengthChildren, nestedListPayloadLength_nil,
      headerLength_short true 0 (by decide), Nat.add_zero, sepConj_emp, emp_sepConj,
      show encodeVecVecU8 [] = [192] from rfl, List.map_cons,
      pointsToBytes_cons, pointsToBytes_nil, show (192 : UInt8).toBitVec = 192#8 from rfl] using h
  · exact nestedVec_encode_write_nonempty s0 children data copy out he hb hdata hchildren hcap
      hpc hrun hsp hfp hx0 hx19 hx21 hx23 hx24 hx25 hcl

end CaseStudies.AlloyRlp.Proofs
