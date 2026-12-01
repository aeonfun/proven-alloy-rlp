module

public import CaseStudies.AlloyRlp.Proofs.NestedChildFirstError
public import CaseStudies.AlloyRlp.Proofs.NestedChildHeaderPure
public import CaseStudies.AlloyRlp.Proofs.HeapVecU8FirstContract

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- The complete real nonallocating child path for every malformed first
item in any valid list header, including all eight long length widths. The
caller's outside slice advances as Rust specifies and its suffix stays owned. -/
theorem pure_nestedChild_header_first_error [RlpTierCHeapPlaced] (s0 : State)
    (bytes : List UInt8) (header : Header) (off : Nat) (child : UInt8) (tail : List UInt8)
    (p out slice : BitVec 64) (e : DecodeError)
    (ho : decodeHeader bytes = .ok (header, off)) (hl : header.list = true)
    (hp : (bytes.drop off).take header.payloadLength = child :: tail)
    (he : decodeUInt 1 (child :: tail) = .error e)
    (hb : bytes.length < 2^64) (hfit : p.toNat + bytes.length ≤ 2^64)
    (hpc : s0.pc = nestedChildPl10.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx0 : s0.readReg64 .x0 = out)
    (hx1 : s0.readReg64 .x1 = slice)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem) :
    SepWP (nestedChildPurePC10.rebase nestedChildPl10.base (fun _ => none)) (s0.readReg64 .lr) s0
      (inputBytes p bytes ∗ memRegion (s0.sp - 128#64) 128 ∗ memRegion out 32 ∗
        (slice ↦₆₄ p) ∗ ((slice + 8#64) ↦₆₄ BitVec.ofNat 64 bytes.length))
      (sepPost (fun sf => sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧ MallocngProcPreserved s0 sf)
        (∃∗ index : Nat, ⌜index < 10 ∧ heapU8ErrorCode index = e.code⌝ ∗
          inputBytes p bytes ∗ memRegion (s0.sp - 128#64) 128 ∗
          nestedChildErr out (BitVec.ofNat 64 index) ∗
          (slice ↦₆₄ (p + BitVec.ofNat 64 (off + header.payloadLength))) ∗
          ((slice + 8#64) ↦₆₄ BitVec.ofNat 64 (bytes.length - off - header.payloadLength)))) := by
  have hn : 0 < header.payloadLength := by
    have ht := congrArg List.length hp
    simp only [List.length_take, List.length_cons] at ht
    omega
  have hbound := heapU8ListHeaderShape_bounds
    (heapU8ListHeaderShape_of_decode bytes header off ho hl hn)
  have hlen : header.payloadLength = (child :: tail).length := by
    have ht := congrArg List.length hp
    simp only [List.length_take, List.length_drop] at ht
    omega
  let preBytes := bytes.take off
  let suffix := (bytes.drop off).drop header.payloadLength
  have hprefix : preBytes.length = off := by simp only [preBytes, List.length_take]; omega
  have hsplit : bytes = preBytes ++ ((child :: tail) ++ suffix) := by
    calc
      bytes = preBytes ++ bytes.drop off := (List.take_append_drop off bytes).symm
      _ = preBytes ++ ((bytes.drop off).take header.payloadLength ++ suffix) :=
        congrArg (fun xs => preBytes ++ xs) (List.take_append_drop header.payloadLength (bytes.drop off)).symm
      _ = _ := by rw [hp]
  have hinput : inputBytes p bytes = inputBytes p preBytes ∗
      inputBytes (p + BitVec.ofNat 64 off) (child :: tail) ∗
      inputBytes (p + BitVec.ofNat 64 off + BitVec.ofNat 64 (child :: tail).length) suffix := by
    simp only [hsplit, inputBytes, List.map_append, pointsToBytesRO_append, List.length_map, hprefix]
  have hpaybound : (child :: tail).length < 2^64 := by omega
  have hadd : (p + BitVec.ofNat 64 off).toNat = p.toNat + off := by bv_arith
  have hpayfit : (p + BitVec.ofNat 64 off).toNat + (child :: tail).length ≤ 2^64 := by rw [hadd]; omega
  apply MultiPlacedLib.seq_codeLoaded (mid := nestedChildPl10.base + 400#64) hcl
  refine SepWP.bind_sepPost
    (pure_nestedChild_list_enter s0 bytes header off p out slice ho hl hn hb hpc hrun hsp hx0 hx1)
    (F := memRegion out 32) (by sep_frame) ?_
  intro sm hpcm hrunm hm
  rcases hm with ⟨hspm, hfpm, h0m, h1m, h8m, h19m, h22m, h21m,
    h23m, h24m, h25m, h26m, h27m, h28m, hvecm, hprocm⟩
  apply SepWP.done hpcm hrunm
  intro hclm
  have hf := pure_nestedChild_first_error s0 sm child tail (p + BitVec.ofNat 64 off) out e he
    hpaybound hpayfit hpcm hrunm (by unfold State.spAligned at *; rw [hspm]; bv_arith)
    (by rw [hfpm, hspm]; bv_arith) (by simpa only [hlen] using h8m) h19m h0m h21m
    h23m h24m h25m h26m h27m h28m hvecm hclm
  let frame := inputBytes p preBytes ∗
    inputBytes (p + BitVec.ofNat 64 off + BitVec.ofNat 64 (child :: tail).length) suffix ∗
    (slice ↦₆₄ (p + BitVec.ofNat 64 (off + header.payloadLength))) ∗
    ((slice + 8#64) ↦₆₄ BitVec.ofNat 64 (bytes.length - off - header.payloadLength))
  refine SepWP.done_sepPost hf (F := frame) ?_ ?_ ?_
  · rw [hspm, hinput]
    have h40 : s0.sp - 128#64 + 40#64 = s0.sp - 88#64 := by bv_arith
    rw [h40, ← hlen]
    simp only [frame]
    sep_entail
  · intro sf _ _ hret
    rcases hret with ⟨hspf, hcsf, hprocf⟩
    refine ⟨by rw [hspm] at hspf; simpa only [BitVec.sub_add_cancel] using hspf, hcsf, ?_⟩
    unfold MallocngProcPreserved at *
    simp_all
  · simp only [sepExists_sepConj_left]
    apply Entails.sepExists_mono
    intro index
    simp only [sepConj_assoc]
    apply Entails.pure_left
    intro hindex
    rw [pure_sepConj_of_true hindex, hspm, hinput]
    simp only [frame]
    sep_entail

end CaseStudies.AlloyRlp.Proofs
