module

public import CaseStudies.AlloyRlp.Proofs.NestedVecEncodeOuterComplete
public import CaseStudies.AlloyRlp.Proofs.NestedVecEncodeLoop

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

set_option maxHeartbeats 8000000
set_option Elab.async false

theorem encodeVecVecU8_payload (values : List (List UInt8)) :
    encodeVecVecU8 values =
      encodeHeader ⟨true, nestedListPayloadLength values⟩ ++ nestedListPayload values := by
  change encodeHeader ⟨true, (nestedListPayload values).length⟩ ++ nestedListPayload values = _
  rw [nestedListPayload_length]

def nestedEncodeWriteStable (s0 sf : State) : Prop :=
  sf.sp = s0.sp ∧ sf.readReg64 .fp = s0.readReg64 .fp ∧
    sf.readReg64 .x23 = s0.readReg64 .x23 ∧ sf.readReg64 .x24 = s0.readReg64 .x24 ∧
    calleeSavedVRegs sf = calleeSavedVRegs s0 ∧ MallocngProcPreserved s0 sf

/-- Every actual output-writing instruction after successful output malloc,
for arbitrary nonempty outer vectors. This composes RawVec initialization,
the second nested size pass, canonical enclosing header, complete arbitrary
child loop and success-record entry, with exactly the canonical output bytes. -/
theorem nestedVec_encode_write_nonempty [RlpTierCHeapPlaced] (s0 : State)
    (children : List (List UInt8 × BitVec 64)) (data copy out : BitVec 64)
    (hne : children ≠ []) (hb : 24 * children.length < 2^64) (hdata : data ≠ 0#64)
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
  dsimp only
  let payload := nestedListPayloadLength (children.map Prod.fst)
  let capacity := headerLength ⟨true, payload⟩ + payload
  have hpay : payload < 2^64 := by dsimp only [payload]; omega
  have hsecond := nestedEncode_lift_pure
    (pure_nestedVec_encode_second s0 children data copy out capacity hb hdata hchildren
      hpc hrun hsp hfp hx0 hx19 hx21 hx23 hx24 hx25)
  simp only [hne, ↓reduceIte] at hsecond
  apply MultiPlacedLib.seq_codeLoaded (mid := nestedPl15.base + 412#64) hcl
  refine SepWP.bind_sepPost hsecond
    (F := memRegion (s0.sp + 16#64) 8 ∗ memRegion (s0.sp + 72#64) 8 ∗ memRegion data capacity)
    (Entails.refl _) ?_
  intro sm hpcm hrunm hm
  rcases hm with ⟨hvm, h8m, h0m, h19m, h21m, h23m, h24m, h25m, hstablem⟩
  apply SepWP.done hpcm hrunm
  intro hclm
  have hspm : sm.sp = s0.sp := hstablem.1
  have hheader := nestedVec_encode_outer_header sm data copy payload capacity children.length hpay hcap
    (List.length_pos_iff.mpr hne) (by omega) (by dsimp only [capacity]; omega) hpcm hrunm
    (by simpa only [State.spAligned, hspm] using hsp)
    (by rw [hstablem.2.1, hfp, hspm]) h0m h8m h21m h23m h25m hclm
  apply MultiPlacedLib.seq_codeLoaded (mid := nestedPl15.base + 624#64) hclm
  refine SepWP.bind_sepPost hheader
    (F := nestedLengthChildren copy children ∗ ((s0.sp + 8#64) ↦₆₄ out) ∗
      memRegion (data + BitVec.ofNat 64 (headerLength ⟨true, payload⟩)) payload) ?_ ?_
  · rw [hspm, show capacity = headerLength ⟨true, payload⟩ + payload from rfl,
      memRegion_split data (headerLength ⟨true, payload⟩) payload (Nat.le_of_lt hcap)]
    sep_entail
  · intro sn hpcn hrunn hn
    rcases hn with ⟨hvn, h21n, h19n, h26n, h27n, hstablen⟩
    apply SepWP.done hpcn hrunn
    intro hcln
    have hspn : sn.sp = s0.sp := hstablen.1.trans hspm
    have hloop := nestedVec_encode_loop sn children copy data capacity (headerLength ⟨true, payload⟩)
      hne hb hchildren hcap (by dsimp only [payload, capacity]; omega) hpcn hrunn
      (by simpa only [State.spAligned, hspn] using hsp)
      (by rw [hstablen.2.1, hstablem.2.1, hfp, hspn]) h19n h21n
      (hstablen.2.2.2.1.trans h24m) h26n h27n hcln
    refine SepWP.done_sepPost hloop
      (F := ((s0.sp + 8#64) ↦₆₄ out) ∗ ((s0.sp + 16#64) ↦₆₄ copy) ∗
        pointsToBytes data ((encodeHeader ⟨true, payload⟩).map UInt8.toBitVec)) ?_ ?_ ?_
    · rw [hspn, hspm]
      sep_entail
    · intro sf _ _ hf
      rcases hf with ⟨hvf, _, h21f, hstablef⟩
      refine ⟨hvm.trans (hvn.trans hvf), h21f, ?_⟩
      unfold nestedEncodeWriteStable nestedEncodePassStable nestedEncodeOuterHeaderStable
        nestedEncodeLoopStable nestedEncodeHighStable MallocngProcPreserved at *
      simp_all
    · rw [hspn, encodeVecVecU8_payload, List.map_append, pointsToBytes_append, List.length_map]
      sep_entail

end CaseStudies.AlloyRlp.Proofs
