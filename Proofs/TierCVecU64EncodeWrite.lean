module

public import CaseStudies.AlloyRlp.Proofs.TierCVecU64EncodeSecondComplete

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- All actual output-writing instructions from successful output malloc to
the result-record path: second length pass, canonical enclosing header and
arbitrary-word item loop. Both header and integer payloads use real stock
memcpy. The exact allocation size proves every growth guard internally. -/
theorem tierCVecU64_encode_write [RlpTierCHeapPlaced] (s0 : State)
    (values : List (BitVec 64)) (data copy : BitVec 64)
    (hne : values ≠ []) (hb : 8 * values.length < 2^64)
    (hsize : headerLength ⟨true, u64PayloadLength values⟩ + u64PayloadLength values < 2^64)
    (hdata : data ≠ 0#64)
    (hpc : s0.pc = nestedPl14.base + 240#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hfp : s0.readReg64 .fp = s0.sp + 48#64)
    (hx0 : s0.readReg64 .x0 = data) (hx20 : s0.readReg64 .x20 = copy)
    (hx21 : s0.readReg64 .x21 = BitVec.ofNat 64 values.length)
    (hx22 : s0.readReg64 .x22 = BitVec.ofNat 64
      (headerLength ⟨true, u64PayloadLength values⟩ + u64PayloadLength values))
    (hx23 : s0.readReg64 .x23 = copy + BitVec.ofNat 64 (8 * values.length))
    (hx24 : s0.readReg64 .x24 = BitVec.ofNat 64 values.length)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem) :
    let size := headerLength ⟨true, u64PayloadLength values⟩ + u64PayloadLength values
    SepWP (nestedPC14.rebase nestedPl14.base (fun _ => none)) (nestedPl14.base + 360#64) s0
      (memRegion (s0.sp + 8#64) 40 ∗ pointsToBytes copy ((u64Slice values).map UInt8.toBitVec) ∗
        memRegion data size)
      (sepPost (fun sf => ProofLib.NonSyscallPreserved s0 sf ∧
        sf.readReg64 .x22 = BitVec.ofNat 64 size ∧ wordEncodeHeaderStable s0 sf)
        (((s0.sp + 8#64) ↦₆₄ BitVec.ofNat 64 values.length) ∗
          ((s0.sp + 16#64) ↦₆₄ BitVec.ofNat 64 size) ∗ ((s0.sp + 24#64) ↦₆₄ data) ∗
          ((s0.sp + 32#64) ↦₆₄ BitVec.ofNat 64 size) ∗ memRegion (s0.sp + 40#64) 8 ∗
          pointsToBytes copy ((u64Slice values).map UInt8.toBitVec) ∗
          pointsToBytes data ((encodeListU64 (values.map BitVec.toNat)).map UInt8.toBitVec))) := by
  dsimp only
  let pay := u64PayloadLength values
  let hdr := headerLength ⟨true, pay⟩
  let size := hdr + pay
  have hpay : pay < 2^64 := by dsimp [pay]; omega
  have hpref := SepWP.lift_noSyscalls
    (prog := nestedPC14.rebase nestedPl14.base (fun _ => none))
    (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _)
    (pure_tierCVecU64_encode_second s0 values data copy size hne hb hdata hpc hrun hsp
      hx0 hx20 hx21 hx22 hx23 hx24)
  have hpref' : SepWP _ _ _ _
      (sepPost (fun sm => ProofLib.NonSyscallPreserved s0 sm ∧
        sm.readReg64 .x0 = data ∧ sm.readReg64 .x8 = 0#64 ∧ sm.readReg64 .x9 = BitVec.ofNat 64 pay ∧
        sm.readReg64 .x20 = copy ∧ sm.readReg64 .x23 = copy + BitVec.ofNat 64 (8 * values.length) ∧
        wordEncodeHeaderStable s0 sm)
        (((s0.sp + 8#64) ↦₆₄ BitVec.ofNat 64 values.length) ∗
          ((s0.sp + 16#64) ↦₆₄ BitVec.ofNat 64 size) ∗ ((s0.sp + 24#64) ↦₆₄ data) ∗
          ((s0.sp + 32#64) ↦₆₄ 0#64) ∗ pointsToBytes copy ((u64Slice values).map UInt8.toBitVec))) :=
    SepWP.mono hpref (fun _ _ _ _ hp => ⟨⟨hp.1, hp.2.1⟩, hp.2.2⟩)
  apply MultiPlacedLib.seq_codeLoaded (mid := nestedPl14.base + 304#64) hcl
  refine SepWP.bind_sepPost hpref'
    (F := memRegion (s0.sp + 40#64) 8 ∗ memRegion data size) ?_ ?_
  · rw [memRegion_split (s0.sp + 8#64) 32 8 (by decide)]
    have ha : s0.sp + 8#64 + BitVec.ofNat 64 32 = s0.sp + 40#64 := by bv_arith
    rw [ha]; sep_entail
  · intro sm hpcm hrunm hm
    rcases hm with ⟨hvm, h0m, h8m, h9m, h20m, h23m, hstablem⟩
    apply SepWP.done hpcm hrunm
    intro hclm
    have hspm : sm.sp = s0.sp := hstablem.1
    have hfpm : sm.readReg64 .fp = sm.sp + 48#64 := by rw [hspm, hstablem.2.1, hfp]
    have hheader := tierCVecU64_encode_header sm data pay size hpay hsize (by dsimp [size]; omega)
      hpcm hrunm (by simpa only [State.spAligned, hspm] using hsp) hfpm h0m h8m h9m hclm
    apply MultiPlacedLib.seq_codeLoaded (mid := nestedPl14.base + 624#64) hclm
    refine SepWP.bind_sepPost hheader
      (F := ((s0.sp + 8#64) ↦₆₄ BitVec.ofNat 64 values.length) ∗
        pointsToBytes copy ((u64Slice values).map UInt8.toBitVec) ∗
        memRegion (data + BitVec.ofNat 64 hdr) pay) ?_ ?_
    · rw [hspm, memRegion_split data hdr pay (by dsimp [hdr, pay] at *; omega)]
      sep_entail
    · intro sn hpcn hrunn hn
      rcases hn with ⟨hvn, h22n, h25n, h26n, h27n, h28n, hstablen⟩
      apply SepWP.done hpcn hrunn
      intro hcln
      have hspn : sn.sp = s0.sp := hstablen.1.trans hspm
      have hfpn : sn.readReg64 .fp = sn.sp + 48#64 := by
        rw [hstablen.2.1, hfpm, hstablen.1]
      have hloop := tierCVecU64_encode_loop sn values copy data size hdr hne hb hsize
        (by dsimp [size, hdr, pay]; omega) hpcn hrunn
        (by simpa only [State.spAligned, hspn] using hsp) hfpn h22n
        (hstablen.2.2.2.2.1.trans h23m) h25n h26n
        (by simpa only [hstablen.1] using h27n) (h28n.trans h20m) hcln
      refine SepWP.done_sepPost hloop
        (F := ((s0.sp + 8#64) ↦₆₄ BitVec.ofNat 64 values.length) ∗
          pointsToBytes data ((encodeHeader ⟨true, pay⟩).map UInt8.toBitVec)) ?_ ?_ ?_
      · rw [hspn, hspm]
        sep_entail
      · intro sf _ _ hf
        rcases hf with ⟨hvf, _, h22f, hstablef⟩
        refine ⟨hvm.trans (hvn.trans hvf), h22f, ?_⟩
        unfold wordEncodeHeaderStable wordEncodeItemStable MallocngProcPreserved at *
        simp_all
      · rw [hspn, encodeListU64_model, List.map_append, pointsToBytes_append,
          List.length_map]
        change _ ⊢ _
        sep_entail

end CaseStudies.AlloyRlp.Proofs
