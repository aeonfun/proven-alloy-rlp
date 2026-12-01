module

public import CaseStudies.AlloyRlp.Proofs.TierCVecU64EncodeCopy

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- All instructions between the successful borrowed-copy malloc and the
actual output malloc: stock readonly memcpy, arbitrary-u64 CLZ length loop,
enclosing-list size/overflow check and compiler marker. The exact output size
comes from the canonical model; no output allocator outcome is assumed. -/
theorem tierCVecU64_encode_size [RlpTierCHeapPlaced] (s0 : State)
    (values : List (BitVec 64)) (input data : BitVec 64)
    (hne : values ≠ []) (hb : 8 * values.length < 2^64)
    (hencoded : headerLength ⟨true, u64PayloadLength values⟩ + u64PayloadLength values < 2^63)
    (hdata : data ≠ 0#64)
    (hpc : s0.pc = nestedPl14.base + 88#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx0 : s0.readReg64 .x0 = data)
    (hx21 : s0.readReg64 .x21 = BitVec.ofNat 64 values.length)
    (hx22 : s0.readReg64 .x22 = BitVec.ofNat 64 (8 * values.length))
    (hx23 : s0.readReg64 .x23 = input)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem) :
    let size := headerLength ⟨true, u64PayloadLength values⟩ + u64PayloadLength values
    SepWP (nestedPC14.rebase nestedPl14.base (fun _ => none)) (nestedMpl.base 22) s0
      (memRegion data (8 * values.length) ∗ inputBytes input (u64Slice values))
      (sepPost (fun sf => ProofLib.NonSyscallPreserved s0 sf ∧
        sf.readReg64 .x0 = BitVec.ofNat 64 size ∧ sf.readReg64 .x22 = BitVec.ofNat 64 size ∧
        sf.readReg64 .lr = nestedPl14.base + 240#64 ∧ sf.sp = s0.sp ∧
        sf.readReg64 .fp = s0.readReg64 .fp ∧ sf.readReg64 .x19 = s0.readReg64 .x19 ∧
        sf.readReg64 .x20 = data ∧ sf.readReg64 .x21 = BitVec.ofNat 64 values.length ∧
        sf.readReg64 .x23 = data + BitVec.ofNat 64 (8 * values.length) ∧
        sf.readReg64 .x24 = BitVec.ofNat 64 values.length ∧ wordEncodeHighStable s0 sf)
        (pointsToBytes data ((u64Slice values).map UInt8.toBitVec) ∗
          inputBytes input (u64Slice values))) := by
  dsimp only
  have hpay : u64PayloadLength values < 2^64 := by omega
  have hpaynat : (BitVec.ofNat 64 (u64PayloadLength values)).toNat = u64PayloadLength values := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hpay]
  have hheader := headerLength_bounds true (BitVec.ofNat 64 (u64PayloadLength values))
  rw [hpaynat] at hheader
  have hcopy := tierCVecU64_encode_copy s0 values input data hne hb hdata hpc hrun hsp
    hx0 hx21 hx22 hx23 hcl
  apply MultiPlacedLib.seq_codeLoaded (mid := nestedPl14.base + 136#64) hcl
  refine SepWP.bind_sepPost hcopy (F := emp) (by simp only [sepConj_emp]; exact Entails.refl _) ?_
  intro sm hpcm hrunm hm
  rcases hm with ⟨hvm, h8m, h9m, h10m, h22m, hspm, hfpm, h19m, h20m, h21m, h23m, h24m, hhighm⟩
  apply SepWP.done hpcm hrunm
  intro hclm
  have hloop := SepWP.lift_noSyscalls
    (prog := nestedPC14.rebase nestedPl14.base (fun _ => none))
    (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _)
    (pure_tierCVecU64_encode_length_loop sm values data 0 hne hb hpcm hrunm h9m h10m h22m h8m)
  simp only [Nat.zero_add] at hloop
  have hloop' : SepWP _ _ _ _
      (sepPost (fun sn => ProofLib.NonSyscallPreserved sm sn ∧
        sn.readReg64 .x9 = 9#64 ∧ sn.readReg64 .x10 = data + BitVec.ofNat 64 (8 * values.length) ∧
        sn.readReg64 .x22 = 0#64 ∧ sn.readReg64 .x8 = BitVec.ofNat 64 (u64PayloadLength values) ∧
        wordEncodeLengthStable sm sn)
        (pointsToBytes data ((u64Slice values).map UInt8.toBitVec))) :=
    SepWP.mono hloop (fun _ _ _ _ hp => ⟨⟨hp.1, hp.2.1⟩, hp.2.2⟩)
  apply MultiPlacedLib.seq_codeLoaded (mid := nestedPl14.base + 168#64) hclm
  refine SepWP.bind_sepPost hloop'
    (F := inputBytes input (u64Slice values)) (by simp only [sepConj_emp]; exact Entails.refl _) ?_
  intro sn hpcn hrunn hn
  rcases hn with ⟨hvn, _, _, _, h8n, hstablen⟩
  apply SepWP.done hpcn hrunn
  intro hcln
  have hspn : sn.sp = s0.sp := hstablen.1.trans hspm
  have htail := SepWP.lift_noSyscalls
    (prog := nestedPC14.rebase nestedPl14.base (fun _ => none))
    (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _)
    (pure_tierCVecU64_encode_output_request sn (u64PayloadLength values) hpay (by omega)
      hencoded hpcn hrunn (by simpa only [State.spAligned, hspn] using hsp) h8n hcln)
  have htail' : SepWP _ _ _ _
      (sepPost (fun sf => ProofLib.NonSyscallPreserved sn sf ∧
        sf.readReg64 .x0 = BitVec.ofNat 64
          (headerLength ⟨true, u64PayloadLength values⟩ + u64PayloadLength values) ∧
        sf.readReg64 .x22 = BitVec.ofNat 64
          (headerLength ⟨true, u64PayloadLength values⟩ + u64PayloadLength values) ∧
        sf.readReg64 .lr = nestedPl14.base + 240#64 ∧ sf.sp = sn.sp ∧
        sf.readReg64 .fp = sn.readReg64 .fp ∧ sf.readReg64 .x19 = sn.readReg64 .x19 ∧
        sf.readReg64 .x20 = sn.readReg64 .x20 ∧ sf.readReg64 .x21 = sn.readReg64 .x21 ∧
        sf.readReg64 .x23 = sn.readReg64 .x23 ∧ sf.readReg64 .x24 = sn.readReg64 .x24 ∧
        wordEncodeHighStable sn sf) emp) :=
    SepWP.mono htail (fun _ _ _ _ hp => ⟨⟨hp.1, hp.2.1⟩, hp.2.2⟩)
  refine SepWP.done_sepPost htail'
    (F := pointsToBytes data ((u64Slice values).map UInt8.toBitVec) ∗
      inputBytes input (u64Slice values)) (by simp only [emp_sepConj]; exact Entails.refl _) ?_ ?_
  · intro sf _ _ hf
    rcases hf with ⟨hvf, h0f, h22f, hlrf, hspf, hfpf, h19f, h20f, h21f, h23f, h24f, hhighf⟩
    refine ⟨hvm.trans (hvn.trans hvf), h0f, h22f, hlrf, hspf.trans hspn, ?_⟩
    unfold wordEncodeLengthStable wordEncodeHighStable MallocngProcPreserved at *
    simp_all
  · simp only [emp_sepConj]
    exact Entails.refl _

end CaseStudies.AlloyRlp.Proofs
