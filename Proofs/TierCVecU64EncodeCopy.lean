module

public import CaseStudies.AlloyRlp.Proofs.TierCVecU64EncodePure
public import CaseStudies.AlloyRlp.Proofs.TierCHeapMemcpyCall

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Real successful copy malloc through copy setup, every stock memcpy
instruction and the encoder's first length-loop initialization. Borrowed
input remains readonly and all VM/process metadata is preserved. -/
theorem tierCVecU64_encode_copy [RlpTierCHeapPlaced] (s0 : State)
    (values : List (BitVec 64)) (input data : BitVec 64)
    (hne : values ≠ []) (hb : 8 * values.length < 2^64) (hdata : data ≠ 0#64)
    (hpc : s0.pc = nestedPl14.base + 88#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx0 : s0.readReg64 .x0 = data)
    (hx21 : s0.readReg64 .x21 = BitVec.ofNat 64 values.length)
    (hx22 : s0.readReg64 .x22 = BitVec.ofNat 64 (8 * values.length))
    (hx23 : s0.readReg64 .x23 = input)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem) :
    SepWP (nestedPC14.rebase nestedPl14.base (fun _ => none)) (nestedPl14.base + 136#64) s0
      (memRegion data (8 * values.length) ∗ inputBytes input (u64Slice values))
      (sepPost (fun sf => ProofLib.NonSyscallPreserved s0 sf ∧
        sf.readReg64 .x8 = 0#64 ∧ sf.readReg64 .x9 = 9#64 ∧ sf.readReg64 .x10 = data ∧
        sf.readReg64 .x22 = BitVec.ofNat 64 (8 * values.length) ∧
        sf.sp = s0.sp ∧ sf.readReg64 .fp = s0.readReg64 .fp ∧
        sf.readReg64 .x19 = s0.readReg64 .x19 ∧ sf.readReg64 .x20 = data ∧
        sf.readReg64 .x21 = BitVec.ofNat 64 values.length ∧
        sf.readReg64 .x23 = data + BitVec.ofNat 64 (8 * values.length) ∧
        sf.readReg64 .x24 = BitVec.ofNat 64 values.length ∧ wordEncodeHighStable s0 sf)
        (pointsToBytes data ((u64Slice values).map UInt8.toBitVec) ∗
          inputBytes input (u64Slice values))) := by
  have hpref := SepWP.lift_noSyscalls
    (prog := nestedPC14.rebase nestedPl14.base (fun _ => none))
    (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _)
    (pure_tierCVecU64_encode_copy_request s0 input data values.length
      (List.length_pos_iff.mpr hne) (by omega) hdata hpc hrun hx0 hx21 hx22 hx23)
  have hpref' : SepWP _ _ _ _
      (sepPost (fun sm => ProofLib.NonSyscallPreserved s0 sm ∧
        sm.readReg64 .x0 = data ∧ sm.readReg64 .x1 = input ∧
        sm.readReg64 .x2 = BitVec.ofNat 64 (8 * values.length) ∧
        sm.readReg64 .lr = nestedPl14.base + 120#64 ∧ sm.sp = s0.sp ∧
        sm.readReg64 .fp = s0.readReg64 .fp ∧ sm.readReg64 .x19 = s0.readReg64 .x19 ∧
        sm.readReg64 .x20 = data ∧ sm.readReg64 .x21 = BitVec.ofNat 64 values.length ∧
        sm.readReg64 .x22 = BitVec.ofNat 64 (8 * values.length) ∧ sm.readReg64 .x23 = input ∧
        sm.readReg64 .x24 = BitVec.ofNat 64 values.length ∧ wordEncodeHighStable s0 sm) emp) :=
    SepWP.mono hpref (fun _ _ _ _ hp => ⟨⟨hp.1, hp.2.1⟩, hp.2.2⟩)
  apply MultiPlacedLib.seq_codeLoaded (mid := nestedMpl.base 19) hcl
  refine SepWP.bind_sepPost hpref'
    (F := memRegion data (8 * values.length) ∗ inputBytes input (u64Slice values))
    (by simp only [emp_sepConj]; exact Entails.refl _) ?_
  intro sm hpcm hrunm hm
  rcases hm with ⟨hvm, h0m, h1m, h2m, hlrm, hspm, hfpm, h19m, h20m, h21m, h22m, _, h24m, hhighm⟩
  apply SepWP.done hpcm hrunm
  intro hclm
  have hcopy := tierCHeap_memcpyRO_call
    (nestedPC14.rebase nestedPl14.base (fun _ => none))
    (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _) rfl
    sm data input ((u64Slice values).map UInt8.toBitVec)
    (by simpa only [List.length_map, u64Slice_length] using hb) hpcm hrunm
    (by simpa only [State.spAligned, hspm] using hsp) h0m h1m
    (by simpa only [List.length_map, u64Slice_length] using h2m) hclm
  rw [hlrm] at hcopy
  simp only [List.length_map, u64Slice_length] at hcopy
  simp only [emp_sepConj, inputBytes]
  apply SepWP.seq hcopy
  intro sn Q hpcn hrunn hn
  rcases hn with ⟨⟨hvn, _, hspn, hcsn, _, hprocn⟩, hQ⟩
  have h20n : sn.readReg64 .x20 = data := hcsn.2.1.trans h20m
  have h22n : sn.readReg64 .x22 = BitVec.ofNat 64 (8 * values.length) :=
    hcsn.2.2.2.1.trans h22m
  have h19n : sn.readReg64 .x19 = s0.readReg64 .x19 := hcsn.1.trans h19m
  have h21n : sn.readReg64 .x21 = BitVec.ofNat 64 values.length := hcsn.2.2.1.trans h21m
  have h24n : sn.readReg64 .x24 = BitVec.ofNat 64 values.length := by
    unfold CalleeSavedPreserved at hcsn
    simp_all
  have hfpen : sn.readReg64 .fp = s0.readReg64 .fp := by
    unfold CalleeSavedPreserved at hcsn
    simp_all
  have hhighn : wordEncodeHighStable s0 sn := by
    unfold wordEncodeHighStable CalleeSavedPreserved MallocngProcPreserved at *
    simp_all
  have htail := SepWP.lift_noSyscalls
    (prog := nestedPC14.rebase nestedPl14.base (fun _ => none))
    (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _)
    (pure_tierCVecU64_encode_length_enter sn data values.length hpcn hrunn h20n h22n)
  have htail' : SepWP _ _ _ _
      (sepPost (fun sf => ProofLib.NonSyscallPreserved sn sf ∧
        sf.readReg64 .x8 = 0#64 ∧ sf.readReg64 .x9 = 9#64 ∧ sf.readReg64 .x10 = data ∧
        sf.readReg64 .x23 = data + BitVec.ofNat 64 (8 * values.length) ∧
        sf.readReg64 .x22 = BitVec.ofNat 64 (8 * values.length) ∧ sf.sp = sn.sp ∧
        sf.readReg64 .fp = sn.readReg64 .fp ∧ sf.readReg64 .lr = sn.readReg64 .lr ∧
        sf.readReg64 .x19 = sn.readReg64 .x19 ∧ sf.readReg64 .x20 = data ∧
        sf.readReg64 .x21 = sn.readReg64 .x21 ∧ sf.readReg64 .x24 = sn.readReg64 .x24 ∧
        wordEncodeHighStable sn sf) emp) :=
    SepWP.mono htail (fun _ _ _ _ hp => ⟨⟨hp.1, hp.2.1⟩, hp.2.2⟩)
  refine SepWP.done_sepPost htail'
    (F := pointsToBytes data ((u64Slice values).map UInt8.toBitVec) ∗
      inputBytes input (u64Slice values)) ?_ ?_ ?_
  · simpa only [emp_sepConj, inputBytes] using hQ
  · intro sf _ _ hf
    rcases hf with ⟨hvf, h8f, h9f, h10f, h23f, h22f, hspf, hfpf, _, h19f, h20f, h21f, h24f, hhighf⟩
    have hhigh : wordEncodeHighStable s0 sf := by
      unfold wordEncodeHighStable MallocngProcPreserved at *
      simp_all
    exact ⟨hvm.trans (hvn.trans hvf), h8f, h9f, h10f, h22f, hspf.trans (hspn.trans hspm),
      hfpf.trans hfpen, h19f.trans h19n, h20f, h21f.trans h21n, h23f, h24f.trans h24n, hhigh⟩
  · simp only [emp_sepConj]
    exact Entails.refl _

end CaseStudies.AlloyRlp.Proofs
