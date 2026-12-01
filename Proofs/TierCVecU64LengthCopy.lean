module

public import CaseStudies.AlloyRlp.Proofs.TierCHeapMemcpyCall
public import CaseStudies.AlloyRlp.Proofs.TierCVecU64LengthLoopFree

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Strengthened copy setup retains the byte count in the callee-saved x19. -/
theorem pure_tierCVecU64_length_copy_request_full [RlpTierCHeapPlaced] (s0 : State)
    (input data : BitVec 64) (length : Nat) (hpos : 0 < length) (hb : length < 2^64)
    (hne : data ≠ 0#64)
    (hpc : s0.pc = nestedPl17.base + 68#64) (hrun : s0.status = .Running)
    (hx0 : s0.readReg64 .x0 = data)
    (hx19 : s0.readReg64 .x19 = BitVec.ofNat 64 (8 * length))
    (hx21 : s0.readReg64 .x21 = input)
    (hx22 : s0.readReg64 .x22 = BitVec.ofNat 64 length) :
    SepWP (nestedPurePC17.rebase nestedPl17.base (fun _ => none)) (nestedMpl.base 19) s0 emp
      (sepPost (fun sf =>
        sf.readReg64 .x0 = data ∧ sf.readReg64 .x1 = input ∧
        sf.readReg64 .x2 = BitVec.ofNat 64 (8 * length) ∧
        sf.readReg64 .x19 = BitVec.ofNat 64 (8 * length) ∧ sf.readReg64 .x20 = data ∧
        sf.readReg64 .lr = nestedPl17.base + 96#64 ∧
        sf.sp = s0.sp ∧ heapU64FinishStable s0 sf) emp) := by
  have hnz : BitVec.ofNat 64 length ≠ 0#64 := by bv_arith
  simp only [Reg.x0, Reg.x19, Reg.x21, Reg.x22] at hx0 hx19 hx21 hx22
  unfold heapU64FinishStable MallocngProcPreserved
  wp_steps
  wp_done

/-- From a real successful malloc return to the initialized length loop:
actual copy setup, all 99 stock memcpy instructions with a borrowed read-only
source, and real loop setup. Every byte and all VM/process metadata survive. -/
theorem tierCVecU64_length_copy [RlpTierCHeapPlaced] (s0 : State)
    (values : List (BitVec 64)) (input data : BitVec 64)
    (hne : values ≠ []) (hb : 8 * values.length < 2^64) (hdata : data ≠ 0#64)
    (hpc : s0.pc = nestedPl17.base + 68#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hx0 : s0.readReg64 .x0 = data)
    (hx19 : s0.readReg64 .x19 = BitVec.ofNat 64 (8 * values.length))
    (hx21 : s0.readReg64 .x21 = input)
    (hx22 : s0.readReg64 .x22 = BitVec.ofNat 64 values.length)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem) :
    SepWP (nestedPC17.rebase nestedPl17.base (fun _ => none)) (nestedPl17.base + 108#64) s0
      (memRegion data (8 * values.length) ∗ inputBytes input (u64Slice values))
      (sepPost (fun sf =>
        ProofLib.NonSyscallPreserved s0 sf ∧ sf.sp = s0.sp ∧
        sf.readReg64 .x8 = 9#64 ∧ sf.readReg64 .x9 = data ∧
        sf.readReg64 .x19 = BitVec.ofNat 64 (8 * values.length) ∧
        sf.readReg64 .x20 = data ∧ sf.readReg64 .x21 = 0#64 ∧
        sf.readReg64 .x22 = BitVec.ofNat 64 values.length ∧
        tierCWordLengthEntryStable s0 sf)
        (pointsToBytes data ((u64Slice values).map UInt8.toBitVec) ∗
          inputBytes input (u64Slice values))) := by
  have hpos := List.length_pos_iff.mpr hne
  have hlen : values.length < 2^64 := by omega
  have hpref := SepWP.lift_noSyscalls
    (prog := nestedPC17.rebase nestedPl17.base (fun _ => none))
    (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _)
    (pure_tierCVecU64_length_copy_request_full s0 input data values.length hpos hlen hdata
      hpc hrun hx0 hx19 hx21 hx22)
  have hpref' : SepWP _ _ _ _
      (sepPost (fun sm => ProofLib.NonSyscallPreserved s0 sm ∧
        sm.readReg64 .x0 = data ∧ sm.readReg64 .x1 = input ∧
        sm.readReg64 .x2 = BitVec.ofNat 64 (8 * values.length) ∧
        sm.readReg64 .x19 = BitVec.ofNat 64 (8 * values.length) ∧ sm.readReg64 .x20 = data ∧
        sm.readReg64 .lr = nestedPl17.base + 96#64 ∧ sm.sp = s0.sp ∧ heapU64FinishStable s0 sm) emp) :=
    SepWP.mono hpref (fun _ _ _ _ hp => ⟨⟨hp.1, hp.2.1⟩, hp.2.2⟩)
  apply MultiPlacedLib.seq_codeLoaded (mid := nestedMpl.base 19) hcl
  refine SepWP.bind_sepPost hpref'
    (F := memRegion data (8 * values.length) ∗ inputBytes input (u64Slice values))
    (by simp only [emp_sepConj]; exact Entails.refl _) ?_
  intro sm hpcm hrunm hm
  rcases hm with ⟨hvm, h0m, h1m, h2m, h19m, h20m, hlrm, hspm, hstablem⟩
  apply SepWP.done hpcm hrunm
  intro hclm
  have hcopy := tierCHeap_memcpyRO_call
    (nestedPC17.rebase nestedPl17.base (fun _ => none))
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
  have h19n : sn.readReg64 .x19 = BitVec.ofNat 64 (8 * values.length) := hcsn.1.trans h19m
  have h22n : sn.readReg64 .x22 = BitVec.ofNat 64 values.length :=
    hcsn.2.2.2.1.trans (hstablem.1.trans hx22)
  have hprocm : MallocngProcPreserved s0 sm := hstablem.2.2.2.2.2.2.2.2
  have hentryn : tierCWordLengthEntryStable s0 sn := by
    unfold tierCWordLengthEntryStable heapU64FinishStable CalleeSavedPreserved MallocngProcPreserved at *
    simp_all
  have htail := SepWP.lift_noSyscalls
    (prog := nestedPC17.rebase nestedPl17.base (fun _ => none))
    (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _)
    (pure_tierCVecU64_length_loop_enter sn data hpcn hrunn h20n)
  have htail' : SepWP _ _ _ _
      (sepPost (fun sf => ProofLib.NonSyscallPreserved sn sf ∧
        sf.readReg64 .x8 = 9#64 ∧ sf.readReg64 .x9 = data ∧ sf.readReg64 .x21 = 0#64 ∧
        sf.readReg64 .x19 = sn.readReg64 .x19 ∧ tierCWordLengthStable sn sf) emp) :=
    SepWP.mono htail (fun _ _ _ _ hp => ⟨⟨hp.1, hp.2.1⟩, hp.2.2⟩)
  refine SepWP.done_sepPost htail'
    (F := pointsToBytes data ((u64Slice values).map UInt8.toBitVec) ∗
      inputBytes input (u64Slice values)) ?_ ?_ ?_
  · simpa only [emp_sepConj, inputBytes] using hQ
  · intro sf _ _ hf
    rcases hf with ⟨hvf, h8f, h9f, h21f, h19f, hstablef⟩
    have hentryf : tierCWordLengthEntryStable s0 sf := by
      unfold tierCWordLengthEntryStable tierCWordLengthStable heapU64FinishStable MallocngProcPreserved at *
      simp_all
    exact ⟨hvm.trans (hvn.trans hvf), hstablef.1.trans (hspn.trans hspm), h8f, h9f,
      h19f.trans h19n, hstablef.2.2.2.2.2.2.1.trans h20n, h21f,
      hstablef.2.2.2.2.2.2.2.1.trans h22n, hentryf⟩
  · simp only [emp_sepConj]
    exact Entails.refl _

end CaseStudies.AlloyRlp.Proofs
