module

public import CaseStudies.AlloyRlp.Proofs.NestedVecInputPure
public import CaseStudies.AlloyRlp.Proofs.TierCHeapMemcpyCall

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Actual child-copy setup and all stock memcpy instructions, with exact
readonly source/initialized destination and VM preservation. The child pointer
is deliberately retained in x24 for the real subsequent descriptor stores. -/
theorem nestedInput_copy [RlpTierCHeapPlaced] (s0 : State)
    (values : List UInt8) (input data : BitVec 64) (hb : values.length < 2^64)
    (hdata : data ≠ 0#64)
    (hpc : s0.pc = nestedPl9.base + 164#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hx0 : s0.readReg64 .x0 = data)
    (hx23 : s0.readReg64 .x23 = BitVec.ofNat 64 values.length)
    (hx25 : s0.readReg64 .x25 = input)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem) :
    SepWP (nestedPC9.rebase nestedPl9.base (fun _ => none)) (nestedPl9.base + 184#64) s0
      (memRegion data values.length ∗ inputBytes input values)
      (sepPost (fun sf => ProofLib.NonSyscallPreserved s0 sf ∧
        sf.readReg64 .x23 = BitVec.ofNat 64 values.length ∧ sf.readReg64 .x24 = data ∧
        sf.readReg64 .x25 = input ∧ sf.readReg64 .x26 = s0.readReg64 .x26 ∧
        sf.readReg64 .x27 = s0.readReg64 .x27 ∧ sf.readReg64 .x28 = s0.readReg64 .x28 ∧
        nestedInputLoopStable s0 sf)
        (pointsToBytes data (values.map UInt8.toBitVec) ∗ inputBytes input values)) := by
  have hpref := SepWP.lift_noSyscalls
    (prog := nestedPC9.rebase nestedPl9.base (fun _ => none))
    (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _)
    (pure_nestedInput_copy_request s0 data input values.length hdata hpc hrun hx0 hx23 hx25)
  have hpref' : SepWP _ _ _ _
      (sepPost (fun sf => ProofLib.NonSyscallPreserved s0 sf ∧
        sf.readReg64 .x0 = data ∧ sf.readReg64 .x1 = input ∧
        sf.readReg64 .x2 = BitVec.ofNat 64 values.length ∧
        sf.readReg64 .lr = nestedPl9.base + 184#64 ∧ sf.readReg64 .x24 = data ∧
        sf.readReg64 .x23 = BitVec.ofNat 64 values.length ∧
        sf.readReg64 .x25 = input ∧ sf.readReg64 .x26 = s0.readReg64 .x26 ∧
        sf.readReg64 .x27 = s0.readReg64 .x27 ∧ sf.readReg64 .x28 = s0.readReg64 .x28 ∧
        nestedInputLoopStable s0 sf) emp) :=
    SepWP.mono hpref (fun _ _ _ _ hp => ⟨⟨hp.1, hp.2.1⟩, hp.2.2⟩)
  apply MultiPlacedLib.seq_codeLoaded (mid := nestedMpl.base 19) hcl
  refine SepWP.bind_sepPost hpref'
    (F := memRegion data values.length ∗ inputBytes input values)
    (by simp only [emp_sepConj]; exact Entails.refl _) ?_
  intro sm hpcm hrunm hm
  rcases hm with ⟨hvm, h0m, h1m, h2m, hlrm, h24m, h23m, h25m, h26m, h27m, h28m, hstablem⟩
  apply SepWP.done hpcm hrunm
  intro hclm
  have hcopy := tierCHeap_memcpyRO_call
    (nestedPC9.rebase nestedPl9.base (fun _ => none))
    (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _) rfl
    sm data input (values.map UInt8.toBitVec)
    (by simpa only [List.length_map] using hb) hpcm hrunm
    (by simpa only [State.spAligned, hstablem.1] using hsp) h0m h1m
    (by simpa only [List.length_map] using h2m) hclm
  rw [hlrm] at hcopy
  simp only [List.length_map] at hcopy
  refine SepWP.mono (SepWP.weaken_pre (by simp only [emp_sepConj, inputBytes]; exact Entails.refl _) hcopy) ?_
  intro sf Q hpcf hrunf hf
  rcases hf with ⟨⟨hvf, _, hspf, hcsf, _, hprocf⟩, hQ⟩
  refine ⟨⟨hvm.trans hvf, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hQ⟩
  all_goals unfold nestedInputLoopStable CalleeSavedPreserved MallocngProcPreserved at *; simp_all

/-- Copy and the real descriptor stores form one complete nonempty iteration.
The source remains borrowed and the destination's exact initialized bytes are
retained together with all three freshly written Rust Vec fields. -/
theorem nestedInput_copy_store [RlpTierCHeapPlaced] (s0 : State)
    (values : List UInt8) (input data record cursor : BitVec 64) (remaining : Nat)
    (hb : values.length < 2^64) (hdata : data ≠ 0#64)
    (hpos : 0 < remaining) (hrem : remaining < 2^64)
    (hpc : s0.pc = nestedPl9.base + 164#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hx0 : s0.readReg64 .x0 = data)
    (hx23 : s0.readReg64 .x23 = BitVec.ofNat 64 values.length)
    (hx25 : s0.readReg64 .x25 = input)
    (hx26 : s0.readReg64 .x26 = BitVec.ofNat 64 remaining)
    (hx27 : s0.readReg64 .x27 = record + 16#64)
    (hx28 : s0.readReg64 .x28 = cursor)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem) :
    SepWP (nestedPC9.rebase nestedPl9.base (fun _ => none))
      (nestedPl9.base + (if remaining = 1 then 232#64 else 136#64)) s0
      ((memRegion data values.length ∗ inputBytes input values) ∗ memRegion record 24)
      (sepPost (fun sf => ProofLib.NonSyscallPreserved s0 sf ∧
        sf.readReg64 .x26 = BitVec.ofNat 64 (remaining - 1) ∧
        sf.readReg64 .x27 = record + 40#64 ∧ sf.readReg64 .x28 = cursor + 16#64 ∧
        nestedInputLoopStable s0 sf)
        (pointsToBytes data (values.map UInt8.toBitVec) ∗ inputBytes input values ∗
          (record ↦₆₄ BitVec.ofNat 64 values.length) ∗ ((record + 8#64) ↦₆₄ data) ∗
          ((record + 16#64) ↦₆₄ BitVec.ofNat 64 values.length))) := by
  have hcopy := nestedInput_copy s0 values input data hb hdata hpc hrun hsp hx0 hx23 hx25 hcl
  apply SepWP.seq (SepWP.frame_sepPost hcopy (F := memRegion record 24))
  intro sm Q hpcm hrunm hm
  rcases hm with ⟨⟨hvm, h23m, h24m, _, h26m, h27m, h28m, hstablem⟩, hQ⟩
  have hstore := SepWP.lift_noSyscalls
    (prog := nestedPC9.rebase nestedPl9.base (fun _ => none))
    (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _)
    (pure_nestedInput_child_store sm record data cursor values.length remaining hpos hrem
      hpcm hrunm h23m h24m (h26m.trans hx26) (h27m.trans hx27) (h28m.trans hx28))
  have hstore' : SepWP _ _ _ _
      (sepPost (fun sf => ProofLib.NonSyscallPreserved sm sf ∧
        sf.readReg64 .x26 = BitVec.ofNat 64 (remaining - 1) ∧
        sf.readReg64 .x27 = record + 40#64 ∧ sf.readReg64 .x28 = cursor + 16#64 ∧
        nestedInputLoopStable sm sf)
        ((record ↦₆₄ BitVec.ofNat 64 values.length) ∗ ((record + 8#64) ↦₆₄ data) ∗
          ((record + 16#64) ↦₆₄ BitVec.ofNat 64 values.length))) :=
    SepWP.mono hstore (fun _ _ _ _ hp => ⟨⟨hp.1, hp.2.1⟩, hp.2.2⟩)
  refine SepWP.done_sepPost hstore'
    (F := pointsToBytes data (values.map UInt8.toBitVec) ∗ inputBytes input values)
    (Entails.trans hQ (by sep_entail)) ?_ (by sep_entail)
  intro sf _ _ hf
  rcases hf with ⟨hvf, h26f, h27f, h28f, hstablef⟩
  refine ⟨hvm.trans hvf, h26f, h27f, h28f, ?_⟩
  unfold nestedInputLoopStable MallocngProcPreserved at *
  simp_all

end CaseStudies.AlloyRlp.Proofs
