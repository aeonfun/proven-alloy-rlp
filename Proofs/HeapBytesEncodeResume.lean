module

public import CaseStudies.AlloyRlp.Proofs.HeapBytesEncodeLong

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Every successful allocation resumes through encoding, record stores and
RET, with exact initialized bytes and the entire encoder frame recovered. -/
theorem heapBytesEncode_pure_resume [RlpHeapPlaced] (entry s0 : State)
    (bytes : List UInt8) (p out data : BitVec 64) (hb : bytes.length < 2^59)
    (hne : data ≠ 0#64)
    (hpc : s0.pc = heapPl13.base + 104#64) (hrun : s0.status = .Running)
    (hspa : entry.spAligned = true) (hsp : s0.sp = entry.sp - 112#64)
    (hfp : s0.readReg64 .fp = s0.sp + 32#64)
    (hcl : alloyRlpHeapMultiLib.CodeLoaded heapMpl s0.mem)
    (hx0 : s0.readReg64 .x0 = data)
    (hx19 : s0.readReg64 .x19 = out)
    (hx20 : s0.readReg64 .x20 = BitVec.ofNat 64 bytes.length)
    (hx21 : s0.readReg64 .x21 = p)
    (hx22 : s0.readReg64 .x22 = BitVec.ofNat 64 (encodeBytes bytes).length)
    (hstable : heapBytesEncodeStable entry s0) :
    SepWP (heapPurePC13.rebase heapPl13.base (fun _ => none)) (entry.readReg64 .lr) s0
      (inputBytes p bytes ∗ memRegion data (encodeBytes bytes).length ∗
        memRegion out 40 ∗ heapBytesEncodeFrame s0.sp entry)
      (sepPost (fun sf => sf.readReg64 .x0 = 0#64 ∧ sf.sp = entry.sp ∧
        CalleeSavedPreserved entry sf ∧ MallocngProcPreserved entry sf)
        (inputBytes p bytes ∗
          heapBytesEncodeRecord out data (encodeBytes bytes).length (encodeBytes bytes).length ∗
          pointsToBytes data ((encodeBytes bytes).map UInt8.toBitVec) ∗
          memRegion (entry.sp - 112#64) 112)) := by
  have hsp0 : s0.spAligned = true := by
    unfold State.spAligned at *
    rw [hsp]
    bv_arith
  have hcap : (encodeBytes bytes).length < 2^63 := by
    have := heapBytesEncode_length_bound bytes (by omega)
    omega
  have hlen : bytes.length ≤ (encodeBytes bytes).length := heapBytesEncode_length_ge bytes
  have hwrite := if hs : bytes.length < 56 then
      heapBytesEncode_pure_write_short s0 bytes p data hs hne hpc hrun hsp0 hcl
        hx0 hx20 hx21 hx22
    else heapBytesEncode_pure_write_long s0 bytes p data (by omega) hb hne hpc hrun
      hsp0 hfp hcl hx0 hx20 hx21 hx22
  apply MultiPlacedLib.seq_codeLoaded (mid := heapPl13.base + 196#64) hcl
  refine SepWP.bind_sepPost hwrite
    (F := memRegion out 40 ∗ heapBytesEncodeSaved s0.sp entry)
    (by unfold heapBytesEncodeFrame; sep_frame) ?_
  intro sm hpcm hrunm hm
  rcases hm with ⟨hspm, hfpm, h19m, h20m, h21m, h22m, h23m, h24m, hstablem⟩
  apply SepWP.done hpcm hrunm
  intro hclm
  have hstable' : heapBytesEncodeStable entry sm := by
    unfold heapBytesEncodeStable MallocngProcPreserved at *
    simp_all
  refine SepWP.done_sepPost
    (heapBytesEncode_pure_return entry sm out data bytes.length
      ((encodeBytes bytes).length - bytes.length) (encodeBytes bytes).length
      hcap hpcm hrunm hspa (hspm.trans hsp) (h19m.trans hx19)
      (h20m.trans hx20) (h22m.trans hx22) h23m h24m hstable')
    (F := inputBytes p bytes ∗ pointsToBytes data ((encodeBytes bytes).map UInt8.toBitVec))
    (by unfold heapBytesEncodeFrame; rw [hspm]; sep_frame)
    (by intro sf _ _ hf; exact hf) ?_
  rw [Nat.sub_add_cancel hlen]
  sep_entail

theorem heapBytesEncode_resume [RlpHeapPlaced] (entry s0 : State)
    (bytes : List UInt8) (p out data : BitVec 64) (hb : bytes.length < 2^59)
    (hne : data ≠ 0#64)
    (hpc : s0.pc = heapPl13.base + 104#64) (hrun : s0.status = .Running)
    (hspa : entry.spAligned = true) (hsp : s0.sp = entry.sp - 112#64)
    (hfp : s0.readReg64 .fp = s0.sp + 32#64)
    (hcl : alloyRlpHeapMultiLib.CodeLoaded heapMpl s0.mem)
    (hx0 : s0.readReg64 .x0 = data)
    (hx19 : s0.readReg64 .x19 = out)
    (hx20 : s0.readReg64 .x20 = BitVec.ofNat 64 bytes.length)
    (hx21 : s0.readReg64 .x21 = p)
    (hx22 : s0.readReg64 .x22 = BitVec.ofNat 64 (encodeBytes bytes).length)
    (hstable : heapBytesEncodeStable entry s0) :
    SepWP (heapPC13.rebase heapPl13.base (fun _ => none)) (entry.readReg64 .lr) s0
      (inputBytes p bytes ∗ memRegion data (encodeBytes bytes).length ∗
        memRegion out 40 ∗ heapBytesEncodeFrame s0.sp entry)
      (fun sf Q => ProofLib.NonSyscallPreserved s0 sf ∧
        sepPost (fun sf => sf.readReg64 .x0 = 0#64 ∧ sf.sp = entry.sp ∧
          CalleeSavedPreserved entry sf ∧ MallocngProcPreserved entry sf)
          (inputBytes p bytes ∗
            heapBytesEncodeRecord out data (encodeBytes bytes).length (encodeBytes bytes).length ∗
            pointsToBytes data ((encodeBytes bytes).map UInt8.toBitVec) ∗
            memRegion (entry.sp - 112#64) 112) sf Q) := by
  apply SepWP.lift_noSyscalls
    (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _)
  exact heapBytesEncode_pure_resume entry s0 bytes p out data hb hne hpc hrun hspa
    hsp hfp hcl hx0 hx19 hx20 hx21 hx22 hstable

end CaseStudies.AlloyRlp.Proofs
