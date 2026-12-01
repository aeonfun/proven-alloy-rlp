module

public import CaseStudies.AlloyRlp.Proofs.NestedVecEncodeWrite

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Complete actual empty-list output after successful one-byte malloc:
RawVec initialization, c0 store, original-copy-pointer save and result entry. -/
theorem nestedVec_encode_write_empty [RlpTierCHeapPlaced] (s0 : State)
    (data copy out : BitVec 64) (hdata : data ≠ 0#64)
    (hpc : s0.pc = nestedPl15.base + 248#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hfp : s0.readReg64 .fp = s0.sp + 80#64)
    (hx0 : s0.readReg64 .x0 = data) (hx19 : s0.readReg64 .x19 = out)
    (hx21 : s0.readReg64 .x21 = 1#64) (hx23 : s0.readReg64 .x23 = 0#64)
    (hx24 : s0.readReg64 .x24 = copy) (hx25 : s0.readReg64 .x25 = copy) :
    SepWP (nestedPC15.rebase nestedPl15.base (fun _ => none)) (nestedPl15.base + 1068#64) s0
      ((memRegion (s0.sp + 8#64) 8 ∗ memRegion (s0.sp + 48#64) 24) ∗
        memRegion (s0.sp + 16#64) 8 ∗ memRegion (s0.sp + 72#64) 8 ∗ memRegion data 1)
      (sepPost (fun sf => ProofLib.NonSyscallPreserved s0 sf ∧
        sf.readReg64 .x21 = 1#64 ∧ nestedEncodeWriteStable s0 sf)
        (((s0.sp + 8#64) ↦₆₄ out) ∗ ((s0.sp + 16#64) ↦₆₄ copy) ∗
          ((s0.sp + 48#64) ↦₆₄ 1#64) ∗ ((s0.sp + 56#64) ↦₆₄ data) ∗
          ((s0.sp + 64#64) ↦₆₄ 1#64) ∗ memRegion (s0.sp + 72#64) 8 ∗ (data ↦₈ 192#8))) := by
  have hsecond := nestedEncode_lift_pure
    (pure_nestedVec_encode_second s0 [] data copy out 1 (by decide) hdata (by simp)
      hpc hrun hsp hfp hx0 hx19 hx21 hx23 (by simpa using hx24) hx25)
  simp only [List.length_nil, List.map_nil, nestedListPayloadLength_nil, nestedLengthChildren,
    sepConj_emp, ↓reduceIte] at hsecond
  refine SepWP.bind_sepPost hsecond
    (F := memRegion (s0.sp + 16#64) 8 ∗ memRegion (s0.sp + 72#64) 8 ∗ memRegion data 1)
    (Entails.refl _) ?_
  intro sm hpcm hrunm hm
  rcases hm with ⟨hvm, h8m, h0m, _, h21m, h23m, _, h25m, hstablem⟩
  have hspm : sm.sp = s0.sp := hstablem.1
  have hheader := nestedEncode_lift_pure
    (pure_nestedVec_encode_outer_header_short sm data copy 0 1 0 (by decide) (by decide) (by decide)
      (by decide) hpcm hrunm (by simpa only [State.spAligned, hspm] using hsp)
      (by rw [hstablem.2.1, hfp, hspm]) h0m h8m h21m h23m h25m)
  simp only [↓reduceIte] at hheader
  refine SepWP.done_sepPost hheader
    (F := ((s0.sp + 8#64) ↦₆₄ out) ∗ ((s0.sp + 48#64) ↦₆₄ 1#64) ∗
      ((s0.sp + 56#64) ↦₆₄ data) ∗ memRegion (s0.sp + 72#64) 8) ?_ ?_ ?_
  · rw [hspm, headerLength_short true 0 (by decide)]
    sep_entail
  · intro sf _ _ hf
    rcases hf with ⟨hvf, h21f, _, hstablef⟩
    refine ⟨hvm.trans hvf, h21f, ?_⟩
    unfold nestedEncodeWriteStable nestedEncodePassStable nestedEncodeOuterHeaderStable
      nestedEncodeHighStable MallocngProcPreserved at *
    simp_all
  · simp only [hspm, show encodeHeader ⟨true, 0⟩ = [192] from rfl,
      headerLength_short true 0 (by decide), List.map_cons, List.map_nil,
      pointsToBytes_cons, pointsToBytes_nil, sepConj_emp, show (192 : UInt8).toBitVec = 192#8 from rfl]
    sep_entail

end CaseStudies.AlloyRlp.Proofs
