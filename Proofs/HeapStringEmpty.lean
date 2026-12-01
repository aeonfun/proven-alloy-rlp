module

public import CaseStudies.AlloyRlp.Proofs.HeapStringPrefix

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Canonical empty strings, with arbitrary suffix, return the exact sentinel
record and the unchanged reviewed heap environment through the real RET. -/
theorem heapString_empty_payload [RlpHeapPlaced] (h : HeapContext) (tail initial : List UInt8) :
    let bytes : List UInt8 := 128 :: tail
    let prog := heapPC10.rebase heapPl10.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "rlp_decode_string")
      (alloyRlpHeapMultiLib.withCodeLoaded heapMpl
        (heapCallSpec heapMpl h (decoderArgs bytes) bytes initial 1 (decodeStringResult bytes))) := by
  dsimp only
  have hmodel : decodeStringResult (128 :: tail) = { consumed := 1 } := by
    simp [decodeStringResult, decodeString, decodeStr, decodeBytes, decodeHeader,
      explicitHeader, heapByteResult, Utf8Valid, utf8Valid, Except.mapError, Except.bind, Bind.bind]
  rw [hmodel]
  wp_entry
  have hargs : ∀ rv ∈ decoderArgs (128 :: tail) a, s0.readReg64 rv.1 = rv.2 := by assumption
  have hx0 := hargs (.x0, a.input) (by simp [decoderArgs])
  have hx1 := hargs (.x1, BitVec.ofNat 64 (128 :: tail : List UInt8).length) (by simp [decoderArgs])
  have hx2 := hargs (.x2, a.output) (by simp [decoderArgs])
  have hsp0 : s0.sp = a.sp := by assumption
  have hstack : 8192 ≤ a.sp.toNat := by assumption
  have hbytes : (128 :: tail : List UInt8).length < 2^64 := by omega
  have hcl : alloyRlpHeapMultiLib.CodeLoaded heapMpl s0.mem := by assumption
  have hsp : s0.spAligned = true := by assumption
  have hi : initial.length = 40 := by assumption
  have houtput : pointsToBytes a.output (initial.map UInt8.toBitVec) ⊢ memRegion a.output 40 := by
    simpa only [List.length_map, hi] using pointsToBytes_entails_memRegion a.output (initial.map UInt8.toBitVec)
  refine SepWP.mono (oom := fun _ => ⌜False⌝) ?_ (fun _ _ _ _ hp => hp)
  change SepWP _ _ _ _ (fun sf Q =>
    (sf.mem ⊨ Q ∗ R → sf.mem ⊨ (heapCallSpec heapMpl h (decoderArgs (128 :: tail))
      (128 :: tail) initial 1 { consumed := 1 }).post a s0 sf ∗ R) ∧
      sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf)
  refine heap_pure_empty_lift h heapMpl a (128 :: tail) initial 1 1 (by decide)
    (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _) ?_
  change SepWP (heapPurePC10.rebase heapPl10.base (fun _ => none)) _ _ _ _
  refine SepWP.weaken_pre (sepConj_mono_right (sepConj_mono_left houtput)) ?_
  simp only [heapScratchBytes]
  have hpref := heapString_pure_parsed_prefix s0 a (128 :: tail) 1 0 (by simp [Utf8Valid, utf8Valid]) hbytes hstack
    (fun svc => heapDecodeStr_svc_shortString svc 128 tail (by decide) (by decide) (by simp))
    hpc hrun hsp hsp0 hx0 hx1 hx2 hcl
  refine SepWP.bind_sepPost hpref
    (F := MallocngEnv h.iface h.γ (heapMallocngAddrs heapMpl) h.tp h.brkStart
      h.budget h.dynamicIvs s0) (by sep_entail) ?_
  intro sm hpcm hrunm hm
  unfold heapStringPrefixRegs at hm
  rcases hm with ⟨hspm, h19m, h20m, h24m, h25m, h26m, h27m, h28m, hvm, hprocm⟩
  unfold heapStringPrefixMemory heapStringSaved
  wp_conv_pre =>
    rw [memRegion_split a.output 8 32 (by decide),
      memRegion_split (a.output + 8#64) 8 24 (by decide),
      memRegion_split (a.output + 8#64 + 8#64) 8 16 (by decide),
      memRegion_split (a.output + 8#64 + 8#64 + 8#64) 8 8 (by decide)]
    simp only [memRegion_eight, sepExists_sepConj_left, sepExists_sepConj_right]
  repeat' (apply SepWP.exists_elim; intro)
  have hrem : BitVec.ofNat 64 (128 :: tail : List UInt8).length -
      BitVec.ofNat 64 ((128 :: tail : List UInt8).length - 1) = 1#64 := by
    have hn : 0 < (128 :: tail : List UInt8).length := by simp
    bv_omega
  wp_steps
  unfold heapPureEmptyPost heapEmptyFrame MallocngProcPreserved at *
  have hrecord : pointsToBytes a.output ((heapRecord 1 0 { consumed := 1 }).map UInt8.toBitVec) =
      (a.output ↦₆₄ 1#64) ∗ ((a.output + 8#64) ↦₆₄ 0#64) ∗
      ((a.output + 16#64) ↦₆₄ 0#64) ∗ ((a.output + 24#64) ↦₆₄ 1#64) ∗
      ((a.output + 32#64) ↦₆₄ 0#64) := by
    simpa only [BitVec.reduceToNat] using heap_record_success a.output (1#64) 0 0 1 []
  rw [hrecord]
  simp only [inputBytes]
  rw [memRegion_split_sub a.sp 8192 3984 4208,
    memRegion_split_sub a.sp 4208 4096 112,
    memRegion_split_sub a.sp 112 8 104,
    memRegion_split_sub a.sp 104 8 96,
    memRegion_split_sub a.sp 96 8 88,
    memRegion_split_sub a.sp 88 8 80,
    memRegion_split_sub a.sp 80 8 72,
    memRegion_split_sub a.sp 72 8 64,
    memRegion_split_sub a.sp 64 8 56,
    memRegion_split_sub a.sp 56 8 48,
    memRegion_split_sub a.sp 48 8 40,
    memRegion_split_sub a.sp 40 8 32,
    memRegion_split_sub a.sp 32 8 24,
    memRegion_split_sub a.sp 24 8 16,
    memRegion_split_sub a.sp 16 8 8]
  wp_done

end CaseStudies.AlloyRlp.Proofs
