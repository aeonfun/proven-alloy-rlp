module

public import CaseStudies.AlloyRlp.Proofs.HeapVecU8First

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

theorem heapU8ListHeaderShape_bounds {bytes : List UInt8} {n off : Nat}
    (hs : HeapU8ListHeaderShape bytes n off) : off + n ≤ bytes.length := by
  cases hs <;> simp only [List.length_cons, List.length_append] <;> omega

/-- The independently specified list payload, not any outside suffix, determines
the first error and the exact cleared ABI result. -/
theorem heapVecU8_first_error_model (bytes : List UInt8) (header : Header) (off : Nat)
    (child : UInt8) (tail : List UInt8) (e : DecodeError)
    (ho : decodeHeader bytes = .ok (header, off)) (hl : header.list = true)
    (hp : (bytes.drop off).take header.payloadLength = child :: tail)
    (he : decodeUInt 1 (child :: tail) = .error e) :
    decodeVecU8Result bytes = { error := e.code } := by
  simp [decodeVecU8Result, decodeVecU8, decodeUIntList, decodeBytesList,
    decodeBytes, ho, hl, hp, decodeUIntItems, he,
    Except.mapError, Except.bind, Bind.bind, Except.map, heapByteResult]

/-- Complete unchanged heap export contract for every malformed first item in
any successfully parsed list. All short/long headers, arbitrary legal placement,
output initialization, heap interface and outside suffix are covered. This is
a closed nonallocating path, not the unrestricted allocating export theorem. -/
theorem heapVecU8_first_error [RlpHeapPlaced] (h : HeapContext)
    (bytes initial : List UInt8) (header : Header) (off : Nat)
    (child : UInt8) (tail : List UInt8) (e : DecodeError)
    (ho : decodeHeader bytes = .ok (header, off)) (hl : header.list = true)
    (hp : (bytes.drop off).take header.payloadLength = child :: tail)
    (he : decodeUInt 1 (child :: tail) = .error e) :
    let prog := heapPC12.rebase heapPl12.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "rlp_decode_vec_u8")
      (alloyRlpHeapMultiLib.withCodeLoaded heapMpl
        (heapCallSpec heapMpl h (decoderArgs bytes) bytes initial 1 (decodeVecU8Result bytes))) := by
  have hn : 0 < header.payloadLength := by
    have ht := congrArg List.length hp
    simp only [List.length_take, List.length_cons] at ht
    omega
  have hshape := heapU8ListHeaderShape_of_decode bytes header off ho hl hn
  have hbound := heapU8ListHeaderShape_bounds hshape
  have hlenpay : header.payloadLength = (child :: tail).length := by
    have ht := congrArg List.length hp
    simp only [List.length_take, List.length_drop] at ht
    omega
  let preBytes := bytes.take off
  let suffix := (bytes.drop off).drop header.payloadLength
  have hprefix : preBytes.length = off := by
    simp only [preBytes, List.length_take]
    omega
  have hsplit : bytes = preBytes ++ ((child :: tail) ++ suffix) := by
    calc
      bytes = preBytes ++ bytes.drop off := (List.take_append_drop off bytes).symm
      _ = preBytes ++ ((bytes.drop off).take header.payloadLength ++ suffix) := by
        exact congrArg (fun xs => preBytes ++ xs)
          (List.take_append_drop header.payloadLength (bytes.drop off)).symm
      _ = _ := by rw [hp]
  have hinput : ∀ p, inputBytes p bytes =
      inputBytes p preBytes ∗ inputBytes (p + BitVec.ofNat 64 off) (child :: tail) ∗
      inputBytes (p + BitVec.ofNat 64 off + BitVec.ofNat 64 (child :: tail).length) suffix := by
    intro p
    simp only [hsplit, inputBytes, List.map_append, pointsToBytesRO_append,
      List.length_map, hprefix]
  dsimp only
  rw [heapVecU8_first_error_model bytes header off child tail e ho hl hp he]
  wp_entry
  have he0 : e.code ≠ 0 := by cases e <;> simp [DecodeError.code, RlpError.code] <;> split <;> decide
  have hargs : ∀ rv ∈ decoderArgs bytes a, s0.readReg64 rv.1 = rv.2 := by assumption
  have hx0 := hargs (.x0, a.input) (by simp [decoderArgs])
  have hx1 := hargs (.x1, BitVec.ofNat 64 bytes.length) (by simp [decoderArgs])
  have hx2 := hargs (.x2, a.output) (by simp [decoderArgs])
  have hsp0 : s0.sp = a.sp := by assumption
  have hbytes63 : bytes.length < 2^63 := by assumption
  have hb : bytes.length < 2^64 := by omega
  have hbchild : (child :: tail).length < 2^64 := by omega
  have hin : a.input.toNat + bytes.length ≤ 2^64 := by assumption
  have hpadd : (a.input + BitVec.ofNat 64 off).toNat = a.input.toNat + off := by
    by_cases heq : a.input.toNat + off = 2^64
    · have := BitVec.isLt a.input
      omega
    · bv_arith
  have hfit : (a.input + BitVec.ofNat 64 off).toNat + (child :: tail).length ≤ 2^64 := by
    rw [hpadd]
    omega
  refine SepWP.mono (oom := fun _ => ⌜False⌝) ?_ (fun _ _ _ _ hp => hp)
  change SepWP _ _ _ _ (fun sf Q =>
    (sf.mem ⊨ Q ∗ R →
      sf.mem ⊨ (heapCallSpec heapMpl h (decoderArgs bytes) bytes initial 1
        { error := e.code }).post a s0 sf ∗ R) ∧
      sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf)
  refine heap_pure_error_lift h heapMpl a bytes initial 1 e.code he0
    (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _) ?_
  change SepWP (heapPurePC12.rebase heapPl12.base (fun _ => none)) _ _ _ _
  have hlen : initial.length = 40 := by assumption
  have hmem : pointsToBytes a.output (initial.map UInt8.toBitVec) ⊢ memRegion a.output 40 := by
    simpa only [List.length_map, hlen] using
      pointsToBytes_entails_memRegion a.output (initial.map UInt8.toBitVec)
  refine SepWP.weaken_pre (sepConj_mono_right (sepConj_mono_left hmem)) ?_
  wp_conv_pre =>
    rw [heap_data, show heapScratchBytes = 8192 by rfl,
      memRegion_split_sub a.sp 8192 8064 128]
  apply MultiPlacedLib.seq_codeLoaded (mid := heapPl12.base + 380#64) ‹_›
  refine SepWP.bind_sepPost
    (heapVecU8_pure_list_enter s0 bytes header off a.input a.output ho hl hn hb
      (by wp_norm_lhs) (by assumption) (by assumption) hx0 hx1 hx2)
    (F := memRegion a.output 40 ∗ memRegion (a.sp - 8192#64) 8064 ∗
      pointsToBytesRO (heapMpl.ρ heapErrorTableSym) alloyRlpHeapPlacedData1 ∗ heapDataFrame heapMpl ∗
      MallocngEnv h.iface h.γ (heapMallocngAddrs heapMpl) h.tp h.brkStart
        h.budget h.dynamicIvs s0) (by rw [hsp0]; sep_frame) ?_
  intro sm hpcm hrunm hm
  rcases hm with ⟨hspm, hfpm, _, h2m, h8m, h19m, _, _, h22m, _,
    h25m, h26m, h27m, h28m, hvm, hprocm⟩
  apply SepWP.done hpcm hrunm
  intro hclm
  have hsp_alignm : sm.spAligned = true := by
    unfold State.spAligned at *
    rw [hspm]
    bv_arith
  let frame :=
    inputBytes a.input preBytes ∗
    inputBytes (a.input + BitVec.ofNat 64 off + BitVec.ofNat 64 (child :: tail).length) suffix ∗
    memRegion (a.sp - 8192#64) 8064 ∗ heapDataFrame heapMpl ∗
    MallocngEnv h.iface h.γ (heapMallocngAddrs heapMpl) h.tp h.brkStart
      h.budget h.dynamicIvs s0
  refine SepWP.weaken_pre (P' := _ ∗ frame) ?_
    (SepWP.mono (SepWP.frame_sepPost
      (heapVecU8_pure_first_error_return s0 sm child tail (a.input + BitVec.ofNat 64 off)
        a.output e he hbchild hfit hpcm hrunm hsp_alignm hclm
        (by rw [hfpm, hspm]; bv_arith) (by simpa only [hlenpay] using h8m)
        h19m h2m h22m h25m h26m h27m h28m hvm) (F := frame)) ?_)
  · rw [hinput]
    simp only [frame, hspm, hsp0, hlenpay]
    sep_frame
  · intro sf Q _ _ ⟨hret, hent⟩
    refine ⟨hret.1, ?_, ?_, hret.2.2.1, Entails.trans hent ?_⟩
    · unfold MallocngProcPreserved at *
      simp_all
    · rw [hret.2.1, hspm]
      bv_arith
    · unfold heapErrorFrame
      rw [heap_data, memRegion_split_sub a.sp 8192 8064 128, hinput]
      simp only [frame, hspm, hsp0]
      sep_entail

end CaseStudies.AlloyRlp.Proofs
