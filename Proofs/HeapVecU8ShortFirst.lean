module

public import CaseStudies.AlloyRlp.Proofs.HeapVecU8FirstSlow

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false
attribute [local irreducible] u8SlowTag

/-- Complete real-export contract for a short list whose first item takes
the outlined error path. No allocator assumption or code hook is needed. -/
theorem heapVecU8_shortList_slow [RlpHeapPlaced] (h : HeapContext)
    (first child : UInt8) (tail suffix initial : List UInt8) (e : DecodeError)
    (hp : first.toNat = 193 + tail.length) (hs : tail.length < 55)
    (hf : U8Fallback (child :: tail))
    (he : decodeUInt 1 (child :: tail) = .error e) :
    let prog := heapPC12.rebase heapPl12.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "rlp_decode_vec_u8")
      (alloyRlpHeapMultiLib.withCodeLoaded heapMpl
        (heapCallSpec heapMpl h (decoderArgs (first :: ((child :: tail) ++ suffix)))
          (first :: ((child :: tail) ++ suffix)) initial 1
          (decodeVecU8Result (first :: ((child :: tail) ++ suffix))))) := by
  dsimp only
  rw [heapVecU8_shortList_error_model first child tail suffix e hp hs he]
  wp_entry
  have hcode := heapU8ErrorCode_of_error (child :: tail) e hf he
  have he0 : e.code ≠ 0 := by
    rw [← hcode]
    apply heapU8ErrorCode_nonzero
    have := (u8_fallback_model _ hf).2
    omega
  have hargs : ∀ rv ∈ decoderArgs (first :: ((child :: tail) ++ suffix)) a,
      s0.readReg64 rv.1 = rv.2 := by assumption
  have hx0 := hargs (.x0, a.input) (by simp [decoderArgs])
  have hx1 := hargs (.x1, BitVec.ofNat 64 (first :: ((child :: tail) ++ suffix)).length)
    (by simp [decoderArgs])
  have hx2 := hargs (.x2, a.output) (by simp [decoderArgs])
  have hsp0 : s0.sp = a.sp := by assumption
  have hbytes63 : (first :: ((child :: tail) ++ suffix)).length < 2^63 := by
    simpa only [List.cons_append] using
      (show (first :: child :: (tail ++ suffix)).length < 2^63 from by assumption)
  have hb : (first :: ((child :: tail) ++ suffix)).length < 2^64 := by omega
  have hbchild : (child :: tail).length < 2^64 := by
    simp only [List.length_cons]
    omega
  have hin : a.input.toNat + (first :: ((child :: tail) ++ suffix)).length ≤ 2^64 := by
    assumption
  have hpadd : (a.input + 1#64).toNat = a.input.toNat + 1 := by
    simp only [List.length_cons, List.length_append] at hin
    bv_arith
  have hfit : (a.input + 1#64).toNat + (child :: tail).length ≤ 2^64 := by
    rw [hpadd]
    simp only [List.length_cons, List.length_append] at hin ⊢
    omega
  refine SepWP.mono (oom := fun _ => ⌜False⌝) ?_ (fun _ _ _ _ hp => hp)
  change SepWP _ _ _ _ (fun sf Q =>
    (sf.mem ⊨ Q ∗ R →
      sf.mem ⊨ (heapCallSpec heapMpl h
        (decoderArgs (first :: ((child :: tail) ++ suffix)))
        (first :: ((child :: tail) ++ suffix)) initial 1 { error := e.code }).post a s0 sf ∗ R) ∧
      sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf)
  refine heap_pure_error_lift h heapMpl a (first :: ((child :: tail) ++ suffix))
    initial 1 e.code he0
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
    (heapVecU8_pure_shortList_enter s0 first (child :: tail) suffix a.input a.output
      (by simp only [List.length_cons]; omega) (by simp) (by simp only [List.length_cons]; omega)
      hb (by wp_norm_lhs) (by assumption) (by assumption) hx0 hx1 hx2)
    (F := memRegion a.output 40 ∗ memRegion (a.sp - 8192#64) 8064 ∗
      pointsToBytesRO (heapMpl.ρ heapErrorTableSym) alloyRlpHeapPlacedData1 ∗
      heapDataFrame heapMpl ∗
      MallocngEnv h.iface h.γ (heapMallocngAddrs heapMpl) h.tp h.brkStart
        h.budget h.dynamicIvs s0)
    (by rw [hsp0]; sep_frame) ?_
  intro sm hpcm hrunm hm
  rcases hm with ⟨hspm, hfpm, _, _, h8m, _, _, _, h22m, _,
    h25m, h26m, h27m, h28m, hvm, hprocm⟩
  apply SepWP.done hpcm hrunm
  intro hclm
  have hsp_alignm : sm.spAligned = true := by
    unfold State.spAligned at *
    rw [hspm]
    bv_arith
  let frame :=
    (a.input ↦₈ᵣ first.toBitVec) ∗
    inputBytes (a.input + 1#64 + BitVec.ofNat 64 (child :: tail).length) suffix ∗
    memRegion (a.sp - 8192#64) 8064 ∗ heapDataFrame heapMpl ∗
    MallocngEnv h.iface h.γ (heapMallocngAddrs heapMpl) h.tp h.brkStart
      h.budget h.dynamicIvs s0
  refine SepWP.weaken_pre (P' := _ ∗ frame) ?_
    (SepWP.mono (SepWP.frame_sepPost
      (heapVecU8_pure_first_slow_return s0 sm child tail (a.input + 1#64) a.output
        hf hbchild hfit hpcm hrunm hsp_alignm
        hclm (by rw [hfpm, hspm]; bv_arith) h8m h22m h25m h26m h27m h28m hvm)
      (F := frame)) ?_)
  · simp only [frame, inputBytes, List.map_cons, List.map_append, pointsToBytesRO_cons,
      pointsToBytesRO_append, List.length_map, List.length_cons]
    rw [hspm, hsp0]
    sep_frame
  · intro sf Q _ _ ⟨hret, hent⟩
    rw [hcode] at hret hent
    refine ⟨hret.1, ?_, ?_, hret.2.2.1, Entails.trans hent ?_⟩
    · unfold MallocngProcPreserved at *
      simp_all
    · rw [hret.2.1, hspm]
      bv_arith
    · unfold heapErrorFrame
      rw [heap_data, memRegion_split_sub a.sp 8192 8064 128]
      simp only [frame, inputBytes, List.map_cons, List.map_append, pointsToBytesRO_cons,
        pointsToBytesRO_append, List.length_map, List.length_cons]
      rw [hspm, hsp0]
      sep_entail

/-- Every first scalar error in a canonical short list, not only zero and
Besu cases, satisfies the unchanged heap export contract through RET. -/
theorem heapVecU8_shortList_first_error [RlpHeapPlaced] (h : HeapContext)
    (first child : UInt8) (tail suffix initial : List UInt8) (e : DecodeError)
    (hp : first.toNat = 193 + tail.length) (hs : tail.length < 55)
    (he : decodeUInt 1 (child :: tail) = .error e) :
    let prog := heapPC12.rebase heapPl12.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "rlp_decode_vec_u8")
      (alloyRlpHeapMultiLib.withCodeLoaded heapMpl
        (heapCallSpec heapMpl h (decoderArgs (first :: ((child :: tail) ++ suffix)))
          (first :: ((child :: tail) ++ suffix)) initial 1
          (decodeVecU8Result (first :: ((child :: tail) ++ suffix))))) := by
  rcases heap_u8_error_cases child tail e he with hf | ⟨rfl, rfl⟩ |
    ⟨second, rest, rfl, rfl, hsecond, rfl⟩
  · exact heapVecU8_shortList_slow h first child tail suffix initial e hp hs hf he
  · exact heapVecU8_shortList_zero h first tail suffix initial hp hs
  · exact heapVecU8_shortList_besu h first second rest suffix initial
      (by simp only [List.length_cons] at hp; omega)
      (by simp only [List.length_cons] at hs; omega) hsecond

end CaseStudies.AlloyRlp.Proofs
