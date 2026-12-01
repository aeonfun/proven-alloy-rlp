module

public import CaseStudies.AlloyRlp.Proofs.TierCResourceMonotonicity

public import CaseStudies.AlloyRlp.Proofs.NestedVecHeaderEntry
public import CaseStudies.AlloyRlp.Proofs.NestedVecFundedHeaderLoopError
public import CaseStudies.AlloyRlp.Proofs.NestedVecFirstChildHeaderError
public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorConcrete

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng
open VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Original actual decoder entry for every canonical nonempty outer list
whose reviewed child parse fails, including arbitrarily many accepted children.
Immediate child header errors need no reserve; all allocating paths are
funded. Error fields, full8192scratch, library data, released global budget,
no-orphan heap and ABI RET satisfy the unchanged return postconditions. -/
theorem nestedVec_decode_error_funded_post [RlpTierCHeapPlaced]
    (hAlloc : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl → AllocatorContract mallocngIface (tierCAllocatorPlacement mpl))
    (h : HeapContext) (s0 : State) (m : CallMemory) (bytes initial : List UInt8)
    (header : Header) (off : Nat) (e : DecodeError)
    (hh : decodeHeader bytes = .ok (header, off)) (hl : header.list = true)
    (hi : decodeVecU8Items ((bytes.drop off).take header.payloadLength).length
      ((bytes.drop off).take header.payloadLength) = .error e)
    (hpc : s0.pc = nestedPl13.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem) :
    let ctx := { h with iface := mallocngIface }
    let spec := nestedHeapSpec nestedMpl ctx bytes initial (decodeVecVecU8Result bytes)
    SepWP (nestedPC13.rebase nestedPl13.base (fun _ => none)) (s0.readReg64 .lr) s0
      (spec.pre m s0)
      (fun sf Q => sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧ (Q ⊢ spec.post m s0 sf))
      := by
  classical
  dsimp only
  have hdecode : decodeVecVecU8 bytes = .error e := by
    have hs : decodeBytesList bytes = .ok ((bytes.drop off).take header.payloadLength, off + header.payloadLength) := by
      simp [decodeBytesList, decodeBytes, hh, hl, Except.mapError, Except.bind, Bind.bind]
    simp only [decodeVecVecU8, hs, Except.bind, Bind.bind, hi]
  by_cases hfirst : TierCNestedDecodeFirstChildHeaderError bytes
  · obtain ⟨header', off', err, hh', hl', hpos', he⟩ := hfirst
    have hm := nestedVec_first_header_error_model bytes header' off' err hh' hl' hpos' he
    rw [hdecode] at hm
    cases hm
    exact nestedVec_decode_first_child_header_error_post hAlloc h s0 m bytes initial
      header' off' e hh' hl' hpos' he hpc hrun hsp hcl
  ·
    have hresult : decodeVecVecU8Result bytes = { error := e.code } := by
      simp only [decodeVecVecU8Result, hdecode]
    have hcode : e.code ≠ 0 := by
      cases e <;> try decide
      rename_i err
      cases err <;> decide
    unfold nestedHeapSpec tierCHeapCallSpec
    rw [hresult]
    apply SepWP.pure_elim
    rintro ⟨hargs, hdomain, hsp0, hscratch, _, hfit⟩
    have hx0 := hargs (.x0, m.input) (by simp [decoderArgs])
    have hx1 := hargs (.x1, BitVec.ofNat 64 bytes.length) (by simp [decoderArgs])
    have hx2 := hargs (.x2, m.output) (by simp [decoderArgs])
    have hbound : bytes.length < 2^64 := by have hh := hdomain.1.2.2.1; omega
    have hfit : TierCNestedDecodeResourcesFit { h with iface := mallocngIface }
        (tierCDecodeSize bytes) s0 := by
      rcases hfit with hn | hf
      · rcases hn with hn | hn
        · have hz := hn header off hh hl
          simp only [hz, List.take_zero, List.length_nil, decodeVecU8Items] at hi
          contradiction
        · exact False.elim (hfirst hn)
      · exact hf
    have hbounds := decodeHeader_bounds bytes header off hh
    let payload := (bytes.drop off).take header.payloadLength
    let preBytes := bytes.take off
    let suffix := (bytes.drop off).drop header.payloadLength
    have hpaylen : payload.length = header.payloadLength := by
      simp only [payload, List.length_take, List.length_drop]; omega
    rw [tierC_decode_size_of_list bytes header off hh hl, ← hpaylen] at hfit
    have hprelen : preBytes.length = off := by simp only [preBytes, List.length_take]; omega
    have hsplit : bytes = preBytes ++ (payload ++ suffix) := by
      calc
        bytes = preBytes ++ bytes.drop off := (List.take_append_drop off bytes).symm
        _ = _ := congrArg (fun xs => preBytes ++ xs) (List.take_append_drop header.payloadLength (bytes.drop off)).symm
    have hpay : payload ≠ [] := by
      intro he
      simp only [payload] at he
      rw [he, List.length_nil, decodeVecU8Items] at hi
      contradiction
    have hpos : 0 < header.payloadLength := by have hp := List.length_pos_iff.mpr hpay; omega
    have hentry := pure_nestedVec_list_enter s0 bytes header off m.input m.output hh hl hpos hbound
      hpc hrun hsp hx0 hx1 hx2
    have hsuf : suffix.length = bytes.length - off - header.payloadLength := by
      simp only [suffix, List.length_drop]
    have hentry' : NestedVecHeaderEntry s0 bytes m.input m.output off payload.length suffix.length := by
      simpa only [hsuf, hpaylen] using hentry
    have ht := nestedVec_header_loop_error_funded { h with iface := mallocngIface } hAlloc s0 bytes preBytes payload suffix
      e m.input m.output off hprelen hsplit hi hpay hbound hdomain.1.2.2.2 hsp hfit hentry' hcl
    dsimp only at ht
    have hinit : initial.length = 40 := hdomain.2
    have hmem : pointsToBytes m.output (initial.map UInt8.toBitVec) ⊢ memRegion m.output 40 := by
      simpa only [List.length_map, hinit] using pointsToBytes_entails_memRegion m.output (initial.map UInt8.toBitVec)
    refine SepWP.mono (SepWP.weaken_pre ?_ (heapVecU8_frame ht
      (F := memRegion (m.sp - 8192#64) 6784 ∗ nestedDataFrame nestedMpl))) ?_
    · rw [← tierCAllocator_env_match]
      simp only [heapScratchBytes, ← hsp0]
      rw [memRegion_split_sub s0.sp 8192 6784 1408, nested_data]
      apply Entails.trans (sepConj_mono_left (sepConj_mono_right hmem))
      sep_entail
    · intro sf Q hpcf hrunf hf
      rcases hf with ⟨Q', ⟨h0f, hspf, hcsf, hprocf, budget, hbudget, hQ'⟩, hQ⟩
      refine ⟨hspf, hcsf, Entails.trans hQ ?_⟩
      apply Entails.trans (sepConj_mono_left hQ')
      apply Entails.sepExists_right budget
      apply Entails.pure_right ⟨h0f, hprocf⟩
      rw [← tierCAllocator_postEnv_match]
      dsimp only
      unfold tierCNestedOutput
      rw [if_pos hcode]
      simp only [heapScratchBytes, ← hsp0]
      rw [memRegion_split_sub s0.sp 8192 6784 1408, nested_data]
      apply Entails.trans (Entails.pure_right hbudget (Entails.refl _))
      sep_entail

end CaseStudies.AlloyRlp.Proofs
