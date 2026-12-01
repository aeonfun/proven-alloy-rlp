module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawPhysicalSuccessRun

public import CaseStudies.AlloyRlp.Proofs.HeaderRawSuccessContract
public import CaseStudies.AlloyRlp.Proofs.HeaderRawPotentialCall

public import CaseStudies.AlloyRlp.Proofs.HeaderRawSuccessOutput
public import CaseStudies.AlloyRlp.Proofs.HeaderRawAllocatorCalls

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

local notation "J" => VerifiedLibraries.Mallocng.Proofs.mallocngIface

arm64_proof_prelude
set_option maxHeartbeats 12000000
set_option Elab.async false

/-- Full successful nonempty-list execution from the exact reviewed
precondition to the exact reviewed normal postcondition, with only the real
allocator bundle assumed. The remaining intermediate OOM witness must still
be refuted; this theorem is not exported as unrestricted raw correctness. -/
theorem raw_success_contract_run_potential [RlpRawPlaced] (ctx : HeapContext)
    (hAlloc : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl → AllocatorContract VerifiedLibraries.Mallocng.Proofs.mallocngIface (rawAllocatorHeapPlacement mpl))
    (bytes initial : List UInt8) (header : Header) (off : Nat) (spans : List (Nat × Nat))
    (ho : decodeHeader bytes = .ok (header, off)) (hl : header.list = true)
    (hn : 0 < header.payloadLength)
    (hs : rawItemSpans header.payloadLength off ((bytes.drop off).take header.payloadLength) = .ok spans)
    (m : CallMemory) (s0 : State)
    (hpc : s0.pc = rawPl16.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl s0.mem) :
    let h := {ctx with iface := VerifiedLibraries.Mallocng.Proofs.mallocngIface}
    SepWP (rawPC16.rebase rawPl16.base (fun _ => none)) (s0.readReg64 .lr) s0
      ((rawSpec rawMpl h bytes initial (decodeRawResult bytes)).pre m s0)
      (fun sf Q => sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧
        (Q ⊢ (rawSpec rawMpl h bytes initial (decodeRawResult bytes)).post m s0 sf))
      (fun sf => ⌜physPlusRw s0 ≤ physPlusRw sf ∧ s0.physMemAvail ≤ sf.physMemAvail + rawDecoderPhysicalBound (16 * spans.length) h.budget⌝) := by
  dsimp only
  let h : HeapContext := {ctx with iface := VerifiedLibraries.Mallocng.Proofs.mallocngIface}
  change SepWP _ _ _ ((rawSpec rawMpl h bytes initial (decodeRawResult bytes)).pre m s0) _ _
  have hmodel := raw_list bytes header off spans ho hl hs
  rw [hmodel]
  simp only [rawSpec, tierCHeapCallSpec]
  apply SepWP.pure_elim
  rintro ⟨hargs, ⟨hborrow, hinit⟩, hsp0, hstack, hout, hfit⟩
  have hx0 := hargs (.x0, m.input) (by simp [decoderArgs])
  have hx1 := hargs (.x1, BitVec.ofNat 64 bytes.length) (by simp [decoderArgs])
  have hx2 := hargs (.x2, m.output) (by simp [decoderArgs])
  have hbounds := decodeHeader_bounds bytes header off ho
  have hlistbounds := raw_list_bounds bytes header off spans ho hs
  have hc : spans.length ≤ bytes.length := by omega
  have hreq := raw_exact_request_fits h spans.length s0 hfit
  have hpay : ((bytes.drop off).take header.payloadLength).length = header.payloadLength := by
    simp only [List.length_take, List.length_drop]; omega
  have hne : spans ≠ [] := by
    have hshape := (spans_shape header.payloadLength off ((bytes.drop off).take header.payloadLength) spans hs).1
    intro he; rw [he] at hshape; simp at hshape; omega
  have hb : bytes.length < 2^64 := by unfold tierCBorrowDomain at hborrow; omega
  have hmem : pointsToBytes m.output (initial.map UInt8.toBitVec) ⊢ memRegion m.output 56 := by
    simpa only [List.length_map, hinit] using pointsToBytes_entails_memRegion m.output (initial.map UInt8.toBitVec)
  have hcore := raw_list_success_execute_potential hAlloc h.γ s0 m.input m.output h.tp h.brkStart bytes header off spans
    h.budget h.dynamicIvs ho hl hn hs hreq.1 hb hx0 hx1 hx2 hpc hrun hsp hcl
  refine SepWP.weaken_pre ?_ (heapVecU8_seq_frame hcore
    (F := memRegion (m.sp - 8192#64) 6512 ∗ tierCHeapLibraryData rawMpl) ?_)
  · rw [raw_allocator_env, show heapScratchBytes = 8192 by rfl,
      memRegion_split_sub m.sp 8192 7536 656,
      memRegion_split (m.sp - 8192#64) 6512 1024 (by decide)]
    rw [stackFrameAt_eq_memRegion _ _ (by decide)]
    rw [hsp0]
    have hctx : h.iface = VerifiedLibraries.Mallocng.Proofs.mallocngIface := rfl
    dsimp only [h] at *
    refine Entails.trans (sepConj_mono_left (sepConj_mono_right hmem)) ?_
    sep_entail
  · intro sf Q hpcf hrunf ⟨hret, hspf, hcsf, hprocf, data, hdata, halign, hdataBound, hQ⟩
    apply SepWP.done hpcf hrunf
    refine ⟨hspf, hcsf, Entails.trans (sepConj_mono_left hQ) ?_⟩
    apply Entails.sepExists_right
      (mallocngFreeBudget false (16 * spans.length)
        (mallocngAllocBudget true (16 * spans.length)
          (mallocngAllocBudget true (16 * spans.length) h.budget)))
    apply Entails.pure_right ⟨hret, hprocf⟩
    have houtput := raw_success_output h bytes.length m.output data spans (off + header.payloadLength)
      hne hc hreq.2.1 hdata halign hdataBound
    rw [raw_allocator_postEnv, show heapScratchBytes = 8192 by rfl,
      memRegion_split_sub m.sp 8192 7536 656,
      memRegion_split (m.sp - 8192#64) 6512 1024 (by decide),
      stackFrameAt_eq_memRegion _ _ (by decide), hsp0]
    refine Entails.trans (by sep_entail) (Entails.trans
      (sepConj_mono_left (Q := inputBytes m.input bytes ∗
        memRegion (m.sp - 8192#64) 6512 ∗ memRegion (m.sp - 8192#64 + 6512#64) 1024 ∗
        memRegion (m.sp - 656#64) 656 ∗ tierCHeapLibraryData rawMpl ∗
        MallocngPostEnv h.iface h.γ (rawAllocatorAddrs rawMpl) h.tp h.brkStart
          (mallocngFreeBudget false (16 * spans.length)
            (mallocngAllocBudget true (16 * spans.length)
              (mallocngAllocBudget true (16 * spans.length) h.budget))) h.dynamicIvs s0 sf)
        houtput) ?_)
    sep_entail

end CaseStudies.AlloyRlp.Proofs.Raw
