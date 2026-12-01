module

public import CaseStudies.AlloyRlp.Proofs.NestedVecEncodeWriteComplete
public import CaseStudies.AlloyRlp.Proofs.NestedVecEncodeFinish
public import CaseStudies.AlloyRlp.Proofs.NestedVecInputModel

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- The owned-copy helper's three RawVec words in the actual encoder frame. -/
def nestedEncodeCopiedSaved (sp : BitVec 64) (entry : State)
    (copy : BitVec 64) (length : Nat) : SepProp :=
  memRegion sp 24 ∗ ((sp + 24#64) ↦₆₄ BitVec.ofNat 64 length) ∗
    ((sp + 32#64) ↦₆₄ copy) ∗ ((sp + 40#64) ↦₆₄ BitVec.ofNat 64 length) ∗
    memRegion (sp + 48#64) 32 ∗ nestedEncodeSaveSlots sp entry

theorem nestedEncode_scratch_forget (sp out copy data : BitVec 64) (length size : Nat) :
    memRegion sp 8 ∗ ((sp + 8#64) ↦₆₄ out) ∗ ((sp + 16#64) ↦₆₄ copy) ∗
      ((sp + 24#64) ↦₆₄ BitVec.ofNat 64 length) ∗ ((sp + 32#64) ↦₆₄ copy) ∗
      ((sp + 40#64) ↦₆₄ BitVec.ofNat 64 length) ∗
      ((sp + 48#64) ↦₆₄ BitVec.ofNat 64 size) ∗ ((sp + 56#64) ↦₆₄ data) ∗
      ((sp + 64#64) ↦₆₄ BitVec.ofNat 64 size) ∗ memRegion (sp + 72#64) 8 ∗
      memRegion (sp + 80#64) 96 ⊢ memRegion sp 176 := by
  rw [memRegion_split sp 80 96 (by decide),
    memRegion_split sp 8 72 (by decide),
    memRegion_split (sp + 8#64) 8 64 (by decide),
    memRegion_split (sp + 8#64 + 8#64) 8 56 (by decide),
    memRegion_split (sp + 8#64 + 8#64 + 8#64) 8 48 (by decide),
    memRegion_split (sp + 8#64 + 8#64 + 8#64 + 8#64) 8 40 (by decide),
    memRegion_split (sp + 8#64 + 8#64 + 8#64 + 8#64 + 8#64) 8 32 (by decide),
    memRegion_split (sp + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64) 8 24 (by decide),
    memRegion_split (sp + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64) 8 16 (by decide),
    memRegion_split (sp + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64) 8 8 (by decide)]
  have h16 : sp + 8#64 + 8#64 = sp + 16#64 := by bv_arith
  have h24 : sp + 16#64 + 8#64 = sp + 24#64 := by bv_arith
  have h32 : sp + 24#64 + 8#64 = sp + 32#64 := by bv_arith
  have h40 : sp + 32#64 + 8#64 = sp + 40#64 := by bv_arith
  have h48 : sp + 40#64 + 8#64 = sp + 48#64 := by bv_arith
  have h56 : sp + 48#64 + 8#64 = sp + 56#64 := by bv_arith
  have h64 : sp + 56#64 + 8#64 = sp + 64#64 := by bv_arith
  have h72 : sp + 64#64 + 8#64 = sp + 72#64 := by bv_arith
  simp only [h16, h24, h32, h40, h48, h56, h64, h72, sepConj_assoc]
  apply sepConj_mono_right
  iterate 8
    apply sepConj_mono (pointsTo64_entails_memRegion _ _)
  exact Entails.refl _

theorem encodeVecVecU8Result_model (values : List (List UInt8)) :
    encodeVecVecU8Result values =
      ⟨encodeVecVecU8 values,
        headerLength ⟨true, nestedListPayloadLength values⟩ + nestedListPayloadLength values, 0, 0⟩ := by
  have hl := encodeVecVecU8_length values
  change (encodeVecVecU8 values).length = _ at hl
  simp only [encodeVecVecU8Result, heapByteResult, hl]

/-- Entire nonempty nested encoding continuation from successful output
malloc return through canonical output, result stores, every temporary free,
full 176-byte frame restoration and RET. The output allocation is transferred. -/
theorem nestedVec_encode_write_return_nonempty [RlpTierCHeapPlaced] {J : MallocngIface}
    (hAlloc : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl → AllocatorContract J (tierCAllocatorPlacement mpl)) (γ : GhostName)
    (entry s0 : State) (children : List (List UInt8 × BitVec 64))
    (out data copy tp brkStart : BitVec 64) (b : MallocngBudget)
    (ivs : List (BitVec 64 × Nat)) (hne : children ≠ []) (hb : 24 * children.length < 2^64)
    (hchildren : ∀ child ∈ children,
      child.1.length < 2^64 ∧ byteListPayloadLength child.1 < 2^64)
    (hsize : headerLength ⟨true, nestedListPayloadLength (children.map Prod.fst)⟩ +
      nestedListPayloadLength (children.map Prod.fst) < 2^63)
    (hdata : data ≠ 0#64)
    (hwf : (MallocngFreeableBlock J γ).pureWf copy (24 * children.length)) (hcopy : copy ≠ 0#64)
    (hpc : s0.pc = nestedPl15.base + 248#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hfp : s0.readReg64 .fp = s0.sp + 80#64)
    (hx0 : s0.readReg64 .x0 = data) (hx19 : s0.readReg64 .x19 = out)
    (hx21 : s0.readReg64 .x21 = BitVec.ofNat 64
      (headerLength ⟨true, nestedListPayloadLength (children.map Prod.fst)⟩ +
        nestedListPayloadLength (children.map Prod.fst)))
    (hx23 : s0.readReg64 .x23 = BitVec.ofNat 64 children.length)
    (hx24 : s0.readReg64 .x24 = copy + BitVec.ofNat 64 (24 * children.length))
    (hx25 : s0.readReg64 .x25 = copy)
    (hv : calleeSavedVRegs s0 = calleeSavedVRegs entry)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem) :
    let A := mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
    let size := headerLength ⟨true, nestedListPayloadLength (children.map Prod.fst)⟩ +
      nestedListPayloadLength (children.map Prod.fst)
    let b' := mallocngFreeBudget false (24 * children.length)
      (nestedInputFreeBudget (children.map Prod.fst) b)
    SepWP (nestedPC15.rebase nestedPl15.base (fun _ => none)) (entry.readReg64 .lr) s0
      (nestedEncodeCopiedSaved s0.sp entry copy children.length ∗ memRegion out 40 ∗
        memRegion data size ∗ J.Block γ data size ∗ nestedInputCopied J γ copy children ∗
        J.Block γ copy (24 * children.length) ∗ MallocngEnv J γ A tp brkStart b ivs s0 ∗
        stackFrameAt s0.sp mallocngStackBytes)
      (fun sf Q => sf.readReg64 .x0 = 0#64 ∧ sf.sp = s0.sp + 176#64 ∧
        CalleeSavedPreserved entry sf ∧ MallocngProcPreserved s0 sf ∧
        (Q ⊢ memRegion s0.sp 176 ∗
          pointsToBytes out ((heapRecord data.toNat size
            (encodeVecVecU8Result (children.map Prod.fst))).map UInt8.toBitVec) ∗
          pointsToBytes data ((encodeVecVecU8 (children.map Prod.fst)).map UInt8.toBitVec) ∗
          J.Block γ data size ∗ MallocngPostEnv J γ A tp brkStart b' ivs s0 sf ∗
          stackFrameAt s0.sp mallocngStackBytes)) := by
  dsimp only
  let size := headerLength ⟨true, nestedListPayloadLength (children.map Prod.fst)⟩ +
    nestedListPayloadLength (children.map Prod.fst)
  have hwrite := nestedVec_encode_write s0 children data copy out hb hdata hchildren (by omega)
    hpc hrun hsp hfp hx0 hx19 hx21 hx23 hx24 hx25 hcl
  dsimp only at hwrite
  apply MultiPlacedLib.seq_codeLoaded (mid := nestedPl15.base + 1068#64) hcl
  refine SepWP.bind_sepPost hwrite
    (F := memRegion s0.sp 8 ∗ ((s0.sp + 24#64) ↦₆₄ BitVec.ofNat 64 children.length) ∗
      ((s0.sp + 32#64) ↦₆₄ copy) ∗ ((s0.sp + 40#64) ↦₆₄ BitVec.ofNat 64 children.length) ∗
      nestedEncodeSaveSlots s0.sp entry ∗ memRegion out 40 ∗
      nestedInputCopyTokens J γ copy children ∗ J.Block γ data size ∗
      J.Block γ copy (24 * children.length) ∗ MallocngEnv J γ
        (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl)))
        tp brkStart b ivs s0 ∗ stackFrameAt s0.sp mallocngStackBytes) ?_ ?_
  · rw [nestedInputCopied_length]
    unfold nestedEncodeCopiedSaved
    rw [memRegion_split s0.sp 8 16 (by decide), memRegion_split (s0.sp + 8#64) 8 8 (by decide),
      memRegion_split (s0.sp + 48#64) 24 8 (by decide)]
    have h16 : s0.sp + 8#64 + 8#64 = s0.sp + 16#64 := by bv_arith
    have h72 : s0.sp + 48#64 + 24#64 = s0.sp + 72#64 := by bv_arith
    rw [h16, h72]
    sep_entail
  · intro sm hpcm hrunm hm
    rcases hm with ⟨hvm, h21m, hstablem⟩
    have hspm : sm.sp = s0.sp := hstablem.1
    have hprocm : MallocngProcPreserved s0 sm := hstablem.2.2.2.2.2
    have hvecm : calleeSavedVRegs sm = calleeSavedVRegs entry := hstablem.2.2.2.2.1.trans hv
    apply SepWP.done hpcm hrunm
    intro hclm
    have hfinish := nestedVec_encode_finish_nonempty hAlloc γ entry sm children out data copy tp brkStart
      size b ivs hne hb (fun child hc => (hchildren child hc).1) hsize hwf hcopy
      hpcm hrunm (by simpa only [State.spAligned, hspm] using hsp)
      (by rw [hstablem.2.1, hfp, hspm]) h21m (hstablem.2.2.1.trans hx23) hvecm hclm
    dsimp only at hfinish
    refine SepWP.mono (SepWP.weaken_pre ?_ (heapVecU8_frame hfinish
      (F := memRegion s0.sp 8 ∗ ((s0.sp + 32#64) ↦₆₄ copy) ∗
        ((s0.sp + 40#64) ↦₆₄ BitVec.ofNat 64 children.length) ∗
        ((s0.sp + 64#64) ↦₆₄ BitVec.ofNat 64 size) ∗ memRegion (s0.sp + 72#64) 8 ∗
        J.Block γ data size ∗
        pointsToBytes data ((encodeVecVecU8 (children.map Prod.fst)).map UInt8.toBitVec)))) ?_
    · rw [hspm, nestedInputCopied_length,
        ← heapVecU8_env_prefix J γ _ tp brkStart b ivs s0 sm hprocm hvm.2.2.1]
      sep_entail
    · intro sf Q hpcf hrunf hf
      rcases hf with ⟨R, ⟨h0f, hspf, hcsf, hprocf, hR⟩, hQ⟩
      have hproc : MallocngProcPreserved s0 sf := by unfold MallocngProcPreserved at *; simp_all
      refine ⟨h0f, by simpa only [hspm] using hspf, hcsf, hproc, Entails.trans hQ ?_⟩
      rw [heapVecU8_postEnv_prefix J γ _ tp brkStart
        (mallocngFreeBudget false (24 * children.length)
          (nestedInputFreeBudget (children.map Prod.fst) b)) ivs s0 sm sf hvm.2.1, hspm] at hR
      apply Entails.trans (sepConj_mono_left hR)
      have hrecord : heapRecord data.toNat size (encodeVecVecU8Result (children.map Prod.fst)) =
          heapRecord data.toNat size ⟨[], size, 0, 0⟩ := by
        rw [encodeVecVecU8Result_model]
        rfl
      rw [hrecord]
      refine Entails.trans ?_ (sepConj_mono_left
        (nestedEncode_scratch_forget s0.sp out copy data children.length size))
      sep_entail

end CaseStudies.AlloyRlp.Proofs
