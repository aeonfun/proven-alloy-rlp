module

public import CaseStudies.AlloyRlp.Proofs.NestedVecInputModel
public import CaseStudies.AlloyRlp.Proofs.NestedVecEncodeFundedCopiedReturn
public import CaseStudies.AlloyRlp.Proofs.NestedVecInputFundedComplete
public import CaseStudies.AlloyRlp.Proofs.NestedVecLengthHelper

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Complete funded cross-block helper and output encoder, with all temporary frees/return. -/
theorem nestedVec_encode_funded_helper_return_nonempty [RlpTierCHeapPlaced]
    (hAlloc : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl → AllocatorContract mallocngIface (tierCAllocatorPlacement mpl))
    (h : HeapContext) (n : TierCFundingProfile) (sInit : State) (γ : GhostName)
    (entry s0 : State) (children : List (List UInt8 × BitVec 64))
    (borrowed out tp brkStart : BitVec 64) (b : MallocngBudget)
    (ivs : List (BitVec 64 × Nat))
    (hne : children ≠ []) (hb : 24 * children.length < 2^63)
    (hreq : 24 * children.length ≤ tierCFundingMaxRequest n)
    (hchildren : ∀ child ∈ children, child.1.length < 2^63 ∧
      child.1.length ≤ tierCFundingMaxRequest n ∧ byteListPayloadLength child.1 < 2^64)
    (hsize : headerLength ⟨true, nestedListPayloadLength (children.map Prod.fst)⟩ +
      nestedListPayloadLength (children.map Prod.fst) < 2^63)
    (horeq : headerLength ⟨true, nestedListPayloadLength (children.map Prod.fst)⟩ +
      nestedListPayloadLength (children.map Prod.fst) ≤ tierCFundingMaxRequest n)
    (hpc : s0.pc = nestedPl9.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hx0 : s0.readReg64 .x0 = s0.sp + 24#64)
    (hx1 : s0.readReg64 .x1 = borrowed)
    (hx2 : s0.readReg64 .x2 = BitVec.ofNat 64 children.length)
    (hlr : s0.readReg64 .lr = nestedPl15.base + 52#64)
    (hfp : s0.readReg64 .fp = s0.sp + 80#64)
    (hx19 : s0.readReg64 .x19 = out)
    (hv : calleeSavedVRegs s0 = calleeSavedVRegs entry)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem)
    (hf : TierCFundingResourcesFit h n sInit)
    (hcost : (nestedInputBudget (children.map Prod.fst)
      (mallocngAllocBudget true (24 * children.length) b)).peakCost ≤ tierCFundingPeakCost h n)
    (hcount : (nestedInputBudget (children.map Prod.fst)
      (mallocngAllocBudget true (24 * children.length) b)).peakCount ≤ tierCFundingPeakCount h n)
    (hconserve : physPlusRw s0 = physPlusRw sInit)
    (hcover : HeapRwCover sInit.mem s0.mem ivs)
    (hmapped : ∀ a, (s0.mem.perm a).mapped = true → MallocngInIntervals (h.staticIvs ++ ivs) a) :
    let A := mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
    let size := headerLength ⟨true, nestedListPayloadLength (children.map Prod.fst)⟩ +
      nestedListPayloadLength (children.map Prod.fst)
    let b' := mallocngFreeBudget false (24 * children.length)
      (nestedInputFreeBudget (children.map Prod.fst)
        (mallocngAllocBudget true size
          (nestedInputBudget (children.map Prod.fst) (mallocngAllocBudget true (24 * children.length) b))))
    SepWP (nestedPC15.rebase nestedPl15.base (fun _ => none)) (entry.readReg64 .lr) s0
      ((memRegion (s0.sp - 96#64) 96 ∗ nestedInputBorrowed borrowed children ∗
        memRegion (s0.sp + 24#64) 24 ∗ MallocngEnv mallocngIface γ A tp brkStart b ivs s0 ∗
        stackFrameAt (s0.sp - 96#64) mallocngStackBytes) ∗
        memRegion s0.sp 24 ∗ memRegion (s0.sp + 48#64) 32 ∗
        nestedEncodeSaveSlots s0.sp entry ∗ memRegion out 40)
      (fun sf Q => sf.readReg64 .x0 = 0#64 ∧
        sf.sp = s0.sp + 176#64 ∧ CalleeSavedPreserved entry sf ∧ MallocngProcPreserved s0 sf ∧
        ∃ data : BitVec 64, data ≠ 0#64 ∧ 16 ∣ data.toNat ∧ data.toNat + size < 2^64 ∧
          (Q ⊢ nestedInputBorrowed borrowed children ∗ memRegion s0.sp 176 ∗
            memRegion (s0.sp - 96#64) 96 ∗
            pointsToBytes out ((heapRecord data.toNat size
              (encodeVecVecU8Result (children.map Prod.fst))).map UInt8.toBitVec) ∗
            pointsToBytes data ((encodeVecVecU8 (children.map Prod.fst)).map UInt8.toBitVec) ∗
            mallocngIface.Block γ data size ∗ MallocngPostEnv mallocngIface γ A tp brkStart b' ivs s0 sf ∗
            stackFrameAt (s0.sp - 96#64) mallocngStackBytes))
      (fun _ => ⌜False⌝) := by
  dsimp only
  have hcall := nestedInput_funded_complete_nonempty h n sInit γ s0 children (s0.sp + 24#64)
    borrowed tp brkStart b ivs hne hb hreq
    (fun child hc => ⟨(hchildren child hc).1, (hchildren child hc).2.1⟩)
    hpc hrun hsp hx0 hx1 hx2 hcl hf hcost hcount hconserve hcover hmapped
  dsimp only at hcall
  rw [hlr] at hcall
  have hcall' : SepWP (nestedPC15.rebase nestedPl15.base (fun _ => none)) _ _ _ _ _ :=
    MultiPlacedLib.sepWP_of_other_block (j := 9) (by decide) hcl hcall
  apply MultiPlacedLib.seq_codeLoaded (mid := nestedPl15.base + 52#64) hcl
  refine heapVecU8_seq_frame hcall' ?_
  intro sm Q hpcm hrunm hm
  rcases hm with ⟨hspm, hcsm, hprocm, hconm, ivsm, hcovm, hmapm, hno, data, copies, hdata, halign, hwrap, hcopies, hQ⟩
  have hlen : copies.length = children.length := by
    have he := congrArg List.length hcopies
    simpa only [List.length_map] using he
  have hcopiesne : copies ≠ [] := by
    intro he
    have hp := List.length_pos_iff.mpr hne
    simp only [he, List.length_nil] at hlen
    omega
  have hcopymem : ∀ child ∈ copies, child.1 ∈ children.map Prod.fst := by
    intro child hc
    rw [← hcopies]
    exact List.mem_map.mpr ⟨child, hc, rfl⟩
  have hnum : ∀ child ∈ copies,
      child.1.length < 2^64 ∧ byteListPayloadLength child.1 < 2^64 := by
    intro child hc
    obtain ⟨orig, ho, he⟩ := List.mem_map.mp (hcopymem child hc)
    have hn := hchildren orig ho
    rw [he] at hn
    exact ⟨by omega, hn.2.2⟩
  have hfpm : sm.readReg64 .fp = sm.sp + 80#64 := by
    unfold CalleeSavedPreserved at hcsm
    simp_all
  have h19m : sm.readReg64 .x19 = out := hcsm.1.trans hx19
  have hvecm : calleeSavedVRegs sm = calleeSavedVRegs entry := by
    unfold CalleeSavedPreserved at hcsm
    simp_all
  apply SepWP.weaken_pre (sepConj_mono_left hQ)
  refine SepWP.weaken_pre (P' :=
    ⌜MallocngNoOrphanMappings ivs ivsm s0.mem sm.mem⌝ ∗
      (nestedEncodeCopiedSaved s0.sp entry data copies.length ∗ nestedInputCopied mallocngIface γ data copies ∗
        mallocngIface.Block γ data (24 * copies.length) ∗
        MallocngEnv mallocngIface γ (mallocngAddrsOfPlacement
          (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))) tp brkStart
          (nestedInputBudget (children.map Prod.fst) (mallocngAllocBudget true (24 * children.length) b))
          ivsm sm ∗ stackFrameAt s0.sp mallocngStackBytes ∗
        nestedInputBorrowed borrowed children ∗ memRegion (s0.sp - 1120#64) 96 ∗ memRegion out 40)) ?_ ?_
  · apply Entails.pure_right hno
    rw [nestedEncodeCopiedSaved, hlen]
    have ha : s0.sp + 24#64 + 8#64 = s0.sp + 32#64 := by bv_arith
    have hb : s0.sp + 24#64 + 16#64 = s0.sp + 40#64 := by bv_arith
    rw [ha, hb]
    apply Entails.trans (Q :=
      (memRegion (s0.sp - 96#64) 96 ∗ stackFrameAt (s0.sp - 96#64) mallocngStackBytes) ∗
        (nestedInputBorrowed borrowed children ∗ nestedInputCopied mallocngIface γ data copies ∗
          (s0.sp + 24#64) ↦₆₄ BitVec.ofNat 64 children.length ∗
          (s0.sp + 32#64) ↦₆₄ data ∗ (s0.sp + 40#64) ↦₆₄ BitVec.ofNat 64 children.length ∗
          mallocngIface.Block γ data (24 * children.length) ∗
          MallocngEnv mallocngIface γ (mallocngAddrsOfPlacement
            (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))) tp brkStart
            (nestedInputBudget (children.map Prod.fst) (mallocngAllocBudget true (24 * children.length) b))
            ivsm sm ∗ memRegion s0.sp 24 ∗ memRegion (s0.sp + 48#64) 32 ∗
        nestedEncodeSaveSlots s0.sp entry ∗ memRegion out 40)) (by sep_entail)
    rw [nestedLength_helper_scratch]
    sep_entail
  apply SepWP.pure_elim
  intro hno
  apply SepWP.done hpcm hrunm
  intro hclm
  have htail := nestedVec_encode_funded_copied_return_nonempty hAlloc h n sInit γ entry sm copies out data tp brkStart
    (nestedInputBudget (children.map Prod.fst) (mallocngAllocBudget true (24 * children.length) b))
    ivsm hcopiesne (by omega) hnum
    (by simpa only [hcopies] using hsize) (by simpa only [hcopies] using horeq)
    (by simp only [MallocngFreeableBlock, hdata, ↓reduceIte, hlen]; exact ⟨halign, hwrap⟩)
    hdata hpcm hrunm (by simpa only [State.spAligned, hspm] using hsp) hfpm h19m hvecm hclm hf hcost hcount hconm hcovm hmapm
  dsimp only at htail
  refine SepWP.mono (SepWP.weaken_pre ?_ (heapVecU8_frame htail
    (F := nestedInputBorrowed borrowed children ∗ memRegion (s0.sp - 1120#64) 96))) ?_
    ?_
  · rw [hspm]
    sep_entail
  · intro sf R hpcf hrunf hf
    rcases hf with ⟨_, ⟨h0f, hspf, hcsf, hprocf, output, hout, hoalign, howrap, hR⟩, hframe⟩
    have hproc : MallocngProcPreserved s0 sf := by
      unfold MallocngProcPreserved at *
      simp_all
    refine ⟨h0f, by simpa only [hspm] using hspf, hcsf, hproc,
      output, hout, hoalign, by simpa only [hcopies] using howrap, Entails.trans hframe ?_⟩
    apply Entails.trans (sepConj_mono_left hR)
    have henv := heapVecU8_postEnv_trans mallocngIface γ
      (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl)))
      tp brkStart (mallocngFreeBudget false (24 * copies.length)
        (nestedInputFreeBudget (copies.map Prod.fst)
          (mallocngAllocBudget true
            (headerLength ⟨true, nestedListPayloadLength (copies.map Prod.fst)⟩ +
              nestedListPayloadLength (copies.map Prod.fst))
            (nestedInputBudget (children.map Prod.fst) (mallocngAllocBudget true (24 * children.length) b)))))
      ivs ivsm s0 sm sf hno
    rw [hcopies, hlen] at henv
    rw [hcopies, hlen, hspm]
    apply Entails.trans (Q :=
      (nestedInputBorrowed borrowed children ∗ memRegion s0.sp 176 ∗
        (stackFrameAt s0.sp mallocngStackBytes ∗ memRegion (s0.sp - 1120#64) 96) ∗
        pointsToBytes out ((heapRecord output.toNat
          (headerLength ⟨true, nestedListPayloadLength (children.map Prod.fst)⟩ +
            nestedListPayloadLength (children.map Prod.fst))
          (encodeVecVecU8Result (children.map Prod.fst))).map UInt8.toBitVec) ∗
        pointsToBytes output ((encodeVecVecU8 (children.map Prod.fst)).map UInt8.toBitVec) ∗
        mallocngIface.Block γ output (headerLength ⟨true, nestedListPayloadLength (children.map Prod.fst)⟩ +
          nestedListPayloadLength (children.map Prod.fst))) ∗
        MallocngPostEnv mallocngIface γ (mallocngAddrsOfPlacement
          (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))) tp brkStart
          (mallocngFreeBudget false (24 * children.length)
            (nestedInputFreeBudget (children.map Prod.fst)
              (mallocngAllocBudget true
                (headerLength ⟨true, nestedListPayloadLength (children.map Prod.fst)⟩ +
                  nestedListPayloadLength (children.map Prod.fst))
                (nestedInputBudget (children.map Prod.fst) (mallocngAllocBudget true (24 * children.length) b)))))
          ivsm sm sf) (by sep_entail)
    apply Entails.trans (sepConj_mono_right henv)
    rw [← nestedLength_helper_scratch]
    sep_entail
  · intro sf R hs ho
    exact ho

end CaseStudies.AlloyRlp.Proofs
