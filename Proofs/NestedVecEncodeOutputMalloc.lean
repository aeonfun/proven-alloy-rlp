module

public import CaseStudies.AlloyRlp.Proofs.NestedVecEncodeWriteReturn
public import VerifiedLibraries.Mallocng.Proofs.Internal

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Actual output stock malloc followed by the complete nonempty nested
encoder continuation. The precise terminal allocator outcome is retained;
no allocation success is assumed. Only the output allocation survives RET. -/
theorem nestedVec_encode_output_malloc_return_nonempty [RlpTierCHeapPlaced] {J : MallocngIface}
    (hAlloc : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl → AllocatorContract J (tierCAllocatorPlacement mpl)) (γ : GhostName)
    (entry s0 : State) (children : List (List UInt8 × BitVec 64))
    (out copy tp brkStart : BitVec 64) (b : MallocngBudget)
    (ivs : List (BitVec 64 × Nat)) (hne : children ≠ []) (hb : 24 * children.length < 2^64)
    (hchildren : ∀ child ∈ children,
      child.1.length < 2^64 ∧ byteListPayloadLength child.1 < 2^64)
    (hsize : headerLength ⟨true, nestedListPayloadLength (children.map Prod.fst)⟩ +
      nestedListPayloadLength (children.map Prod.fst) < 2^63)
    (hmax : headerLength ⟨true, nestedListPayloadLength (children.map Prod.fst)⟩ +
      nestedListPayloadLength (children.map Prod.fst) ≤ MallocngMaxAllocSize)
    (hwf : (MallocngFreeableBlock J γ).pureWf copy (24 * children.length)) (hcopy : copy ≠ 0#64)
    (hpc : s0.pc = nestedMpl.base 22) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hfp : s0.readReg64 .fp = s0.sp + 80#64)
    (hx0 : s0.readReg64 .x0 = BitVec.ofNat 64
      (headerLength ⟨true, nestedListPayloadLength (children.map Prod.fst)⟩ +
        nestedListPayloadLength (children.map Prod.fst)))
    (hx19 : s0.readReg64 .x19 = out)
    (hx21 : s0.readReg64 .x21 = BitVec.ofNat 64
      (headerLength ⟨true, nestedListPayloadLength (children.map Prod.fst)⟩ +
        nestedListPayloadLength (children.map Prod.fst)))
    (hx23 : s0.readReg64 .x23 = BitVec.ofNat 64 children.length)
    (hx24 : s0.readReg64 .x24 = copy + BitVec.ofNat 64 (24 * children.length))
    (hx25 : s0.readReg64 .x25 = copy)
    (hlr : s0.readReg64 .lr = nestedPl15.base + 248#64)
    (hv : calleeSavedVRegs s0 = calleeSavedVRegs entry)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem) :
    let A := mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
    let size := headerLength ⟨true, nestedListPayloadLength (children.map Prod.fst)⟩ +
      nestedListPayloadLength (children.map Prod.fst)
    let b' := mallocngFreeBudget false (24 * children.length)
      (nestedInputFreeBudget (children.map Prod.fst) (mallocngAllocBudget true size b))
    SepWP (nestedPC15.rebase nestedPl15.base (fun _ => none)) (entry.readReg64 .lr) s0
      ((MallocngEnv J γ A tp brkStart b ivs s0 ∗ stackFrameAt s0.sp mallocngStackBytes) ∗
        nestedEncodeCopiedSaved s0.sp entry copy children.length ∗ memRegion out 40 ∗
        nestedInputCopied J γ copy children ∗ J.Block γ copy (24 * children.length))
      (fun sf Q => sf.readReg64 .x0 = 0#64 ∧ sf.sp = s0.sp + 176#64 ∧
        CalleeSavedPreserved entry sf ∧ MallocngProcPreserved s0 sf ∧
        ∃ data : BitVec 64, data ≠ 0#64 ∧ 16 ∣ data.toNat ∧ data.toNat + size < 2^64 ∧
          (Q ⊢ memRegion s0.sp 176 ∗
            pointsToBytes out ((heapRecord data.toNat size
              (encodeVecVecU8Result (children.map Prod.fst))).map UInt8.toBitVec) ∗
            pointsToBytes data ((encodeVecVecU8 (children.map Prod.fst)).map UInt8.toBitVec) ∗
            J.Block γ data size ∗ MallocngPostEnv J γ A tp brkStart b' ivs s0 sf ∗
            stackFrameAt s0.sp mallocngStackBytes))
      (fun sf => ⌜MallocngOomCond Syscall.standard size b.peakCount s0 sf⌝) := by
  dsimp only
  let size := headerLength ⟨true, nestedListPayloadLength (children.map Prod.fst)⟩ +
    nestedListPayloadLength (children.map Prod.fst)
  have hreq : (BitVec.ofNat 64 size).toNat = size := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by dsimp [size]; omega)]
  have hcall := tierCAllocator_malloc_call
    (nestedPC15.rebase nestedPl15.base (fun _ => none))
    (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _) rfl
    hAlloc γ (BitVec.ofNat 64 size) tp brkStart b ivs s0
    (by simpa only [hreq] using hmax) hpc hrun hsp hx0 hcl
  dsimp only at hcall
  rw [hreq, hlr] at hcall
  apply MultiPlacedLib.seq_codeLoaded (mid := nestedPl15.base + 248#64) hcl
  refine heapVecU8_seq_frame hcall ?_
  intro sm Q hpcm hrunm hm
  rcases hm with ⟨hspm, hcsm, _, hQ⟩
  apply SepWP.weaken_pre (sepConj_mono_left hQ)
  simp only [sepConj_assoc]
  apply SepWP.pure_elim
  rintro ⟨hdata, hdalign, hdwrap, haccount⟩
  wp_conv_pre =>
    unfold MallocngPostEnv
    simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  apply SepWP.exists_elim
  intro ivsm
  apply SepWP.weaken_pre (P' :=
    ⌜MallocngNoOrphanMappings ivs ivsm s0.mem sm.mem⌝ ∗
      (J.Block γ (sm.readReg64 .x0) size ∗ memRegion (sm.readReg64 .x0) size ∗
        MallocngEnv J γ (mallocngAddrsOfPlacement
          (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))) tp brkStart
          (mallocngAllocBudget true size b) ivsm sm ∗ stackFrameAt s0.sp mallocngStackBytes ∗
        nestedEncodeCopiedSaved s0.sp entry copy children.length ∗ memRegion out 40 ∗
        nestedInputCopied J γ copy children ∗ J.Block γ copy (24 * children.length))) (by sep_entail)
  apply SepWP.pure_elim
  intro hno
  apply SepWP.done hpcm hrunm
  intro hclm
  have hprocm : MallocngProcPreserved s0 sm := haccount.1
  have hfpm : sm.readReg64 .fp = sm.sp + 80#64 := by unfold CalleeSavedPreserved at hcsm; simp_all
  have hvm : calleeSavedVRegs sm = calleeSavedVRegs entry := by
    unfold CalleeSavedPreserved at hcsm; simp_all
  have htail := nestedVec_encode_write_return_nonempty hAlloc γ entry sm children out (sm.readReg64 .x0)
    copy tp brkStart (mallocngAllocBudget true size b) ivsm hne hb hchildren hsize hdata hwf hcopy
    hpcm hrunm (by simpa only [State.spAligned, hspm] using hsp) hfpm rfl
    (hcsm.1.trans hx19) (hcsm.2.2.1.trans hx21)
    (by unfold CalleeSavedPreserved at hcsm; simp_all)
    (by unfold CalleeSavedPreserved at hcsm; simp_all)
    (by unfold CalleeSavedPreserved at hcsm; simp_all) hvm hclm
  dsimp only at htail
  refine SepWP.mono (SepWP.weaken_pre ?_ htail) ?_ (by wp_close_oom_default)
  · rw [hspm]; sep_entail
  · intro sf R hpcf hrunf hf
    rcases hf with ⟨h0f, hspf, hcsf, hprocf, hR⟩
    have hproc : MallocngProcPreserved s0 sf := by unfold MallocngProcPreserved at *; simp_all
    refine ⟨h0f, by simpa only [hspm] using hspf, hcsf, hproc,
      sm.readReg64 .x0, hdata, hdalign, hdwrap, Entails.trans hR ?_⟩
    rw [hspm]
    have henv := heapVecU8_postEnv_trans J γ
      (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl)))
      tp brkStart (mallocngFreeBudget false (24 * children.length)
        (nestedInputFreeBudget (children.map Prod.fst) (mallocngAllocBudget true size b)))
      ivs ivsm s0 sm sf hno
    exact sepConj_mono_right (sepConj_mono_right (sepConj_mono_right
      (sepConj_mono_right (sepConj_mono_left henv))))

end CaseStudies.AlloyRlp.Proofs
