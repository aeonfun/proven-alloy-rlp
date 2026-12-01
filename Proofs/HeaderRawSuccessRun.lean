module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawListAllocate
public import CaseStudies.AlloyRlp.Proofs.HeaderRawBounds

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

def rawSuccessRunPost [RlpRawPlaced] (J : MallocngIface) (γ : GhostName)
    (s0 : State) (input out tp brkStart : BitVec 64) (bytes : List UInt8)
    (spans : List (Nat × Nat)) (consumed : Nat) (b : MallocngBudget)
    (ivs : List (BitVec 64 × Nat)) (sf : State) (Q : SepProp) : Prop :=
  sf.readReg64 .x0 = 0#64 ∧ sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧
  MallocngProcPreserved s0 sf ∧
  ∃ data : BitVec 64, data ≠ 0#64 ∧ 16 ∣ data.toNat ∧
    data.toNat + 16 * spans.length < 2^64 ∧
    (Q ⊢
      inputBytes input bytes ∗
      pointsToBytes out ((rawRecord data.toNat spans.length
        {kind := 1, length := spans.length, spans, consumed}).map UInt8.toBitVec) ∗
      (J.Block γ data (16 * spans.length) ∗ rawSpanDescriptors data spans) ∗
      memRegion (s0.sp - 656#64) 656 ∗
      MallocngPostEnv J γ (rawAllocatorAddrs rawMpl) tp brkStart b ivs s0 sf ∗
      stackFrameAt (s0.sp - 656#64) mallocngStackBytes)

arm64_proof_prelude
set_option maxHeartbeats 12000000
set_option Elab.async false

/-- From the actual wrapper entry through every nonempty successful shallow
list path, both real allocations, conversion, temporary free and RET. The
borrowed input and ignored suffix are retained. Exact reachable-call OOM is
an intermediate obligation for final reviewed resource discharge. -/
theorem raw_list_success_execute [RlpRawPlaced] {J : MallocngIface}
    (hAlloc : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl → AllocatorContract J (rawAllocatorHeapPlacement mpl)) (γ : GhostName)
    (s0 : State) (input out tp brkStart : BitVec 64) (bytes : List UInt8)
    (header : Header) (off : Nat) (spans : List (Nat × Nat))
    (b : MallocngBudget) (ivs : List (BitVec 64 × Nat))
    (ho : decodeHeader bytes = .ok (header, off)) (hl : header.list = true)
    (hn : 0 < header.payloadLength)
    (hs : rawItemSpans header.payloadLength off ((bytes.drop off).take header.payloadLength) = .ok spans)
    (hreq : 16 * spans.length ≤ MallocngMaxAllocSize) (hb : bytes.length < 2^64)
    (hx0 : s0.readReg64 .x0 = input) (hx1 : s0.readReg64 .x1 = BitVec.ofNat 64 bytes.length)
    (hx2 : s0.readReg64 .x2 = out)
    (hpc : s0.pc = rawPl16.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl s0.mem) :
    SepWP (rawPC16.rebase rawPl16.base (fun _ => none)) (s0.readReg64 .lr) s0
      ((inputBytes input bytes ∗ memRegion (s0.sp - 656#64) 656) ∗
        memRegion out 56 ∗
        MallocngEnv J γ (rawAllocatorAddrs rawMpl) tp brkStart b ivs s0 ∗
        stackFrameAt (s0.sp - 656#64) mallocngStackBytes)
      (rawSuccessRunPost J γ s0 input out tp brkStart bytes spans (off + header.payloadLength)
        (mallocngFreeBudget false (16 * spans.length)
          (mallocngAllocBudget true (16 * spans.length)
            (mallocngAllocBudget true (16 * spans.length) b))) ivs)
      (fun sf => ⌜RawMallocSnapshot J (16 * spans.length)
        (mallocngAllocBudget true (16 * spans.length) b) ivs s0 sf⌝) := by
  have hbound := decodeHeader_bounds bytes header off ho
  have hpay : ((bytes.drop off).take header.payloadLength).length = header.payloadLength := by
    simp only [List.length_take, List.length_drop]; omega
  have hne : spans ≠ [] := by
    have hshape := (spans_shape header.payloadLength off ((bytes.drop off).take header.payloadLength) spans hs).1
    intro he; rw [he] at hshape; simp at hshape; omega
  have hpref := SepWP.lift_noSyscalls
    (prog := rawPC16.rebase rawPl16.base (fun _ => none))
    (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _)
    (raw_list_scan_success s0 bytes header off spans ho hl hn hs hb hx1 hsp hpc hrun)
  have hprefSpatial : SepWP _ _ _ _ (sepPost (fun sf => ProofLib.NonSyscallPreserved s0 sf ∧ _)
      (inputBytes (s0.readReg64 .x0) bytes ∗ memRegion (s0.sp - 656#64) 16 ∗
        rawScanCachePost (s0.sp - 640#64) (s0.readReg64 .x0) 0 spans ∗
        memRegion (s0.sp - 128#64) 32 ∗ rawSavedRegs (s0.sp - 96#64) s0)) :=
    SepWP.mono hpref (fun _ _ _ _ h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩)
  have hpref' := SepWP.mono
    (oom' := fun sf => ⌜RawMallocSnapshot J (16 * spans.length)
      (mallocngAllocBudget true (16 * spans.length) b) ivs s0 sf⌝)
    (heapVecU8_sepPost_with_steps hprefSpatial) (fun _ _ _ _ h => h) (by wp_close_oom_default)
  apply MultiPlacedLib.seq_codeLoaded (mid := rawPl16.base + 900#64) hcl
  refine SepWP.bind_sepPost hpref'
    (F := memRegion out 56 ∗
      MallocngEnv J γ (rawAllocatorAddrs rawMpl) tp brkStart b ivs s0 ∗
      stackFrameAt (s0.sp - 656#64) mallocngStackBytes) (by rw [hx0]; sep_entail) ?_
  intro sm hpcm hrunm ⟨hsteps, hvm, hm, h22m⟩
  apply SepWP.done hpcm hrunm
  intro hclm
  have hspm : sm.sp = s0.sp - 656#64 := hm.1
  have h0m : sm.readReg64 .x0 = input := by unfold rawOuterRegs at hm; simp_all
  have h1m : sm.readReg64 .x1 = BitVec.ofNat 64 bytes.length := by unfold rawOuterRegs at hm; simp_all
  have h2m : sm.readReg64 .x2 = out := by unfold rawOuterRegs at hm; simp_all
  have h19m : sm.readReg64 .x19 = input + BitVec.ofNat 64 off := by unfold rawOuterRegs at hm; simp_all
  have h24m : sm.readReg64 .x24 = BitVec.ofNat 64 header.payloadLength := by unfold rawOuterRegs at hm; simp_all
  have hfpm : sm.readReg64 .x29 = sm.sp + 560#64 := by
    have he := hm.2.1; rw [he, hspm]; bv_arith
  have hconsm : BitVec.ofNat 64 bytes.length - sm.readReg64 .x23 =
      BitVec.ofNat 64 (off + header.payloadLength) := by
    have he : sm.readReg64 .x23 = BitVec.ofNat 64 (bytes.length - (off + header.payloadLength)) := by
      unfold rawOuterRegs at hm; simp_all
    rw [he]; bv_arith
  have hvr : calleeSavedVRegs sm = calleeSavedVRegs s0 := by unfold rawOuterRegs at hm; simp_all
  have hprocm : MallocngProcPreserved s0 sm := by
    simp only [rawOuterRegs, MallocngProcPreserved] at hm ⊢; simp_all
  have hspal : sm.spAligned = true := by
    unfold State.spAligned at *; rw [hspm]; bv_bits
  have hfinish := raw_list_allocate hAlloc γ s0 sm input out tp brkStart bytes off header.payloadLength spans
    (off + header.payloadLength) b ivs hne hreq hs hbound hn hb h0m h1m h2m h19m h22m h24m hfpm hconsm
    hvr hpcm hrunm hspal hclm
  refine SepWP.weaken_pre ?_ (SepWP.mono hfinish ?_ ?_)
  · rw [hspm, ← heapVecU8_env_prefix J γ (rawAllocatorAddrs rawMpl) tp brkStart b ivs s0 sm hprocm hvm.2.2.1]
    rw [hx0]
    sep_entail
  · intro sf Q _ _ ⟨T, ⟨hret, hspf, hcsf, hprocf, data, hdata, halign, hdataBound, hT⟩, hQ⟩
    refine ⟨hret, ?_, hcsf, ?_, data, hdata, halign, hdataBound, ?_⟩
    · rw [hspf, hspm]; bv_arith
    · unfold MallocngProcPreserved at *; simp_all
    · refine Entails.trans hQ (Entails.trans (sepConj_mono_left hT) ?_)
      rw [hspm, heapVecU8_postEnv_prefix J γ (rawAllocatorAddrs rawMpl) tp brkStart
        (mallocngFreeBudget false (16 * spans.length)
          (mallocngAllocBudget true (16 * spans.length) (mallocngAllocBudget true (16 * spans.length) b)))
        ivs s0 sm sf hvm.2.1]
      sep_entail
  · intro sf R hst hoom
    rw [satisfies_pure_sepConj] at hoom ⊢
    exact ⟨rawMallocSnapshot_prefix hsteps (heap_noOrphan_of_perm ivs hvm.2.1) hoom.1, hoom.2⟩

end CaseStudies.AlloyRlp.Proofs.Raw
