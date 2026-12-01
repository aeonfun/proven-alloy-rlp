module

public import CaseStudies.AlloyRlp.Proofs.NestedVecEncodeHelper

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Exact wrapper prefix to the helper, then an actual stock malloc OOM
inside that helper. No possible outcome is added to the reviewed contract. -/
def NestedEncodeOom [RlpTierCHeapPlaced] (values : List (List UInt8))
    (b : MallocngBudget) (s0 sf : State) : Prop :=
  ∃ sh, Steps (nestedPC15.rebase nestedPl15.base (fun _ => none)) s0 sh ∧
    sh.pc = nestedPl9.base ∧ sh.status = .Running ∧
    ProofLib.NonSyscallPreserved s0 sh ∧ NestedEncodeHelperOom values b sh sf

theorem nestedEncode_full_scratch (sp : BitVec 64) :
    stackFrameAt sp 1296 = memRegion (sp - 176#64) 176 ∗
      memRegion (sp - 272#64) 96 ∗ stackFrameAt (sp - 272#64) mallocngStackBytes := by
  rw [show (1296 : Nat) = 176 + 1120 by decide, stackFrameAt_split sp 176 1120,
    show (1120 : Nat) = 96 + 1024 by decide, stackFrameAt_split (sp - 176#64) 96 1024,
    stackFrameAt_eq_memRegion sp 176 (by decide),
    stackFrameAt_eq_memRegion (sp - 176#64) 96 (by decide)]
  have ha : sp - 176#64 - 96#64 = sp - 272#64 := by bv_arith
  rw [ha]

/-- Actual nonempty nested encoder from original entry through owned-copy
helper, output allocation, all canonical writes, result, temporary cleanup,
full 176-byte wrapper plus 96-byte helper frames, and RET. -/
theorem nestedVec_encode_allocated_nonempty [RlpTierCHeapPlaced] {J : MallocngIface}
    (hAlloc : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl → AllocatorContract J (tierCAllocatorPlacement mpl)) (γ : GhostName)
    (s0 : State) (children : List (List UInt8 × BitVec 64))
    (borrowed out tp brkStart : BitVec 64) (b : MallocngBudget)
    (ivs : List (BitVec 64 × Nat))
    (hne : children ≠ []) (hb : 24 * children.length < 2^63)
    (hmax : 24 * children.length ≤ MallocngMaxAllocSize)
    (hchildren : ∀ child ∈ children, child.1.length < 2^63 ∧
      child.1.length ≤ MallocngMaxAllocSize ∧ byteListPayloadLength child.1 < 2^64)
    (hsize : headerLength ⟨true, nestedListPayloadLength (children.map Prod.fst)⟩ +
      nestedListPayloadLength (children.map Prod.fst) < 2^63)
    (homax : headerLength ⟨true, nestedListPayloadLength (children.map Prod.fst)⟩ +
      nestedListPayloadLength (children.map Prod.fst) ≤ MallocngMaxAllocSize)
    (hpc : s0.pc = nestedPl15.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hx0 : s0.readReg64 .x0 = borrowed)
    (hx1 : s0.readReg64 .x1 = BitVec.ofNat 64 children.length)
    (hx2 : s0.readReg64 .x2 = out)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem) :
    let A := mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
    let size := headerLength ⟨true, nestedListPayloadLength (children.map Prod.fst)⟩ +
      nestedListPayloadLength (children.map Prod.fst)
    let b' := mallocngFreeBudget false (24 * children.length)
      (nestedInputFreeBudget (children.map Prod.fst)
        (mallocngAllocBudget true size
          (nestedInputBudget (children.map Prod.fst) (mallocngAllocBudget true (24 * children.length) b))))
    SepWP (nestedPC15.rebase nestedPl15.base (fun _ => none)) (s0.readReg64 .lr) s0
      (stackFrameAt s0.sp 1296 ∗ nestedInputBorrowed borrowed children ∗
        MallocngEnv J γ A tp brkStart b ivs s0 ∗ memRegion out 40)
      (fun sf Q => sf.readReg64 .x0 = 0#64 ∧ sf.sp = s0.sp ∧
        CalleeSavedPreserved s0 sf ∧ MallocngProcPreserved s0 sf ∧
        ∃ data : BitVec 64, data ≠ 0#64 ∧ 16 ∣ data.toNat ∧ data.toNat + size < 2^64 ∧
          (Q ⊢ nestedInputBorrowed borrowed children ∗ stackFrameAt s0.sp 1296 ∗
            pointsToBytes out ((heapRecord data.toNat size
              (encodeVecVecU8Result (children.map Prod.fst))).map UInt8.toBitVec) ∗
            pointsToBytes data ((encodeVecVecU8 (children.map Prod.fst)).map UInt8.toBitVec) ∗
            J.Block γ data size ∗ MallocngPostEnv J γ A tp brkStart b' ivs s0 sf))
      (fun sf => ⌜NestedEncodeOom (children.map Prod.fst) b s0 sf⌝) := by
  dsimp only
  have hpref := SepWP.lift_noSyscalls
    (prog := nestedPC15.rebase nestedPl15.base (fun _ => none))
    (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _)
    (pure_nestedVec_encode_enter s0 borrowed out children.length hpc hrun hsp hx0 hx1 hx2)
  have hpref' : SepWP _ _ _ _
      (sepPost (fun sm => Steps (nestedPC15.rebase nestedPl15.base (fun _ => none)) s0 sm ∧
        ProofLib.NonSyscallPreserved s0 sm ∧
        sm.sp = s0.sp - 176#64 ∧ sm.readReg64 .fp = s0.sp - 96#64 ∧
        sm.readReg64 .lr = nestedPl15.base + 52#64 ∧
        sm.readReg64 .x0 = s0.sp - 152#64 ∧ sm.readReg64 .x1 = borrowed ∧
        sm.readReg64 .x2 = BitVec.ofNat 64 children.length ∧ sm.readReg64 .x19 = out ∧
        heapU64FinishStable s0 sm)
        (nestedEncodeSaved (s0.sp - 176#64) s0))
      (fun sf => ⌜NestedEncodeOom (children.map Prod.fst) b s0 sf⌝) :=
    SepWP.mono (heapVecU8_with_steps hpref)
      (fun _ _ _ _ hp => ⟨⟨hp.1, hp.2.1, hp.2.2.1⟩, hp.2.2.2⟩) (by wp_close_oom_default)
  apply MultiPlacedLib.seq_codeLoaded (mid := nestedPl9.base) hcl
  refine SepWP.bind_sepPost hpref'
    (F := memRegion (s0.sp - 272#64) 96 ∗ stackFrameAt (s0.sp - 272#64) mallocngStackBytes ∗
      nestedInputBorrowed borrowed children ∗
      MallocngEnv J γ (mallocngAddrsOfPlacement
        (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))) tp brkStart b ivs s0 ∗ memRegion out 40) ?_ ?_
  · rw [nestedEncode_full_scratch]
    sep_entail
  · intro sm hpcm hrunm hm
    rcases hm with ⟨hsteps, hvm, hspm, hfpm, hlrm, h0m, h1m, h2m, h19m, hstablem⟩
    have hprocm : MallocngProcPreserved s0 sm := hstablem.2.2.2.2.2.2.2.2
    apply SepWP.done hpcm hrunm
    intro hclm
    have hspal : sm.spAligned = true := by
      have hs := hsp
      simp only [State.spAligned, beq_iff_eq] at hs ⊢
      rw [hspm]
      bv_arith
    have htail := nestedVec_encode_helper_return_nonempty hAlloc γ s0 sm children borrowed out tp brkStart b ivs
      hne hb hmax hchildren hsize homax hpcm hrunm hspal
      (by rw [h0m, hspm]; bv_arith) h1m h2m hlrm (by rw [hfpm, hspm]; bv_arith)
      h19m hstablem.2.2.2.2.2.2.2.1 hclm
    dsimp only at htail
    refine SepWP.mono (SepWP.weaken_pre ?_ htail) ?_ ?_
    · rw [hspm, ← heapVecU8_env_prefix J γ _ tp brkStart b ivs s0 sm hprocm hvm.2.2.1]
      have ha : s0.sp - 176#64 - 96#64 = s0.sp - 272#64 := by bv_arith
      have hb : s0.sp - 176#64 + 24#64 = s0.sp - 152#64 := by bv_arith
      have hc : s0.sp - 176#64 + 48#64 = s0.sp - 128#64 := by bv_arith
      rw [nestedEncodeSaved_slots, memRegion_split (s0.sp - 176#64) 24 56 (by decide),
        memRegion_split (s0.sp - 176#64 + 24#64) 24 32 (by decide), ha, hb]
      have hd : s0.sp - 152#64 + 24#64 = s0.sp - 128#64 := by bv_arith
      rw [hd, hc]
      sep_entail
    · intro sf Q hpcf hrunf hf
      rcases hf with ⟨h0f, hspf, hcsf, hprocf, data, hdata, hdalign, hdwrap, hQ⟩
      have hproc : MallocngProcPreserved s0 sf := by
        unfold MallocngProcPreserved at *
        simp_all
      refine ⟨h0f, by rw [hspf, hspm]; bv_arith, hcsf, hproc,
        data, hdata, hdalign, hdwrap, Entails.trans hQ ?_⟩
      rw [heapVecU8_postEnv_prefix J γ _ tp brkStart
        (mallocngFreeBudget false (24 * children.length)
          (nestedInputFreeBudget (children.map Prod.fst)
            (mallocngAllocBudget true
              (headerLength ⟨true, nestedListPayloadLength (children.map Prod.fst)⟩ +
                nestedListPayloadLength (children.map Prod.fst))
              (nestedInputBudget (children.map Prod.fst) (mallocngAllocBudget true (24 * children.length) b)))))
        ivs s0 sm sf hvm.2.1, hspm, nestedEncode_full_scratch]
      have ha : s0.sp - 176#64 - 96#64 = s0.sp - 272#64 := by bv_arith
      rw [ha]
      sep_entail
    · intro sf R hs ho
      simp only [satisfies_pure_sepConj] at ho ⊢
      exact ⟨⟨sm, hsteps, hpcm, hrunm, hvm, ho.1⟩, ho.2⟩

end CaseStudies.AlloyRlp.Proofs
