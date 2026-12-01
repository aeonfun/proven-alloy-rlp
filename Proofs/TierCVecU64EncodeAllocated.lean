module

public import CaseStudies.AlloyRlp.Proofs.TierCVecU64EncodeInitial
public import CaseStudies.AlloyRlp.Proofs.TierCVecU64EncodeOutputMalloc

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Exact initial-copy OOM or exact later output malloc OOM after an actual
reachable allocation/sizing prefix. This is internal execution evidence,
not an added outcome of the reviewed contract. -/
def WordEncodeOom [RlpTierCHeapPlaced] (values : List (BitVec 64))
    (b : MallocngBudget) (s0 sf : State) : Prop :=
  MallocngOomCond Syscall.standard (8 * values.length) b.peakCount s0 sf ∨
    ∃ sm, Steps (nestedPC14.rebase nestedPl14.base (fun _ => none)) s0 sm ∧
      sm.pc = nestedMpl.base 22 ∧ sm.status = .Running ∧
      MallocngOomCond Syscall.standard
        (headerLength ⟨true, u64PayloadLength values⟩ + u64PayloadLength values)
        (mallocngAllocBudget true (8 * values.length) b).peakCount sm sf

/-- Complete actual nonempty Vec<u64> encoder, from original entry through
both real stock allocations, readonly input copy, both length passes,
canonical header/items, result stores, stock temporary free and RET.
Allocator failure is retained at its exact reachable call; no allocator
success, public input restriction or additional premise is assumed. -/
theorem tierCVecU64_encode_allocated [RlpTierCHeapPlaced] {J : MallocngIface}
    (hAlloc : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl → AllocatorContract J (tierCAllocatorPlacement mpl)) (γ : GhostName)
    (s0 : State) (values : List (BitVec 64)) (input out tp brkStart : BitVec 64)
    (b : MallocngBudget) (ivs : List (BitVec 64 × Nat))
    (hne : values ≠ []) (hb : 8 * values.length < 2^63)
    (hmax : 8 * values.length ≤ MallocngMaxAllocSize)
    (hsize : headerLength ⟨true, u64PayloadLength values⟩ + u64PayloadLength values < 2^63)
    (homax : headerLength ⟨true, u64PayloadLength values⟩ + u64PayloadLength values ≤ MallocngMaxAllocSize)
    (hpc : s0.pc = nestedPl14.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx0 : s0.readReg64 .x0 = input)
    (hx1 : s0.readReg64 .x1 = BitVec.ofNat 64 values.length) (hx2 : s0.readReg64 .x2 = out)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem) :
    let A := mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
    let size := headerLength ⟨true, u64PayloadLength values⟩ + u64PayloadLength values
    let bcopy := mallocngAllocBudget true (8 * values.length) b
    let b' := mallocngFreeBudget false (8 * values.length) (mallocngAllocBudget true size bcopy)
    SepWP (nestedPC14.rebase nestedPl14.base (fun _ => none)) (s0.readReg64 .lr) s0
      (memRegion (s0.sp - 144#64) 144 ∗ MallocngEnv J γ A tp brkStart b ivs s0 ∗
        stackFrameAt (s0.sp - 144#64) mallocngStackBytes ∗
        inputBytes input (u64Slice values) ∗ memRegion out 40)
      (fun sf Q => sf.readReg64 .x0 = 0#64 ∧ sf.sp = s0.sp ∧
        CalleeSavedPreserved s0 sf ∧ MallocngProcPreserved s0 sf ∧
        MallocngCallAccounting 32
          (MallocngStepBound (8 * values.length) b.peakCount + MallocngStepBound size bcopy.peakCount) s0 sf ∧
        ∃ data : BitVec 64, data ≠ 0#64 ∧ 16 ∣ data.toNat ∧ data.toNat + size < 2^64 ∧
          (Q ⊢ memRegion (s0.sp - 144#64) 144 ∗ inputBytes input (u64Slice values) ∗
            pointsToBytes out ((heapRecord data.toNat size
              (encodeVecU64Result (values.map BitVec.toNat))).map UInt8.toBitVec) ∗
            pointsToBytes data ((encodeListU64 (values.map BitVec.toNat)).map UInt8.toBitVec) ∗
            J.Block γ data size ∗ MallocngPostEnv J γ A tp brkStart b' ivs s0 sf ∗
            stackFrameAt (s0.sp - 144#64) mallocngStackBytes))
      (fun sf => ⌜WordEncodeOom values b s0 sf⌝) := by
  dsimp only
  let size := headerLength ⟨true, u64PayloadLength values⟩ + u64PayloadLength values
  let bc := mallocngAllocBudget true (8 * values.length) b
  have hinitial := tierCVecU64_encode_initial hAlloc γ s0 values input out tp brkStart b ivs
    hne hb hmax hsize hpc hrun hsp hx0 hx1 hx2 hcl
  dsimp only at hinitial
  have hp := SepWP.mono (heapVecU8_with_steps hinitial)
    (oom' := fun sf => ⌜WordEncodeOom values b s0 sf⌝) (fun _ _ _ _ hx => hx)
    (by
      intro sf R hs ho
      simp only [satisfies_pure_sepConj] at ho ⊢
      exact ⟨Or.inl ho.1, ho.2⟩)
  apply MultiPlacedLib.seq_codeLoaded (mid := nestedMpl.base 22) hcl
  apply SepWP.seq hp
  intro sm Q hpcm hrunm hm
  rcases hm with ⟨hsteps, h0m, h22m, hlrm, hspm, hfpm, h19m, h21m, h24m,
    hhighm, haccount, copy, h20m, h23m, hcopy, halign, hwrap, hQ⟩
  apply SepWP.weaken_pre hQ
  wp_conv_pre =>
    unfold MallocngPostEnv
    simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  apply SepWP.exists_elim
  intro ivsm
  apply SepWP.weaken_pre (P' :=
    ⌜MallocngNoOrphanMappings ivs ivsm s0.mem sm.mem⌝ ∗
      (J.Block γ copy (8 * values.length) ∗ pointsToBytes copy ((u64Slice values).map UInt8.toBitVec) ∗
        inputBytes input (u64Slice values) ∗ wordEncodeSaved (s0.sp - 144#64) s0 ∗ memRegion out 40 ∗
        MallocngEnv J γ (mallocngAddrsOfPlacement
          (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))) tp brkStart bc ivsm sm ∗
        stackFrameAt (s0.sp - 144#64) mallocngStackBytes)) (by sep_entail)
  apply SepWP.pure_elim
  intro hno
  apply SepWP.done hpcm hrunm
  intro hclm
  have hfpm' : sm.readReg64 .fp = sm.sp + 48#64 := by rw [hfpm, hspm]; bv_arith
  have hvm : calleeSavedVRegs sm = calleeSavedVRegs s0 := hhighm.2.2.2.2.1
  have hspal : sm.spAligned = true := by
    have hs := hsp
    simp only [State.spAligned, beq_iff_eq] at hs ⊢
    rw [hspm]; bv_arith
  have htail := tierCVecU64_encode_output_malloc_return hAlloc γ s0 sm values out copy tp brkStart
    bc ivsm hne (by omega) hsize homax hcopy halign hwrap hpcm hrunm hspal hfpm'
    h0m h19m h20m h21m h22m h23m h24m hlrm hvm hclm
  dsimp only at htail
  refine SepWP.mono (SepWP.weaken_pre ?_ (heapVecU8_frame htail
    (F := inputBytes input (u64Slice values)))) ?_ ?_
  · rw [hspm]; sep_entail
  · intro sf R hpcf hrunf hf
    rcases hf with ⟨R', ⟨h0f, hspf, hcsf, hprocf, haccf, data, hdata, hdalign, hdwrap, hR'⟩, hR⟩
    have hproc : MallocngProcPreserved s0 sf := by
      have hprocm := haccount.1
      unfold MallocngProcPreserved at *; simp_all
    have hacc : MallocngCallAccounting 32
        (MallocngStepBound (8 * values.length) b.peakCount + MallocngStepBound size bc.peakCount) s0 sf :=
      ⟨hproc, by simpa using MallocngMappedDelta.trans haccount.2 haccf.2⟩
    refine ⟨h0f, by rw [hspf, hspm]; bv_arith, hcsf, hproc, hacc,
      data, hdata, hdalign, hdwrap, Entails.trans hR ?_⟩
    apply Entails.trans (sepConj_mono_left hR')
    rw [hspm]
    have henv := heapVecU8_postEnv_trans J γ
      (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl)))
      tp brkStart (mallocngFreeBudget false (8 * values.length) (mallocngAllocBudget true size bc))
      ivs ivsm s0 sm sf hno
    refine Entails.trans (sepConj_mono_left (sepConj_mono_right (sepConj_mono_right
      (sepConj_mono_right (sepConj_mono_right (sepConj_mono_left henv)))))) (by sep_entail)
  · intro sf R hs ho
    simp only [satisfies_pure_sepConj] at ho ⊢
    exact ⟨Or.inr ⟨sm, hsteps, hpcm, hrunm, ho.1⟩, ho.2⟩

end CaseStudies.AlloyRlp.Proofs
