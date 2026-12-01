module

public import CaseStudies.AlloyRlp.Proofs.TierCVecU64EncodeBudget
public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorConcrete

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng
open VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Complete actual nonempty u64 encoder with precisely the reviewed
precondition and successful postcondition. Its exact reachable stock-malloc
OOM evidence remains internal; the reviewed contract itself is unchanged. -/
theorem tierCVecU64_encode_reviewed_post [RlpTierCHeapPlaced]
    (hAlloc : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl → AllocatorContract mallocngIface (tierCAllocatorPlacement mpl))
    (h : HeapContext) (values : List (BitVec 64)) (initial : List UInt8)
    (m : CallMemory) (s0 : State) (hne : values ≠ [])
    (hpc : s0.pc = nestedPl14.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem) :
    let ctx := { h with iface := mallocngIface }
    let spec := tierCEncodeWordsSpec nestedMpl ctx values initial false
    SepWP (nestedPC14.rebase nestedPl14.base (fun _ => none)) (s0.readReg64 .lr) s0
      (spec.pre m s0)
      (fun sf Q => sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧ (Q ⊢ spec.post m s0 sf))
      (fun sf => ⌜WordEncodeOom values h.budget s0 sf⌝) := by
  dsimp only
  unfold tierCEncodeWordsSpec tierCHeapCallSpec
  simp only [Bool.false_eq_true, ↓reduceIte]
  apply SepWP.pure_elim
  rintro ⟨hargs, hdomain, hsp0, hscratch, _, hfit⟩
  have hx0 := hargs (.x0, m.input) (by simp)
  have hx1 := hargs (.x1, BitVec.ofNat 64 values.length) (by simp)
  have hx2 := hargs (.x2, m.output) (by simp)
  have hb : 8 * values.length < 2^63 := hdomain.1.2.2.1
  have hsize := hdomain.2.1
  simp only [encodeVecU64Result_model, HeapResult.length] at hsize
  let size := headerLength ⟨true, u64PayloadLength values⟩ + u64PayloadLength values
  have hsizes := tierCVecU64_encode_sizes values hsize
  have hbytes : (values.map (fun v => wordLE v.toNat)).flatten = u64Slice values := rfl
  have hlinear := tierCVecU64_encode_linear_sizes values hsize
  have hlimit : 16 * (values.length + 1) ≤ MallocngMaxAllocSize := hfit.1
  simp only [tierCProfileMaxRequest, tierCWordEncodeProfile] at hlinear
  have hmax : 8 * values.length ≤ MallocngMaxAllocSize := by omega
  have homax : size ≤ MallocngMaxAllocSize := by dsimp only [size]; omega
  have hinit : initial.length = 40 := hdomain.2.2 True.intro
  have hmem : pointsToBytes m.output (initial.map UInt8.toBitVec) ⊢ memRegion m.output 40 := by
    simpa only [List.length_map, hinit] using
      pointsToBytes_entails_memRegion m.output (initial.map UInt8.toBitVec)
  have ht := tierCVecU64_encode_allocated hAlloc h.γ s0 values m.input m.output h.tp h.brkStart
    h.budget h.dynamicIvs hne hb hmax hsize homax hpc hrun hsp hx0 hx1 hx2 hcl
  dsimp only at ht
  refine SepWP.mono (SepWP.weaken_pre ?_ (heapVecU8_frame ht
    (F := memRegion (m.sp - 8192#64) (8048 - mallocngStackBytes) ∗
      tierCHeapLibraryData nestedMpl))) ?_ (fun _ _ _ ho => ho)
  · rw [← tierCAllocator_env_match]
    simp only [heapScratchBytes, ← hsp0, hbytes]
    rw [stackFrameAt_eq_memRegion _ mallocngStackBytes (by decide),
      memRegion_split_sub s0.sp 8192 (8048 - mallocngStackBytes) (144 + mallocngStackBytes),
      memRegion_split_sub s0.sp (144 + mallocngStackBytes) mallocngStackBytes 144,
      show s0.sp - BitVec.ofNat 64 (144 + mallocngStackBytes) =
        s0.sp - 144#64 - BitVec.ofNat 64 mallocngStackBytes by bv_arith]
    apply Entails.trans (sepConj_mono_left (sepConj_mono_right hmem))
    sep_entail
  · intro sf Q hpcf hrunf hout
    rcases hout with ⟨_, ⟨hret, hspf, hcsf, hproc, _, data, hdata, halign, hwrap, howned⟩, hQ⟩
    refine ⟨hspf, hcsf, Entails.trans hQ ?_⟩
    apply Entails.trans (sepConj_mono_left howned)
    refine Entails.sepExists_right
      (mallocngFreeBudget false (8 * values.length)
        (mallocngAllocBudget true size (mallocngAllocBudget true (8 * values.length) h.budget))) ?_
    apply Entails.pure_right ⟨hret, hproc⟩
    have he := encodeVecU64Result_model values
    have hencoded : (encodeListU64 (values.map BitVec.toNat)).length = size := by
      rw [encodeListU64_model, List.length_append, u64Payload_length]
      rfl
    have hbudget := tierCVecU64_encode_budget { h with iface := mallocngIface }
      (8 * values.length) size hsizes.1 (by dsimp [size]; omega)
    have hshape : TierCFreshVecShape data 1 size size := by
      simp only [TierCFreshVecShape]
      constructor <;> intro hz <;> omega
    have hp : (encodeListU64 (values.map BitVec.toNat)).length = 1 * size ∧ size ≤ size ∧
        data ≠ 0#64 ∧ data.toNat % 1 = 0 ∧ 1 * size < 2^63 ∧ data.toNat + 1 * size ≤ 2^64 :=
      ⟨by simpa only [Nat.one_mul] using hencoded, Nat.le_refl _, hdata, Nat.mod_one _,
        by simpa only [Nat.one_mul] using hsize, by simpa only [Nat.one_mul] using Nat.le_of_lt hwrap⟩
    have hfull : TierCFreshVecShape data 1 size size ∧ size = size ∧
        TierCHeapBudgetPost { h with iface := mallocngIface } (8 * values.length) [] [1 * size]
          (mallocngFreeBudget false (8 * values.length)
            (mallocngAllocBudget true size (mallocngAllocBudget true (8 * values.length) h.budget))) :=
      ⟨hshape, rfl, by simpa only [Nat.one_mul] using hbudget⟩
    simp only [he, tierCFreshOutput, HeapResult.error, ne_eq, not_true_eq_false, ↓reduceIte,
      HeapResult.length, HeapResult.payload, hbytes, u64Slice_length]
    refine Entails.trans ?_ (sepConj_mono_left (sepConj_mono_right
      (Entails.sepExists_intro (P := fun data : BitVec 64 => ∃∗ capacity : Nat,
        pointsToBytes m.output ((heapRecord data.toNat capacity
          ⟨encodeListU64 (values.map BitVec.toNat), size, 0, 0⟩).map UInt8.toBitVec) ∗
          tierCOwnedVec { h with iface := mallocngIface } data 1 1 size capacity
            (encodeListU64 (values.map BitVec.toNat)) ∗
          ⌜TierCFreshVecShape data 1 size capacity ∧ capacity = size ∧
            TierCHeapBudgetPost { h with iface := mallocngIface } (8 * values.length) [] [1 * capacity]
              (mallocngFreeBudget false (8 * values.length)
                (mallocngAllocBudget true size (mallocngAllocBudget true (8 * values.length) h.budget)))⌝) data)))
    refine Entails.trans ?_ (sepConj_mono_left (sepConj_mono_right
      (Entails.sepExists_intro (P := fun capacity : Nat =>
        pointsToBytes m.output ((heapRecord data.toNat capacity
          ⟨encodeListU64 (values.map BitVec.toNat), size, 0, 0⟩).map UInt8.toBitVec) ∗
          tierCOwnedVec { h with iface := mallocngIface } data 1 1 size capacity
            (encodeListU64 (values.map BitVec.toNat)) ∗
          ⌜TierCFreshVecShape data 1 size capacity ∧ capacity = size ∧
            TierCHeapBudgetPost { h with iface := mallocngIface } (8 * values.length) [] [1 * capacity]
              (mallocngFreeBudget false (8 * values.length)
                (mallocngAllocBudget true size (mallocngAllocBudget true (8 * values.length) h.budget)))⌝) size)))
    apply Entails.trans (Entails.pure_right hp (Entails.refl _))
    apply Entails.trans (Entails.pure_right hfull (Entails.refl _))
    have hsz : size ≠ 0 := by omega
    simp only [tierCOwnedVec, tierCVecStorage, hsz, ↓reduceIte, hencoded, Nat.one_mul,
      Nat.sub_self, memRegion_zero, sepConj_emp]
    rw [← tierCAllocator_postEnv_match]
    simp only [heapScratchBytes, ← hsp0, hbytes, u64Slice_length, he]
    rw [stackFrameAt_eq_memRegion _ mallocngStackBytes (by decide),
      memRegion_split_sub s0.sp 8192 (8048 - mallocngStackBytes) (144 + mallocngStackBytes),
      memRegion_split_sub s0.sp (144 + mallocngStackBytes) mallocngStackBytes 144,
      show s0.sp - BitVec.ofNat 64 (144 + mallocngStackBytes) =
        s0.sp - 144#64 - BitVec.ofNat 64 mallocngStackBytes by bv_arith]
    sep_entail

end CaseStudies.AlloyRlp.Proofs
