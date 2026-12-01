module

public import CaseStudies.AlloyRlp.Proofs.TierCVecU64LengthBudget
public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorConcrete
public import CaseStudies.AlloyRlp.Proofs.HeapVecU8GrowingLoop

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng
open VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- The complete nonempty machine path, with exactly the reviewed precondition
and successful postcondition. The auxiliary OOM slot is precisely the initial
stock malloc outcome; this is not yet the reviewed total-return theorem. -/
theorem tierCVecU64_length_reviewed_post [RlpTierCHeapPlaced]
    (hAlloc : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl → AllocatorContract mallocngIface (tierCAllocatorPlacement mpl))
    (h : HeapContext) (values : List (BitVec 64)) (m : CallMemory) (s0 : State)
    (hne : values ≠ [])
    (hpc : s0.pc = nestedPl17.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem) :
    let ctx := { h with iface := mallocngIface }
    let spec := tierCEncodeWordsSpec nestedMpl ctx values [] true
    SepWP (nestedPC17.rebase nestedPl17.base (fun _ => none)) (s0.readReg64 .lr) s0
      (spec.pre m s0)
      (fun sf Q => sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧
        (Q ⊢ spec.post m s0 sf))
      (fun sf => ⌜MallocngOomCond Syscall.standard (8 * values.length)
        h.budget.peakCount s0 sf⌝) := by
  dsimp only
  unfold tierCEncodeWordsSpec tierCHeapCallSpec
  simp only [Bool.true_eq_false, ↓reduceIte, List.append_nil, sepConj_emp]
  apply SepWP.pure_elim
  rintro ⟨hargs, hdomain, hsp0, hscratch, _, hfit⟩
  have hx0 := hargs (.x0, m.input) (by simp)
  have hx1 := hargs (.x1, BitVec.ofNat 64 values.length) (by simp)
  have hb : 8 * values.length < 2^63 := hdomain.1.2.2.1
  have hmax : 8 * values.length ≤ MallocngMaxAllocSize := by have hh := hfit.1; omega
  have hbytes : (values.map (fun v => wordLE v.toNat)).flatten = u64Slice values := rfl
  have ht := tierCVecU64_length_allocated hAlloc h.γ s0 values m.input h.tp h.brkStart
    h.budget h.dynamicIvs hne hb hmax hpc hrun hsp hx0 hx1 hcl
  dsimp only at ht
  refine SepWP.mono (SepWP.weaken_pre ?_ (heapVecU8_frame ht
    (F := memRegion (m.sp - 8192#64) (8144 - mallocngStackBytes) ∗
      tierCHeapLibraryData nestedMpl))) ?_ (fun _ _ _ ho => ho)
  · rw [← tierCAllocator_env_match]
    simp only [heapScratchBytes, ← hsp0, hbytes]
    rw [stackFrameAt_eq_memRegion _ mallocngStackBytes (by decide)]
    rw [memRegion_split_sub s0.sp 8192 (8144 - mallocngStackBytes) (48 + mallocngStackBytes),
      memRegion_split_sub s0.sp (48 + mallocngStackBytes) mallocngStackBytes 48]
    have haddr : s0.sp - BitVec.ofNat 64 (48 + mallocngStackBytes) =
        s0.sp - 48#64 - BitVec.ofNat 64 mallocngStackBytes := by bv_arith
    rw [haddr]
    sep_entail
  · intro sf Q hpcf hrunf hout
    rcases hout with ⟨_, hout, hQ⟩
    rcases hout with ⟨hret, hspf, hcsf, hproc, _, howned⟩
    refine ⟨hspf, hcsf, Entails.trans hQ ?_⟩
    apply Entails.trans (sepConj_mono_left howned)
    refine Entails.sepExists_right
      (mallocngFreeBudget false (8 * values.length)
        (mallocngAllocBudget true (8 * values.length) h.budget)) ?_
    apply Entails.pure_right ⟨hret, hproc⟩
    have hbudget := tierCVecU64_length_budget { h with iface := mallocngIface }
      (8 * values.length)
    apply Entails.trans (Entails.pure_right hbudget (Entails.refl _))
    rw [← tierCAllocator_postEnv_match]
    simp only [heapScratchBytes, ← hsp0, hbytes, u64Slice_length]
    rw [stackFrameAt_eq_memRegion _ mallocngStackBytes (by decide)]
    rw [memRegion_split_sub s0.sp 8192 (8144 - mallocngStackBytes) (48 + mallocngStackBytes),
      memRegion_split_sub s0.sp (48 + mallocngStackBytes) mallocngStackBytes 48,
      show s0.sp - BitVec.ofNat 64 (48 + mallocngStackBytes) =
        s0.sp - 48#64 - BitVec.ofNat 64 mallocngStackBytes by bv_arith]
    sep_entail

end CaseStudies.AlloyRlp.Proofs
