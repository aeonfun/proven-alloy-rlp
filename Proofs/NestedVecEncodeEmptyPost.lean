module

public import CaseStudies.AlloyRlp.Proofs.NestedVecEncodeEmpty
public import CaseStudies.AlloyRlp.Proofs.NestedVecEncodePost

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng
open VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Empty input with exactly the unchanged reviewed encoder pre and success
post. Its only internal alternative is the actual one-byte stock malloc OOM. -/
theorem nestedVec_encode_empty_reviewed_post [RlpTierCHeapPlaced]
    (hAlloc : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl → AllocatorContract mallocngIface (tierCAllocatorPlacement mpl))
    (h : HeapContext) (ptrs : List (BitVec 64)) (initial : List UInt8)
    (m : CallMemory) (s0 : State)
    (hpc : s0.pc = nestedPl15.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem) :
    let ctx := { h with iface := mallocngIface }
    let spec := tierCEncodeNestedSpec nestedMpl ctx [] ptrs initial false
    SepWP (nestedPC15.rebase nestedPl15.base (fun _ => none)) (s0.readReg64 .lr) s0
      (spec.pre m s0)
      (fun sf Q => sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧ (Q ⊢ spec.post m s0 sf))
      (fun sf => ⌜MallocngOomCond Syscall.standard 1 h.budget.peakCount s0 sf⌝) := by
  dsimp only
  unfold tierCEncodeNestedSpec tierCHeapCallSpec
  simp only [List.length_nil, ↓reduceIte, Bool.false_eq_true]
  apply SepWP.pure_elim
  rintro ⟨hargs, hdomain, hsp0, hscratch, _, hfit⟩
  have hx1 := hargs (.x1, 0#64) (by simp)
  have hx2 := hargs (.x2, m.output) (by simp)
  have hinit : initial.length = 40 := hdomain.2.2 True.intro
  have hmem : pointsToBytes m.output (initial.map UInt8.toBitVec) ⊢ memRegion m.output 40 := by
    simpa only [List.length_map, hinit] using
      pointsToBytes_entails_memRegion m.output (initial.map UInt8.toBitVec)
  have ht := nestedVec_encode_empty_allocated hAlloc h.γ s0 m.output h.tp h.brkStart
    h.budget h.dynamicIvs hpc hrun hsp hx1 hx2 hcl
  dsimp only at ht
  have hempty : tierCNestedInput m.input [] ptrs = emp := by
    simp [tierCNestedInput, tierCNestedInputRecord, inputBytes, sepAll]
  refine SepWP.mono (SepWP.weaken_pre ?_ (heapVecU8_frame ht
    (F := memRegion (m.sp - 8192#64) 6896 ∗ tierCHeapLibraryData nestedMpl))) ?_
    (fun _ _ _ ho => ho)
  · rw [← tierCAllocator_env_match, hempty]
    simp only [emp_sepConj, heapScratchBytes, ← hsp0]
    rw [stackFrameAt_eq_memRegion _ 1296 (by decide),
      memRegion_split_sub s0.sp 8192 6896 1296]
    exact Entails.trans (sepConj_mono_left hmem) (by sep_entail)
  · intro sf Q hpcf hrunf hout
    rcases hout with ⟨_, ⟨hret, hspf, hcsf, hproc, data, hdata, halign, hwrap, howned⟩, hQ⟩
    refine ⟨hspf, hcsf, Entails.trans hQ ?_⟩
    apply Entails.trans (sepConj_mono_left howned)
    refine Entails.sepExists_right (mallocngAllocBudget true 1 h.budget) ?_
    apply Entails.pure_right ⟨hret, hproc⟩
    have hbudget := nestedEncode_reviewed_budget { h with iface := mallocngIface } [] 1
      (by decide) (by decide)
    have hfresh := nestedEncode_fresh_output { h with iface := mallocngIface } [] m.output data
      (mallocngAllocBudget true 1 h.budget) hdata (by decide) (by decide) (by simpa only [nestedListPayloadLength_nil, headerLength_short true 0 (by decide), Nat.add_zero] using hwrap)
      (by simpa only [nestedEncodeBudget, ↓reduceIte, nestedListPayloadLength_nil, headerLength_short true 0 (by decide), Nat.add_zero] using hbudget)
    dsimp only at hfresh
    have hr : (encodeVecVecU8Result []).length = 1 := rfl
    rw [← tierCAllocator_postEnv_match, hempty]
    simp only [emp_sepConj, heapScratchBytes, ← hsp0, hr]
    rw [stackFrameAt_eq_memRegion _ 1296 (by decide),
      memRegion_split_sub s0.sp 8192 6896 1296]
    refine Entails.trans ?_ (sepConj_mono_left hfresh)
    sep_entail

end CaseStudies.AlloyRlp.Proofs
