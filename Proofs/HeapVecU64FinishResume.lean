module

public import CaseStudies.AlloyRlp.Proofs.HeapVecU64FinishGrow
public import CaseStudies.AlloyRlp.Proofs.HeapVecU8AllocShims

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

@[simp, arm64_norm, wp_norm] theorem heapU64Marker_call [RlpHeapPlaced] :
    heapPl8.base + 116#64 +
      (heapPl8.ρ "__rustc::__rust_no_alloc_shim_is_unstable_v2" -
        heapPl8.base - 116#64) = heapPl63.base := by
  have hl : lookupBlockSym "__rustc::__rust_no_alloc_shim_is_unstable_v2"
      alloyRlpHeapMultiLib.blocks = some (63, 0) := by decide
  have ha : heapPl8.ρ "__rustc::__rust_no_alloc_shim_is_unstable_v2" = heapPl63.base := by
    simp [heapPl8, MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, hl, heapPl63]
  rw [ha]
  bv_arith

@[simp, arm64_norm, wp_norm] theorem heapU64Finish_malloc_call [RlpHeapPlaced] :
    heapPl8.base + 196#64 +
      (heapPl8.ρ "malloc" - heapPl8.base - 196#64) = heapMpl.base 44 := by
  have hl : lookupBlockSym "malloc" alloyRlpHeapMultiLib.blocks = some (44, 0) := by decide
  have ha : heapPl8.ρ "malloc" = heapMpl.base 44 := by
    simp [heapPl8, MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, hl]
  rw [ha]
  bv_arith

/-- The real compiler marker executes before the alignment-eight malloc
request. The actual alignment comparison excludes posix_memalign. -/
theorem heapVecU64_finish_marker_request [RlpHeapPlaced] (s0 : State)
    (request : Nat) (hreq : 8 ≤ request) (hbound : request < 2^64)
    (hpc : s0.pc = heapPl8.base + 116#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hcl : alloyRlpHeapMultiLib.CodeLoaded heapMpl s0.mem)
    (hx20 : s0.readReg64 .x20 = BitVec.ofNat 64 request)
    (hx21 : s0.readReg64 .x21 = 8#64) :
    SepWP (heapPC8.rebase heapPl8.base (fun _ => none)) (heapMpl.base 44) s0 emp
      (sepPost (fun sf =>
        sf.readReg64 .x0 = BitVec.ofNat 64 request ∧
        sf.readReg64 .lr = heapPl8.base + 200#64 ∧ sf.sp = s0.sp ∧
        CalleeSavedPreserved s0 sf ∧ MallocngProcPreserved s0 sf) emp) := by
  have hguard : (8#64).ule (BitVec.ofNat 64 request) = true := by bv_arith
  simp only [Reg.x20, Reg.x21] at hx20 hx21
  wp_cut_codeLoaded
  wp_steps
  wp_call_block heapVecU8_alloc_marker_ok ()
  wp_steps
  unfold CalleeSavedPreserved MallocngProcPreserved
  wp_done

/-- Both real allocator-return cutpoints write the successful result triple,
restore all five saved registers and return through the 48-byte frame.
Non-nullness will come from the allocator contract at composition time. -/
theorem heapVecU64_finish_ok [RlpHeapPlaced] (entry s0 : State)
    (out data request : BitVec 64) (viaMalloc : Bool) (hne : data ≠ 0#64)
    (hpc : s0.pc = heapPl8.base + (if viaMalloc then 200#64 else 176#64))
    (hrun : s0.status = .Running) (hsp : s0.spAligned = true)
    (hx0 : s0.readReg64 .x0 = data)
    (hx19 : s0.readReg64 .x19 = out) (hx20 : s0.readReg64 .x20 = request)
    (hstable : heapU64FinishStable entry s0) :
    SepWP (heapPC8.rebase heapPl8.base (fun _ => none)) (entry.readReg64 .lr) s0
      (memRegion out 24 ∗ heapU64FinishSaved s0.sp entry)
      (sepPost (fun sf =>
        sf.sp = s0.sp + 48#64 ∧ CalleeSavedPreserved entry sf ∧
          sf.readReg64 .lr = entry.readReg64 .lr ∧ MallocngProcPreserved entry sf)
        ((out ↦₆₄ 0#64) ∗ ((out + 8#64) ↦₆₄ data) ∗
          ((out + 16#64) ↦₆₄ request) ∗ memRegion s0.sp 48)) := by
  have hbeq : (data == 0#64) = false := beq_false_of_ne hne
  simp only [Reg.x0, Reg.x19, Reg.x20] at hx0 hx19 hx20
  rcases hstable with ⟨h22, h23, h24, h25, h26, h27, h28, hv, hproc⟩
  unfold MallocngProcPreserved at hproc
  rcases hproc with ⟨hfs, htrace, htp, hstart, horacle, hsym, hsignal⟩
  wp_conv_pre =>
    rw [memRegion_split out 8 16 (by decide),
      memRegion_split (out + 8#64) 8 8 (by decide)]
  simp only [memRegion_eight, sepExists_sepConj_left, sepExists_sepConj_right]
  repeat' (apply SepWP.exists_elim; intro)
  unfold heapU64FinishSaved
  cases viaMalloc <;> simp only [Bool.false_eq_true, ↓reduceIte] at hpc <;> wp_steps
  all_goals
    unfold CalleeSavedPreserved MallocngProcPreserved
    wp_done

end CaseStudies.AlloyRlp.Proofs
