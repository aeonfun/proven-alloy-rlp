module

public import CaseStudies.AlloyRlp.Proofs.HeapAllocatorSyscallRet
public import ProofLib.GenPlacedOddSites

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib ProofLib.ProgramReflection ProofLib.GenPlacedFetches
open VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

gen_block_fetches heap 58 alloyRlpHeapMultiLib RlpHeapPlaced 36 rebase rho sub [0 → 140]

def heapAllocatorMremapCharSyms := sym_chars_of% heapProg58
theorem heapAllocatorMremapSyms_eq :
    heapLib58.text.symbols = toStringSymbols heapAllocatorMremapCharSyms := rfl
theorem heapAllocatorMremapSyms_fresh :
    allFreshCharSymbols heapAllocatorMremapCharSyms = true := by decide
gen_placed_fnOffs heapPC58 heapLib58 heapAllocatorMremapCharSyms
  heapAllocatorMremapSyms_eq heapAllocatorMremapSyms_fresh

@[simp, arm64_norm, wp_norm] theorem heapAllocator_mremap_syscallRet [RlpHeapPlaced] :
    heapPl58.base + 52#64 +
      (heapPl58.ρ "__syscall_ret" - heapPl58.base - 52#64) = heapPl56.base := by
  have hl : lookupBlockSym "__syscall_ret" alloyRlpHeapMultiLib.blocks =
      some (56, 0) := by decide
  have ha : heapPl58.ρ "__syscall_ret" = heapPl56.base := by
    simp [heapPl58, heapPl56, MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, hl]
  rw [ha]
  bv_arith

@[simp, arm64_norm, wp_norm] theorem heapAllocator_mremap_errno [RlpHeapPlaced] :
    heapPl58.base + 68#64 +
      (heapPl58.ρ "__errno_location" - heapPl58.base - 68#64) = heapPl42.base := by
  have hl : lookupBlockSym "__errno_location" alloyRlpHeapMultiLib.blocks =
      some (42, 0) := by decide
  have ha : heapPl58.ρ "__errno_location" = heapPl42.base := by
    simp [heapPl58, heapPl42, MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, hl]
  rw [ha]
  bv_arith

def heapAllocatorMremapSpec (tp oldAddr : BitVec 64) (oldErrno : BitVec 32)
    (oldBs : List (BitVec 8)) (oldLen newRawLen : Nat) : Spec Unit where
  pre := fun _ s0 =>
    ⌜s0.tpidrEl0 = tp ∧ s0.readReg64 .x0 = oldAddr ∧
      (s0.readReg64 .x1).toNat = oldLen ∧
      (s0.readReg64 .x2).toNat = newRawLen ∧ s0.readReg32 .x3 = 1#32⌝ ∗
    stackFrame s0 144 ∗ ((tp - 0xa4#64) ↦₃₂ oldErrno) ∗
      (oldAddr ↦ₛ oldBs) ∗ memMapped oldAddr oldLen
  post := fun _ s0 sf =>
    ⌜MallocngProcPreserved s0 sf ∧ sf.brk = s0.brk⌝ ∗ stackFrame s0 144 ∗
    if sf.readReg64 .x0 = BitVec.allOnes 64 then
      ⌜MallocngMappedDelta 0 0 s0.mem sf.mem ∧ sf.mem.perm = s0.mem.perm ∧
        sf.physMemAvail = s0.physMemAvail⌝ ∗
      ((tp - 0xa4#64) ↦₃₂ 12#32) ∗ (oldAddr ↦ₛ oldBs) ∗ memMapped oldAddr oldLen
    else
      ∃∗ newBase : BitVec 64,
        ⌜sf.readReg64 .x0 = newBase ∧ newBase ≠ 0#64 ∧ newBase ≠ BitVec.allOnes 64 ∧
          4096 ∣ newBase.toNat ∧ newBase.toNat + pageAlignUp newRawLen ≤ 2^48 ∧
          MallocngMappedDelta 1 (pageAlignUp newRawLen) s0.mem sf.mem ∧
          sf.mem.perm =
            (s0.mem.remapRw oldAddr oldLen newBase (pageAlignUp newRawLen)).perm ∧
          sf.physMemAvail = s0.physMemAvail + oldLen - pageAlignUp newRawLen⌝ ∗
        ((tp - 0xa4#64) ↦₃₂ oldErrno) ∗
        (newBase ↦ₛ (oldBs.take (pageAlignUp newRawLen) ++
          List.replicate (pageAlignUp newRawLen - oldLen) 0#8)) ∗
        memMapped newBase (pageAlignUp newRawLen)
  onOom := fun _ s0 sf =>
    ⌜sf.fs = s0.fs ∧ sf.trace = s0.trace ∧ sf.sigActions = s0.sigActions ∧
      sf.mem.perm = s0.mem.perm ∧ MallocngMappedDelta 0 0 s0.mem sf.mem ∧
      sf.physMemAvail + oldLen < pageAlignUp newRawLen⌝

/-- The real MAYMOVE wrapper covers successful move/shrink, recoverable
kernel -ENOMEM, the early oversized-request rejection and actual physical
OOM. It calls the extracted errno/syscall-return leaves, not hooks, and
preserves ownership of the old mapping on recoverable failure. -/
theorem heapAllocator_mremap_ok [RlpHeapPlaced] (tp oldAddr : BitVec 64)
    (oldErrno : BitVec 32) (oldBs : List (BitVec 8)) (oldLen newRawLen : Nat)
    (hbs : oldBs.length = oldLen) (hposOld : 0 < oldLen) (hdvdOld : 4096 ∣ oldLen)
    (hdvdAddr : 4096 ∣ oldAddr.toNat) (holdFit : oldAddr.toNat + oldLen ≤ 2^48)
    (hposNew : 0 < newRawLen) :
    subroutine_ok (heapPC58.rebase heapPl58.base (fun _ => none)) heapPl58.base
      (alloyRlpHeapMultiLib.withCodeLoaded heapMpl
        (heapAllocatorMremapSpec tp oldAddr oldErrno oldBs oldLen newRawLen)) := by
  suffices ht : subroutine_ok (heapPC58.rebase heapPl58.base (fun _ => none))
      ((heapPC58.rebase heapPl58.base (fun _ => none)).fnAddr "__mremap")
      (alloyRlpHeapMultiLib.withCodeLoaded heapMpl
        (heapAllocatorMremapSpec tp oldAddr oldErrno oldBs oldLen newRawLen)) by
    simpa only [Program.fnAddr_rebase, heapPC58_fnOff_0x0, BitVec.add_zero] using ht
  simp only [heapAllocatorMremapSpec, stackFrame,
    show (144 : Nat) = 8 * 18 by rfl, memRegion_cells _ 18 (by decide)]
  cells_unfold
  wp_entry
  subst tp oldAddr
  have hcl0 : alloyRlpHeapMultiLib.CodeLoaded heapMpl _ := ‹_›
  wp_stp64_cl m1 hm1 hcl0 hcl1
  wp_step
  wp_str64_cl m2 hm2 hcl1 hcl2
  wp_step
  wp_str64_cl m3 hm3 hcl2 hcl3
  wp_step; wp_step; wp_step
  wp_if hhi
  · wp_step
    wp_call_block heapAllocator_errno_ok ()
    simp only [MallocngProcPreserved] at *
    have hcl4 : alloyRlpHeapMultiLib.CodeLoaded heapMpl sf.mem := by
      rw [‹sf.mem = m3›]
      exact hcl3
    wp_step; wp_step; wp_step
    wp_str32_cl m4 hm4 hcl4 hcl5
    wp_steps
    simp only [Reg.x0]
    have _hperm : m4.perm = s0.mem.perm := by
      rw [‹sf.mem = m3›] at hm4
      exact hm4.trans (hm3.trans (hm2.trans hm1))
    have _hdelta := mappedDelta_of_perm_eq _hperm
    wp_done
  · have hmaxNew : newRawLen ≤ 2^64 - 4096 := by
      rw [BitVec.ult_iff_toNat_lt, BitVec.toNat_ofNat] at hhi
      omega
    wp_steps
    refine SepWP.weaken_pre
      (P' := ((s0.readReg64 (Reg.gpr 0#5)) ↦ₛ oldBs) ∗
        memMapped (s0.readReg64 (Reg.gpr 0#5)) oldLen ∗ _) (by sep_frame) ?_
    refine step_svc_mremap_tight (oldLen := oldLen) (newRawLen := newRawLen)
      mallocngSvcValid_standard
      (by wp_norm_lhs) (by simp [arm64_norm, *]) (by wp_close_fetch_cl)
      (by simp [arm64_norm]) (by simp [arm64_norm])
      (by simpa [arm64_norm] using ‹(s0.readReg64 (Reg.gpr 1#5)).toNat = oldLen›)
      (by simpa [arm64_norm] using ‹(s0.readReg64 (Reg.gpr 2#5)).toNat = newRawLen›)
      (by simp only [arm64_norm]) hbs hposOld hdvdOld hdvdAddr holdFit hposNew hmaxNew ?_ ?_ ?_
    · clear hcl0 hcl1 hcl2
      conv in (heapPl58.base + _ + _) =>
        rw [BitVec.add_assoc]; simp only [BitVec.reduceAdd]
      wp_step
      have hsys := heapAllocator_syscallRet_ok s0.tpidrEl0 (-12#64) oldErrno
      simp only [heapAllocatorSyscallRetSpec, stackFrame,
        show (32 : Nat) = 8 * 4 by rfl, memRegion_cells _ 4 (by decide)] at hsys
      cells_unfold
      wp_call_block hsys ()
      clear hcl3
      simp only [heapAllocatorSyscallResult, heapAllocatorErrnoResult,
        show ¬ ((-12#64 : BitVec 64).toNat ≤ 2^64 - 4096) by decide,
        show 0#32 - (-12#64 : BitVec 64).truncate 32 = 12#32 by decide,
        ↓reduceIte, MallocngProcPreserved] at *
      wp_steps
      simp only [Reg.x0]
      have _hperm : sf.mem.perm = s0.mem.perm := Eq.trans ‹_› (hm3.trans (hm2.trans hm1))
      have _hdelta := mappedDelta_of_perm_eq _hperm
      wp_done
    · intro newBase hne hdvdNew hfitNew
      clear hcl0 hcl1 hcl2
      conv in (heapPl58.base + _ + _) =>
        rw [BitVec.add_assoc]; simp only [BitVec.reduceAdd]
      wp_step
      have hcl4 := hcl3.of_keepsFrozen
        (Memory.keepsFrozen_remapRw _ (s0.readReg64 (Reg.gpr 0#5)) oldLen
          newBase (pageAlignUp newRawLen))
      clear hcl3
      have hsys := heapAllocator_syscallRet_ok s0.tpidrEl0 newBase oldErrno
      simp only [heapAllocatorSyscallRetSpec, stackFrame,
        show (32 : Nat) = 8 * 4 by rfl, memRegion_cells _ 4 (by decide)] at hsys
      cells_unfold
      wp_call_block hsys ()
      clear hcl4
      have hnble : newBase.toNat ≤ 2^64 - 4096 := by omega
      have hnb_ne1 : newBase ≠ BitVec.allOnes 64 := by
        intro he
        rw [he] at hfitNew
        have hall : (BitVec.allOnes 64).toNat = 2^64 - 1 := by decide
        omega
      simp only [heapAllocatorSyscallResult, heapAllocatorErrnoResult,
        hnble, ↓reduceIte, MallocngProcPreserved] at *
      wp_steps
      simp only [Reg.x0]
      have hp0 : m3.perm = s0.mem.perm := hm3.trans (hm2.trans hm1)
      have _hdelta := mappedDelta_one_step hp0
        (mappedDelta_remapRw _ _ oldLen newBase (pageAlignUp newRawLen)) ‹_›
      have hp : (m3.remapRw (s0.readReg64 (Reg.gpr 0#5)) oldLen newBase
          (pageAlignUp newRawLen)).perm =
          (s0.mem.remapRw (s0.readReg64 (Reg.gpr 0#5)) oldLen newBase
            (pageAlignUp newRawLen)).perm := by
        funext a
        simp only [Memory.perm_remapRw_raw, hp0]
      have _hperm := Eq.trans
        ‹sf.mem.perm = (m3.remapRw (s0.readReg64 (Reg.gpr 0#5)) oldLen
          newBase (pageAlignUp newRawLen)).perm› hp
      wp_done
    · intro hphys R' hmR
      have hperm3 : m3.perm = s0.mem.perm := hm3.trans (hm2.trans hm1)
      exact Satisfies.pure_intro
        ⟨rfl, rfl, rfl, hperm3, mappedDelta_of_perm_eq hperm3, hphys⟩
        (Satisfies.drop_left hmR)

end CaseStudies.AlloyRlp.Proofs
