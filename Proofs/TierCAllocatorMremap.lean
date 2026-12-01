module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorSyscallRet
public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorMremapStep
public import ProofLib.GenPlacedOddSites

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib ProofLib.ProgramReflection ProofLib.GenPlacedFetches
open VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

gen_block_fetches tierCVm 36 alloyRlpTierCHeapMultiLib RlpTierCHeapPlaced 36 rebase rho sub [0 → 140]

def tierCAllocatorVmMremapCharSyms := sym_chars_of% tierCVmProg36
theorem tierCAllocatorVmMremapSyms_eq :
    tierCVmLib36.text.symbols = toStringSymbols tierCAllocatorVmMremapCharSyms := rfl
theorem tierCAllocatorVmMremapSyms_fresh :
    allFreshCharSymbols tierCAllocatorVmMremapCharSyms = true := by decide
gen_placed_fnOffs tierCVmPC36 tierCVmLib36 tierCAllocatorVmMremapCharSyms
  tierCAllocatorVmMremapSyms_eq tierCAllocatorVmMremapSyms_fresh

@[simp, arm64_norm, wp_norm] theorem tierCAllocatorVm_mremap_syscallRet [RlpTierCHeapPlaced] :
    tierCVmPl36.base + 52#64 +
      (tierCVmPl36.ρ "__syscall_ret" - tierCVmPl36.base - 52#64) = tierCVmPl34.base := by
  have hl : lookupBlockSym "__syscall_ret" alloyRlpTierCHeapMultiLib.blocks =
      some (34, 0) := by decide
  have ha : tierCVmPl36.ρ "__syscall_ret" = tierCVmPl34.base := by
    simp [tierCVmPl36, tierCVmPl34, MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, hl]
  rw [ha]
  bv_arith

@[simp, arm64_norm, wp_norm] theorem tierCAllocatorVm_mremap_errno [RlpTierCHeapPlaced] :
    tierCVmPl36.base + 68#64 +
      (tierCVmPl36.ρ "__errno_location" - tierCVmPl36.base - 68#64) = tierCVmPl20.base := by
  have hl : lookupBlockSym "__errno_location" alloyRlpTierCHeapMultiLib.blocks =
      some (20, 0) := by decide
  have ha : tierCVmPl36.ρ "__errno_location" = tierCVmPl20.base := by
    simp [tierCVmPl36, tierCVmPl20, MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, hl]
  rw [ha]
  bv_arith

def tierCAllocatorVmMremapSpec (tp oldAddr : BitVec 64) (oldErrno : BitVec 32)
    (oldBs : List (BitVec 8)) (oldLen newRawLen : Nat) : Spec Unit where
  pre := fun _ s0 =>
    ⌜s0.tpidrEl0 = tp ∧ s0.readReg64 .x0 = oldAddr ∧
      (s0.readReg64 .x1).toNat = oldLen ∧
      (s0.readReg64 .x2).toNat = newRawLen ∧ s0.readReg32 .x3 = 1#32⌝ ∗
    stackFrame s0 144 ∗ ((tp - 0xa4#64) ↦₃₂ oldErrno) ∗
      (oldAddr ↦ₛ oldBs) ∗ memMapped oldAddr oldLen
  post := fun _ s0 sf =>
    ⌜MallocngProcPreserved s0 sf ∧ sf.brk = s0.brk ∧
      sf.physMemAvail + rwBytes sf.mem = s0.physMemAvail + rwBytes s0.mem⌝ ∗ stackFrame s0 144 ∗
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
          sf.physMemAvail = s0.physMemAvail + oldLen - pageAlignUp newRawLen ∧
          (s0.mem.unmapNonFrozen oldAddr oldLen).canMap newBase (pageAlignUp newRawLen) = true⌝ ∗
        ((tp - 0xa4#64) ↦₃₂ oldErrno) ∗
        (newBase ↦ₛ (oldBs.take (pageAlignUp newRawLen) ++
          List.replicate (pageAlignUp newRawLen - oldLen) 0#8)) ∗
        memMapped newBase (pageAlignUp newRawLen)
  onOom := fun _ s0 sf =>
    ⌜sf.fs = s0.fs ∧ sf.trace = s0.trace ∧ sf.sigActions = s0.sigActions ∧
      sf.mem.perm = s0.mem.perm ∧ MallocngMappedDelta 0 0 s0.mem sf.mem ∧
      sf.physMemAvail + oldLen < pageAlignUp newRawLen ∧ sf.physMemAvail = s0.physMemAvail⌝

/-- The real MAYMOVE wrapper covers successful move/shrink, recoverable
kernel -ENOMEM, the early oversized-request rejection and actual physical
OOM. It calls the extracted errno/syscall-return leaves, not hooks, and
preserves ownership of the old mapping on recoverable failure. -/
theorem tierCAllocatorVm_mremap_ok [RlpTierCHeapPlaced] (tp oldAddr : BitVec 64)
    (oldErrno : BitVec 32) (oldBs : List (BitVec 8)) (oldLen newRawLen : Nat)
    (hbs : oldBs.length = oldLen) (hposOld : 0 < oldLen) (hdvdOld : 4096 ∣ oldLen)
    (hdvdAddr : 4096 ∣ oldAddr.toNat) (holdFit : oldAddr.toNat + oldLen ≤ 2^48)
    (hposNew : 0 < newRawLen) :
    subroutine_ok (tierCVmPC36.rebase tierCVmPl36.base (fun _ => none)) tierCVmPl36.base
      (alloyRlpTierCHeapMultiLib.withCodeLoaded nestedMpl
        (tierCAllocatorVmMremapSpec tp oldAddr oldErrno oldBs oldLen newRawLen)) := by
  suffices ht : subroutine_ok (tierCVmPC36.rebase tierCVmPl36.base (fun _ => none))
      ((tierCVmPC36.rebase tierCVmPl36.base (fun _ => none)).fnAddr "__mremap")
      (alloyRlpTierCHeapMultiLib.withCodeLoaded nestedMpl
        (tierCAllocatorVmMremapSpec tp oldAddr oldErrno oldBs oldLen newRawLen)) by
    simpa only [Program.fnAddr_rebase, tierCVmPC36_fnOff_0x0, BitVec.add_zero] using ht
  simp only [tierCAllocatorVmMremapSpec, stackFrame,
    show (144 : Nat) = 8 * 18 by rfl, memRegion_cells _ 18 (by decide)]
  cells_unfold
  wp_entry
  subst tp oldAddr
  have hcl0 : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl _ := ‹_›
  wp_stp64_cl m1 hm1 hcl0 hcl1
  wp_step
  wp_str64_cl m2 hm2 hcl1 hcl2
  wp_step
  wp_str64_cl m3 hm3 hcl2 hcl3
  wp_step; wp_step; wp_step
  wp_if hhi
  · wp_step
    wp_call_block tierCAllocatorVm_errno_ok ()
    simp only [MallocngProcPreserved] at *
    have hcl4 : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl sf.mem := by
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
    have hrw4 : rwBytes m4 = rwBytes s0.mem := rwBytes_congr (congrFun _hperm)
    have _hphysical : sf.physMemAvail + rwBytes m4 = s0.physMemAvail + rwBytes s0.mem := by
      have hp : sf.physMemAvail = s0.physMemAvail := by assumption
      rw [hp, hrw4]
    wp_done
  · have hmaxNew : newRawLen ≤ 2^64 - 4096 := by
      rw [BitVec.ult_iff_toNat_lt, BitVec.toNat_ofNat] at hhi
      omega
    wp_steps
    refine SepWP.weaken_pre
      (P' := ((s0.readReg64 (Reg.gpr 0#5)) ↦ₛ oldBs) ∗
        memMapped (s0.readReg64 (Reg.gpr 0#5)) oldLen ∗ _) (by sep_frame) ?_
    refine tierC_step_svc_mremap_physical (oldLen := oldLen) (newRawLen := newRawLen)
      (by wp_norm_lhs) (by simp [arm64_norm, *]) (by wp_close_fetch_cl)
      (by simp [arm64_norm]) (by simp [arm64_norm])
      (by simpa [arm64_norm] using ‹(s0.readReg64 (Reg.gpr 1#5)).toNat = oldLen›)
      (by simpa [arm64_norm] using ‹(s0.readReg64 (Reg.gpr 2#5)).toNat = newRawLen›)
      (by simp only [arm64_norm]) hbs hposOld hdvdOld hdvdAddr holdFit hposNew hmaxNew ?_ ?_ ?_
    · clear hcl0 hcl1 hcl2
      conv in (tierCVmPl36.base + _ + _) =>
        rw [BitVec.add_assoc]; simp only [BitVec.reduceAdd]
      wp_step
      have hsys := tierCAllocatorVm_syscallRet_ok s0.tpidrEl0 (-12#64) oldErrno
      simp only [tierCAllocatorVmSyscallRetSpec, stackFrame,
        show (32 : Nat) = 8 * 4 by rfl, memRegion_cells _ 4 (by decide)] at hsys
      cells_unfold
      wp_call_block hsys ()
      clear hcl3
      simp only [tierCAllocatorVmSyscallResult, tierCAllocatorVmErrnoResult,
        show ¬ ((-12#64 : BitVec 64).toNat ≤ 2^64 - 4096) by decide,
        show 0#32 - (-12#64 : BitVec 64).truncate 32 = 12#32 by decide,
        ↓reduceIte, MallocngProcPreserved] at *
      wp_steps
      simp only [Reg.x0]
      have _hperm : sf.mem.perm = s0.mem.perm := Eq.trans ‹_› (hm3.trans (hm2.trans hm1))
      have _hdelta := mappedDelta_of_perm_eq _hperm
      have hrwf : rwBytes sf.mem = rwBytes s0.mem := rwBytes_congr (congrFun _hperm)
      have _hphysical : sf.physMemAvail + rwBytes sf.mem = s0.physMemAvail + rwBytes s0.mem := by
        have hp : sf.physMemAvail = s0.physMemAvail := by assumption
        rw [hp, hrwf]
      wp_done
    · intro newBase hne hdvdNew hfitNew hcan hphysical
      clear hcl0 hcl1 hcl2
      conv in (tierCVmPl36.base + _ + _) =>
        rw [BitVec.add_assoc]; simp only [BitVec.reduceAdd]
      wp_step
      have hcl4 := hcl3.of_keepsFrozen
        (Memory.keepsFrozen_remapRw _ (s0.readReg64 (Reg.gpr 0#5)) oldLen
          newBase (pageAlignUp newRawLen))
      clear hcl3
      have hsys := tierCAllocatorVm_syscallRet_ok s0.tpidrEl0 newBase oldErrno
      simp only [tierCAllocatorVmSyscallRetSpec, stackFrame,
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
      simp only [tierCAllocatorVmSyscallResult, tierCAllocatorVmErrnoResult,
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
      have hpu : (m3.unmapNonFrozen (s0.readReg64 (Reg.gpr 0#5)) oldLen).perm =
          (s0.mem.unmapNonFrozen (s0.readReg64 (Reg.gpr 0#5)) oldLen).perm := by
        funext a
        simp only [Memory.perm_unmapNonFrozen, hp0]
      have _hcan : (s0.mem.unmapNonFrozen (s0.readReg64 (Reg.gpr 0#5)) oldLen).canMap
          newBase (pageAlignUp newRawLen) = true := by
        simpa only [arm64_norm, Memory.canMap_congr hpu] using hcan
      have hrw3 : rwBytes m3 = rwBytes s0.mem := rwBytes_congr (congrFun hp0)
      have hrwf : rwBytes sf.mem = rwBytes (m3.remapRw
          (s0.readReg64 (Reg.gpr 0#5)) oldLen newBase (pageAlignUp newRawLen)) :=
        rwBytes_congr (congrFun ‹sf.mem.perm = (m3.remapRw
          (s0.readReg64 (Reg.gpr 0#5)) oldLen newBase (pageAlignUp newRawLen)).perm›)
      have _hphysical : sf.physMemAvail + rwBytes sf.mem =
          s0.physMemAvail + rwBytes s0.mem := by
        have hpf : sf.physMemAvail = s0.physMemAvail + oldLen - pageAlignUp newRawLen := by assumption
        rw [hrwf, hpf]
        simpa only [physPlusRw, arm64_norm, hrw3] using hphysical
      wp_done
    · intro hphys R' hmR
      have hperm3 : m3.perm = s0.mem.perm := hm3.trans (hm2.trans hm1)
      exact Satisfies.pure_intro
        ⟨rfl, rfl, rfl, hperm3, mappedDelta_of_perm_eq hperm3, hphys, rfl⟩
        (Satisfies.drop_left hmR)

end CaseStudies.AlloyRlp.Proofs
