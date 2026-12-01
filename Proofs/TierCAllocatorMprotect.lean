module

public import CaseStudies.AlloyRlp.Proofs.TierCHeapPlaced
public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorMprotectStep
public import VerifiedLibraries.Mallocng.Proofs.PlacedLeavesRuntimeProof
public import VerifiedLibraries.Mallocng.Proofs.SyscallWrappersProof
public import ProofLib.GenPlacedOddSites

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib ProofLib.ProgramReflection ProofLib.GenPlacedFetches
open VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

abbrev tierCVmMpl [RlpTierCHeapPlaced] := nestedMpl

gen_block_fetches tierCVm 34 alloyRlpTierCHeapMultiLib RlpTierCHeapPlaced 15 rebase rho sub [0 → 56]
gen_block_fetches tierCVm 35 alloyRlpTierCHeapMultiLib RlpTierCHeapPlaced 18 rebase rho sub [0 → 68]
gen_placed_odd_sites tierCVmPC35 tierCVmLib35 tierCVmTree35 tierCVm35_code_eq tierCVm35_tree_size
  via_placement tierCVmPl35 tierCVmPlaceable35 [4 → 16]

def tierCAllocatorVmMprotectCharSyms := sym_chars_of% tierCVmProg35
theorem tierCAllocatorVmMprotectSyms_eq :
    tierCVmLib35.text.symbols = toStringSymbols tierCAllocatorVmMprotectCharSyms := rfl
theorem tierCAllocatorVmMprotectSyms_fresh :
    allFreshCharSymbols tierCAllocatorVmMprotectCharSyms = true := by decide
gen_placed_fnOffs tierCVmPC35 tierCVmLib35 tierCAllocatorVmMprotectCharSyms
  tierCAllocatorVmMprotectSyms_eq tierCAllocatorVmMprotectSyms_fresh

@[simp, arm64_norm, wp_norm] theorem tierCAllocatorVm_mprotect_libc [RlpTierCHeapPlaced] :
    tierCVmPl35.ρ "__libc" = nestedMpl.ρ "__libc" := by
  have hl : lookupBlockSym "__libc" alloyRlpTierCHeapMultiLib.blocks = none := by decide
  simp [tierCVmPl35, MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, hl]

@[simp, arm64_norm, wp_norm] theorem tierCAllocatorVm_mprotect_syscallRet [RlpTierCHeapPlaced] :
    tierCVmPl35.base + 60#64 + (tierCVmPl35.ρ "__syscall_ret" - tierCVmPl35.base - 60#64) =
      tierCVmPl34.base := by
  have hl : lookupBlockSym "__syscall_ret" alloyRlpTierCHeapMultiLib.blocks =
      some (34, 0) := by decide
  have ha : tierCVmPl35.ρ "__syscall_ret" = tierCVmPl34.base := by
    simp [tierCVmPl35, tierCVmPl34, MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, hl]
  rw [ha]
  bv_arith

def tierCAllocatorVmSyscallZeroCharSyms := sym_chars_of% tierCVmProg34
theorem tierCAllocatorVmSyscallZeroSyms_eq :
    tierCVmLib34.text.symbols = toStringSymbols tierCAllocatorVmSyscallZeroCharSyms := rfl
theorem tierCAllocatorVmSyscallZeroSyms_fresh :
    allFreshCharSymbols tierCAllocatorVmSyscallZeroCharSyms = true := by decide
gen_placed_fnOffs tierCVmPC34 tierCVmLib34 tierCAllocatorVmSyscallZeroCharSyms
  tierCAllocatorVmSyscallZeroSyms_eq tierCAllocatorVmSyscallZeroSyms_fresh

def tierCAllocatorVmSyscallZeroSpec : Spec Unit where
  pre := fun _ s0 => ⌜s0.readReg64 .x0 = 0#64⌝ ∗ stackFrame s0 32
  post := fun _ s0 sf =>
    ⌜MallocngProcPreserved s0 sf ∧ sf.brk = s0.brk ∧
      sf.mem.perm = s0.mem.perm ∧ sf.physMemAvail = s0.physMemAvail ∧
      sf.readReg64 .x0 = 0#64⌝ ∗ stackFrame s0 32

/-- The actual extracted syscall-return helper, with only the original RLP
loading premise. A zero syscall result takes the normal branch and never
calls errno-location. -/
theorem tierCAllocatorVm_syscallZero_ok [RlpTierCHeapPlaced] :
    subroutine_ok (tierCVmPC34.rebase tierCVmPl34.base (fun _ => none)) tierCVmPl34.base
      (alloyRlpTierCHeapMultiLib.withCodeLoaded nestedMpl tierCAllocatorVmSyscallZeroSpec) := by
  suffices ht : subroutine_ok (tierCVmPC34.rebase tierCVmPl34.base (fun _ => none))
      ((tierCVmPC34.rebase tierCVmPl34.base (fun _ => none)).fnAddr "__syscall_ret")
      (alloyRlpTierCHeapMultiLib.withCodeLoaded nestedMpl tierCAllocatorVmSyscallZeroSpec) by
    simpa only [Program.fnAddr_rebase, tierCVmPC34_fnOff_0x0, BitVec.add_zero] using ht
  simp only [tierCAllocatorVmSyscallZeroSpec, stackFrame,
    show (32 : Nat) = 8 * 4 by rfl, memRegion_cells _ 4 (by decide)]
  cells_unfold
  wp_entry
  have hcl0 : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl _ := ‹_›
  have hcond : ConditionHolds .HI (addsPState64 0#64 4096#64) = false := by decide +kernel
  wp_stp64_cl m1 hm1 hcl0 hcl1
  wp_step; wp_step
  wp_str64_cl m2 hm2 hcl1 hcl2
  wp_steps
  have _hperm : m2.perm = s0.mem.perm := hm2.trans hm1
  wp_done

def tierCAllocatorVmMprotectSpec (mpl : MultiPlacement) (addr : BitVec 64)
    (bs : List (BitVec 8)) (len : Nat) : Spec Unit where
  pre := fun _ s0 =>
    ⌜s0.readReg64 .x0 = addr ∧ (s0.readReg64 .x1).toNat = len ∧
      s0.readReg32 .x2 = 3#32⌝ ∗
    stackFrame s0 48 ∗ ((mpl.ρ "__libc" + 48#64) ↦₆₄ 4096#64) ∗ (addr ↦ₙ bs)
  post := fun _ s0 sf =>
    ⌜MallocngProcPreserved s0 sf ∧ sf.brk = s0.brk ∧ sf.readReg64 .x0 = 0#64 ∧
      MallocngMappedDelta 0 0 s0.mem sf.mem ∧
      sf.mem.perm = (s0.mem.setPermNonFrozen addr len Perm.rw).perm ∧
      sf.physMemAvail = s0.physMemAvail - (len - s0.mem.countRw addr len) ∧
      sf.physMemAvail + rwBytes sf.mem = s0.physMemAvail + rwBytes s0.mem⌝ ∗
    stackFrame s0 48 ∗ ((mpl.ρ "__libc" + 48#64) ↦₆₄ 4096#64) ∗ (addr ↦ₛ bs)
  onOom := fun _ s0 sf =>
    ⌜sf.fs = s0.fs ∧ sf.trace = s0.trace ∧ sf.sigActions = s0.sigActions ∧
      sf.mem.perm = s0.mem.perm ∧ MallocngMappedDelta 0 0 s0.mem sf.mem ∧
      sf.physMemAvail < len ∧ sf.physMemAvail + rwBytes sf.mem = s0.physMemAvail + rwBytes s0.mem⌝

private theorem countRw_congr {m1 m2 : Memory} (hp : m1.perm = m2.perm)
    (addr : BitVec 64) (n : Nat) : m1.countRw addr n = m2.countRw addr n := by
  induction n generalizing addr with
  | zero => rfl
  | succ n ih =>
    simp only [Memory.countRw, Memory.countPerm] at ih ⊢
    rw [hp, ih]

/-- Execute the extracted musl RW-mprotect wrapper through the real standard
SVC and the actual syscall-return helper. Both success and OOM are covered;
neither full stock loading nor abstract allocator ownership is assumed. -/
theorem tierCAllocatorVm_mprotectRw_ok [RlpTierCHeapPlaced] (addr : BitVec 64)
    (bs : List (BitVec 8)) (len : Nat) (hbs : bs.length = len)
    (hpos : 0 < len) (hl_al : 4096 ∣ len) (ha_al : 4096 ∣ addr.toNat)
    (hfit : addr.toNat + len ≤ 2^48) :
    subroutine_ok (tierCVmPC35.rebase tierCVmPl35.base (fun _ => none)) tierCVmPl35.base
      (alloyRlpTierCHeapMultiLib.withCodeLoaded nestedMpl
        (tierCAllocatorVmMprotectSpec nestedMpl addr bs len)) := by
  suffices ht : subroutine_ok (tierCVmPC35.rebase tierCVmPl35.base (fun _ => none))
      ((tierCVmPC35.rebase tierCVmPl35.base (fun _ => none)).fnAddr "__mprotect")
      (alloyRlpTierCHeapMultiLib.withCodeLoaded nestedMpl
        (tierCAllocatorVmMprotectSpec nestedMpl addr bs len)) by
    simpa only [Program.fnAddr_rebase, tierCVmPC35_fnOff_0x0, BitVec.add_zero] using ht
  simp only [tierCAllocatorVmMprotectSpec, stackFrame,
    show (48 : Nat) = 8 * 6 by rfl, memRegion_cells _ 6 (by decide)]
  cells_unfold
  wp_entry
  subst addr
  have hsys := tierCAllocatorVm_syscallZero_ok
  simp only [tierCAllocatorVmSyscallZeroSpec, stackFrame,
    show (32 : Nat) = 8 * 4 by rfl, memRegion_cells _ 4 (by decide)] at hsys
  cells_unfold
  have hcl0 : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl _ := ‹_›
  wp_stp64_cl m1 hm1 hcl0 hcl1
  wp_steps
  have hx0_al := mprotect_align_addr (s0.readReg64 (Reg.gpr 0#5)) ha_al
  have hx1_al := mprotect_align_len (s0.readReg64 (Reg.gpr 0#5))
    (s0.readReg64 (Reg.gpr 1#5)) len ‹_› ha_al hl_al hfit
  refine SepWP.weaken_pre (P' := ((s0.readReg64 (Reg.gpr 0#5)) ↦ₙ bs) ∗ _)
    (by sep_frame) ?_
  refine tierC_step_svc_mprotect_rw_physical (len := len)
    (by wp_norm_lhs) (by simp [arm64_norm, *]) (by wp_close_fetch_cl)
    (by simp [arm64_norm]) (by simpa [arm64_norm] using hx0_al)
    (by simp only [arm64_norm]; rw [hx1_al];
        exact ‹(s0.readReg64 (Reg.gpr 1#5)).toNat = len›)
    (by simp only [arm64_norm]; bv_bits) hbs hpos hl_al ha_al hfit ?_ ?_
  · intro hphysical
    clear hcl0
    conv in (tierCVmPl35.base + _ + _) =>
      rw [BitVec.add_assoc]; simp only [BitVec.reduceAdd]
    wp_step
    have hcl2 := hcl1.of_keepsFrozen
      (Memory.keepsFrozen_setPermNonFrozen _ (s0.readReg64 (Reg.gpr 0#5)) len Perm.rw)
    clear hcl1
    wp_call_block hsys ()
    clear hcl2
    simp only [MallocngProcPreserved] at *
    wp_steps
    have _hdelta := mappedDelta_zero_step hm1
      (mappedDelta_setPermNonFrozen _ (s0.readReg64 (Reg.gpr 0#5)) len Perm.rw) ‹_›
    have hp : (m1.setPermNonFrozen (s0.readReg64 (Reg.gpr 0#5)) len Perm.rw).perm =
        (s0.mem.setPermNonFrozen (s0.readReg64 (Reg.gpr 0#5)) len Perm.rw).perm := by
      funext a
      simp only [Memory.perm_setPermNonFrozen, hm1]
    have _hperm := Eq.trans
      ‹sf.mem.perm = (m1.setPermNonFrozen (s0.readReg64 (Reg.gpr 0#5)) len Perm.rw).perm› hp
    have hc := countRw_congr hm1 (s0.readReg64 (Reg.gpr 0#5)) len
    simp only [hc] at *
    have hrw1 : rwBytes m1 = rwBytes s0.mem := rwBytes_congr (congrFun hm1)
    have hrwf : rwBytes sf.mem =
        rwBytes (m1.setPermNonFrozen (s0.readReg64 (Reg.gpr 0#5)) len Perm.rw) :=
      rwBytes_congr (congrFun ‹sf.mem.perm = (m1.setPermNonFrozen _ len Perm.rw).perm›)
    simp only [physPlusRw, arm64_norm, hrw1] at hphysical
    have _hphysical : sf.physMemAvail + rwBytes sf.mem =
        s0.physMemAvail + rwBytes s0.mem := by
      have hphys : sf.physMemAvail =
          s0.physMemAvail - (len - s0.mem.countRw (s0.readReg64 (Reg.gpr 0#5)) len) := by assumption
      rw [hrwf, hphys]
      simpa only [countRw_congr hm1] using hphysical
    wp_done
  · intro hphys R' hmR
    exact Satisfies.pure_intro
      ⟨rfl, rfl, rfl, hm1, mappedDelta_of_perm_eq hm1, hphys,
        by simpa only [physPlusRw, arm64_norm] using
          congrArg (s0.physMemAvail + ·) (rwBytes_congr (congrFun hm1))⟩ (Satisfies.drop_left hmR)

/-- The precise permission result above discharges the dynamic upgrade
obligation once the caller proves that the promoted range is heap-owned.
No global reachability or ownership fact is inferred from mapped-delta. -/
theorem tierCAllocatorVm_mprotect_upgrade {s0 sf : State} {addr : BitVec 64} {len : Nat}
    (hp : sf.mem.perm = (s0.mem.setPermNonFrozen addr len Perm.rw).perm)
    (ivs : List (BitVec 64 × Nat))
    (hc : ∀ a, (a - addr).toNat < len → MallocngInIntervals ivs a) :
    HeapRwUpgrade s0.mem sf.mem ivs := by
  intro a hm hr
  apply heapRwUpgrade_setPermNonFrozen s0.mem addr len Perm.rw ivs hc a hm
  simpa only [← hp] using hr

/-- In particular, the wrapper actually reaches a permitted RW-mprotect SVC.
The upper half of the incoming X2 is unrestricted: musl sign-extends W2.
Only the 16-byte wrapper frame is used before this first SVC. -/
theorem tierCAllocatorVm_mprotect_toSvc [RlpTierCHeapPlaced] (s0 : State)
    (addr : BitVec 64) (len : Nat)
    (hpc : s0.pc = tierCVmPl35.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hx0 : s0.readReg64 .x0 = addr) (hx1 : (s0.readReg64 .x1).toNat = len)
    (hx2 : s0.readReg32 .x2 = 3#32)
    (hl_al : 4096 ∣ len) (ha_al : 4096 ∣ addr.toNat)
    (hfit : addr.toNat + len ≤ 2^48) :
    SepWP (tierCVmPC35.rebase tierCVmPl35.base (fun _ => none)) (tierCVmPl35.base + 56#64)
      s0 (stackFrame s0 16 ∗ ((nestedMpl.ρ "__libc" + 48#64) ↦₆₄ 4096#64))
      (sepPost (fun sf =>
        HeapAllocSvcState sf ∧ sf.readReg64 .x0 = addr ∧
        (sf.readReg64 .x1).toNat = len ∧ sf.physMemAvail = s0.physMemAvail ∧
        sf.sp = s0.sp - 16#64)
        (((s0.sp - 16#64) ↦₆₄ s0.readReg64 .fp) ∗
          ((s0.sp - 8#64) ↦₆₄ s0.readReg64 .lr) ∗
          ((nestedMpl.ρ "__libc" + 48#64) ↦₆₄ 4096#64))) := by
  have hx0_al := mprotect_align_addr addr ha_al
  have hx1_al := mprotect_align_len addr (s0.readReg64 .x1) len hx1 ha_al hl_al hfit
  simp only [Reg.x0, Reg.x1, Reg.x2] at hx0 hx1 hx2 hx1_al
  subst addr
  simp only [HeapAllocSvcState, SYS_BRK, SYS_MUNMAP, SYS_MREMAP, SYS_MMAP,
    SYS_MPROTECT, SYS_MADVISE, MMAP_PROT_RW, stackFrame,
    show (16 : Nat) = 8 * 2 by rfl, memRegion_cells _ 2 (by decide)]
  cells_unfold
  simp only [sepExists_sepConj_left]
  apply SepWP.exists_left; intro w0
  apply SepWP.exists_left; intro w1
  have hsxt : s0.readReg64 (Reg.gpr 2#5) >>> 0 &&& 4294967295#64 |||
      (if (s0.readReg64 (Reg.gpr 2#5)).getLsbD 31 = true
        then 18446744073709551615#64 else 0#64) &&& 18446744069414584320#64 = 3#64 := by
    simp only [arm64_norm] at hx2
    bv_bits
  wp_steps
  wp_done

end CaseStudies.AlloyRlp.Proofs
