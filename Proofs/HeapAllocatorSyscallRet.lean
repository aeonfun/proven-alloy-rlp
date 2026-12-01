module

public import CaseStudies.AlloyRlp.Proofs.HeapAllocatorMprotect

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib ProofLib.ProgramReflection ProofLib.GenPlacedFetches
open VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

gen_block_fetches heap 42 alloyRlpHeapMultiLib RlpHeapPlaced 3 rebase rho sub [0 → 8]

def heapAllocatorErrnoCharSyms := sym_chars_of% heapProg42
theorem heapAllocatorErrnoSyms_eq :
    heapLib42.text.symbols = toStringSymbols heapAllocatorErrnoCharSyms := rfl
theorem heapAllocatorErrnoSyms_fresh :
    allFreshCharSymbols heapAllocatorErrnoCharSyms = true := by decide
gen_placed_fnOffs heapPC42 heapLib42 heapAllocatorErrnoCharSyms
  heapAllocatorErrnoSyms_eq heapAllocatorErrnoSyms_fresh

@[simp, arm64_norm, wp_norm] theorem heapAllocator_syscallRet_errno [RlpHeapPlaced] :
    heapPl56.base + 36#64 +
      (heapPl56.ρ "__errno_location" - heapPl56.base - 36#64) = heapPl42.base := by
  have hl : lookupBlockSym "__errno_location" alloyRlpHeapMultiLib.blocks =
      some (42, 0) := by decide
  have ha : heapPl56.ρ "__errno_location" = heapPl42.base := by
    simp [heapPl56, heapPl42, MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, hl]
  rw [ha]
  bv_arith

def heapAllocatorErrnoSpec : Spec Unit where
  pre := fun _ _ => emp
  post := fun _ s0 sf =>
    ⌜MallocngProcPreserved s0 sf ∧ sf.brk = s0.brk ∧ sf.mem = s0.mem ∧
      sf.physMemAvail = s0.physMemAvail ∧
      sf.readReg64 .x0 = s0.tpidrEl0 - 0xa4#64⌝

/-- The actual MRS/SUB/RET TLS leaf; the code aliases resolve to the same
extracted block. No TLS ownership is needed merely to compute its address. -/
theorem heapAllocator_errno_ok [RlpHeapPlaced] :
    subroutine_ok (heapPC42.rebase heapPl42.base (fun _ => none)) heapPl42.base
      (alloyRlpHeapMultiLib.withCodeLoaded heapMpl heapAllocatorErrnoSpec) := by
  suffices ht : subroutine_ok (heapPC42.rebase heapPl42.base (fun _ => none))
      ((heapPC42.rebase heapPl42.base (fun _ => none)).fnAddr "___errno_location")
      (alloyRlpHeapMultiLib.withCodeLoaded heapMpl heapAllocatorErrnoSpec) by
    simpa only [Program.fnAddr_rebase, heapPC42_fnOff_0x0, BitVec.add_zero] using ht
  wp_entry
  wp_steps
  wp_done

/-- Musl recognizes the Linux errno interval -4095 through -1, not every
negative signed word. In particular -4096 is returned unchanged. -/
def heapAllocatorSyscallResult (r : BitVec 64) : BitVec 64 :=
  if r.toNat ≤ 2^64 - 4096 then r else BitVec.allOnes 64

def heapAllocatorErrnoResult (r : BitVec 64) (old : BitVec 32) : BitVec 32 :=
  if r.toNat ≤ 2^64 - 4096 then old else 0#32 - r.truncate 32

/-- Arithmetic argument for the actual CMN #4096/B.HI pair, reused from the
stock runtime proof without assuming its full-library loading premise. -/
theorem heapAllocator_syscallRet_error_iff (x : BitVec 64) :
    ConditionHolds .HI (addsPState64 x 4096#64) = true ↔
      ¬ (x.toNat ≤ 2^64 - 4096) := by
  have hhi : ∀ p : PState,
      ConditionHolds .HI p = (ConditionHolds .CS p && ConditionHolds .NE p) := by
    intro p
    cases p
    rfl
  rw [hhi, conditionHolds_cs_addsPState64, conditionHolds_ne_addsPState64]
  have _hx := x.isLt
  have hne : ((x + 4096#64 != 0#64) = true) ↔ x.toNat + 4096 ≠ 2^64 := by
    rw [bne_iff_ne]
    constructor
    · intro h heq
      apply h
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    · intro h heq
      apply h
      have ht := congrArg BitVec.toNat heq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at ht
      omega
  rw [Bool.and_eq_true, BitVec.ult_iff_toNat_lt, BitVec.toNat_add,
    BitVec.toNat_ofNat, hne]
  omega

def heapAllocatorSyscallRetSpec (tp r : BitVec 64) (oldErrno : BitVec 32) : Spec Unit where
  pre := fun _ s0 =>
    ⌜s0.tpidrEl0 = tp ∧ s0.readReg64 .x0 = r⌝ ∗ stackFrame s0 32 ∗
      ((tp - 0xa4#64) ↦₃₂ oldErrno)
  post := fun _ s0 sf =>
    ⌜MallocngProcPreserved s0 sf ∧ sf.brk = s0.brk ∧
      sf.mem.perm = s0.mem.perm ∧ sf.physMemAvail = s0.physMemAvail ∧
      sf.readReg64 .x0 = heapAllocatorSyscallResult r⌝ ∗ stackFrame s0 32 ∗
      ((tp - 0xa4#64) ↦₃₂ heapAllocatorErrnoResult r oldErrno)

/-- All-input contract for the real extracted syscall-return helper. Both the
non-error path and the actual errno-location BL/store path return normally,
preserve physical resources and permissions, and restore all 32 stack bytes.
This covers positive mmap/mremap results and recoverable -ENOMEM alike. -/
theorem heapAllocator_syscallRet_ok [RlpHeapPlaced] (tp r : BitVec 64)
    (oldErrno : BitVec 32) :
    subroutine_ok (heapPC56.rebase heapPl56.base (fun _ => none)) heapPl56.base
      (alloyRlpHeapMultiLib.withCodeLoaded heapMpl
        (heapAllocatorSyscallRetSpec tp r oldErrno)) := by
  suffices ht : subroutine_ok (heapPC56.rebase heapPl56.base (fun _ => none))
      ((heapPC56.rebase heapPl56.base (fun _ => none)).fnAddr "__syscall_ret")
      (alloyRlpHeapMultiLib.withCodeLoaded heapMpl
        (heapAllocatorSyscallRetSpec tp r oldErrno)) by
    simpa only [Program.fnAddr_rebase, heapPC56_fnOff_0x0, BitVec.add_zero] using ht
  simp only [heapAllocatorSyscallRetSpec, stackFrame,
    show (32 : Nat) = 8 * 4 by rfl, memRegion_cells _ 4 (by decide)]
  cells_unfold
  wp_entry
  subst tp r
  have hcl0 : alloyRlpHeapMultiLib.CodeLoaded heapMpl _ := ‹_›
  wp_stp64_cl m1 hm1 hcl0 hcl1
  wp_step; wp_step
  wp_str64_cl m2 hm2 hcl1 hcl2
  wp_step; wp_step
  wp_if hcond
  · have hgt := (heapAllocator_syscallRet_error_iff
      (s0.readReg64 (Reg.gpr 0#5))).mp hcond
    simp only [heapAllocatorSyscallResult, heapAllocatorErrnoResult, Reg.x0, hgt, ↓reduceIte]
    wp_step
    wp_call_block heapAllocator_errno_ok ()
    simp only [MallocngProcPreserved] at *
    have hcl3 : alloyRlpHeapMultiLib.CodeLoaded heapMpl sf.mem := by
      rw [‹sf.mem = m2›]
      exact hcl2
    wp_step; wp_step; wp_step
    wp_str32_cl m3 hm3 hcl3 hcl4
    wp_steps
    have hneg : 0#32 - (s0.readReg64 (Reg.gpr 0#5)).truncate 32 =
        (-(s0.readReg64 (Reg.gpr 0#5))).truncate 32 := by bv_bits
    have _hperm : m3.perm = s0.mem.perm := by
      rw [‹sf.mem = m2›] at hm3
      exact hm3.trans (hm2.trans hm1)
    simp only [hneg]
    wp_done
  · have hle : (s0.readReg64 (Reg.gpr 0#5)).toNat ≤ 2^64 - 4096 :=
      Classical.byContradiction fun hn =>
        hcond ((heapAllocator_syscallRet_error_iff _).mpr hn)
    simp only [heapAllocatorSyscallResult, heapAllocatorErrnoResult, Reg.x0, hle, ↓reduceIte]
    wp_steps
    have _hperm : m2.perm = s0.mem.perm := hm2.trans hm1
    wp_done

end CaseStudies.AlloyRlp.Proofs
