module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorSyscallRet
public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorMunmap
public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorMmapStep

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib ProofLib.ProgramReflection ProofLib.GenPlacedFetches
open VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

gen_block_fetches tierCVm 33 alloyRlpTierCHeapMultiLib RlpTierCHeapPlaced 46 rebase rho sub [0 → 180]

def tierCAllocatorVmMmapCharSyms := sym_chars_of% tierCVmProg33
theorem tierCAllocatorVmMmapSyms_eq :
    tierCVmLib33.text.symbols = toStringSymbols tierCAllocatorVmMmapCharSyms := rfl
theorem tierCAllocatorVmMmapSyms_fresh :
    allFreshCharSymbols tierCAllocatorVmMmapCharSyms = true := by decide
gen_placed_fnOffs tierCVmPC33 tierCVmLib33 tierCAllocatorVmMmapCharSyms
  tierCAllocatorVmMmapSyms_eq tierCAllocatorVmMmapSyms_fresh

@[simp, arm64_norm, wp_norm] theorem tierCAllocatorVm_mmap_syscallRet [RlpTierCHeapPlaced] :
    tierCVmPl33.base + 120#64 +
      (tierCVmPl33.ρ "__syscall_ret" - tierCVmPl33.base - 120#64) = tierCVmPl34.base := by
  have hl : lookupBlockSym "__syscall_ret" alloyRlpTierCHeapMultiLib.blocks =
      some (34, 0) := by decide
  have ha : tierCVmPl33.ρ "__syscall_ret" = tierCVmPl34.base := by
    simp [tierCVmPl33, tierCVmPl34, MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, hl]
  rw [ha]
  bv_arith

@[simp, arm64_norm, wp_norm] theorem tierCAllocatorVm_mmap_vmWait [RlpTierCHeapPlaced] :
    tierCVmPl33.base + 172#64 +
      (tierCVmPl33.ρ "__vm_wait" - tierCVmPl33.base - 172#64) = tierCVmPl32.base := by
  have hl : lookupBlockSym "__vm_wait" alloyRlpTierCHeapMultiLib.blocks =
      some (32, 0) := by decide
  have ha : tierCVmPl33.ρ "__vm_wait" = tierCVmPl32.base := by
    simp [tierCVmPl33, tierCVmPl32, MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, hl]
  rw [ha]
  bv_arith

@[simp, arm64_norm, wp_norm] theorem tierCAllocatorVm_mmap_errno_unaligned [RlpTierCHeapPlaced] :
    tierCVmPl33.base + 124#64 +
      (tierCVmPl33.ρ "__errno_location" - tierCVmPl33.base - 124#64) = tierCVmPl20.base := by
  have hl : lookupBlockSym "__errno_location" alloyRlpTierCHeapMultiLib.blocks =
      some (20, 0) := by decide
  have ha : tierCVmPl33.ρ "__errno_location" = tierCVmPl20.base := by
    simp [tierCVmPl33, tierCVmPl20, MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, hl]
  rw [ha]
  bv_arith

@[simp, arm64_norm, wp_norm] theorem tierCAllocatorVm_mmap_errno_oversized [RlpTierCHeapPlaced] :
    tierCVmPl33.base + 148#64 +
      (tierCVmPl33.ρ "__errno_location" - tierCVmPl33.base - 148#64) = tierCVmPl20.base := by
  have hl : lookupBlockSym "__errno_location" alloyRlpTierCHeapMultiLib.blocks =
      some (20, 0) := by decide
  have ha : tierCVmPl33.ρ "__errno_location" = tierCVmPl20.base := by
    simp [tierCVmPl33, tierCVmPl20, MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, hl]
  rw [ha]
  bv_arith

def tierCAllocatorVmMmapRwSpec (tp : BitVec 64) (errnoVal : BitVec 32)
    (rawLen : Nat) : Spec Unit where
  pre := fun _ s0 =>
    ⌜s0.tpidrEl0 = tp ∧ s0.readReg64 .x0 = 0#64 ∧
      (s0.readReg64 .x1).toNat = rawLen ∧
      s0.readReg32 .x2 = 3#32 ∧ s0.readReg32 .x3 = 0x22#32 ∧
      s0.readReg32 .x4 = BitVec.allOnes 32 ∧ s0.readReg64 .x5 = 0#64⌝ ∗
    stackFrame s0 64 ∗ ((tp - 0xa4#64) ↦₃₂ errnoVal)
  post := fun _ s0 sf =>
    ∃∗ mb : BitVec 64,
      ⌜MallocngProcPreserved s0 sf ∧ sf.brk = s0.brk ∧
        sf.readReg64 .x0 = mb ∧ mb ≠ 0#64 ∧ mb ≠ BitVec.allOnes 64 ∧
        4096 ∣ mb.toNat ∧ mb.toNat + pageAlignUp rawLen ≤ 2^48 ∧
        MallocngMappedDelta 1 (pageAlignUp rawLen) s0.mem sf.mem ∧
        sf.mem.perm = (s0.mem.mapZero mb (pageAlignUp rawLen)).perm ∧
        sf.physMemAvail = s0.physMemAvail - pageAlignUp rawLen ∧
        sf.physMemAvail + rwBytes sf.mem = s0.physMemAvail + rwBytes s0.mem⌝ ∗
      stackFrame s0 64 ∗ ((tp - 0xa4#64) ↦₃₂ errnoVal) ∗
      (mb ↦ₛ List.replicate (pageAlignUp rawLen) 0#8) ∗ memMapped mb (pageAlignUp rawLen)
  onOom := fun _ s0 sf =>
    ⌜sf.fs = s0.fs ∧ sf.trace = s0.trace ∧ sf.sigActions = s0.sigActions ∧
      sf.mem.perm = s0.mem.perm ∧ sf.physMemAvail = s0.physMemAvail ∧
      MallocngMappedDelta 0 0 s0.mem sf.mem ∧
      MallocngNoGapOrPhys sf (pageAlignUp rawLen)⌝

/-- The actual anonymous RW wrapper and its tail call to syscall-return.
Only W2/W3/W4 are constrained, matching the real SXTW instructions.
Physical/VA exhaustion is covered, not ruled out by an allocation premise. -/
theorem tierCAllocatorVm_mmapRw_ok [RlpTierCHeapPlaced] (tp : BitVec 64)
    (errnoVal : BitVec 32) (rawLen : Nat)
    (hpos : 0 < rawLen) (hmax : rawLen ≤ 2^63 - 2) :
    subroutine_ok (tierCVmPC33.rebase tierCVmPl33.base (fun _ => none)) tierCVmPl33.base
      (alloyRlpTierCHeapMultiLib.withCodeLoaded nestedMpl
        (tierCAllocatorVmMmapRwSpec tp errnoVal rawLen)) := by
  suffices ht : subroutine_ok (tierCVmPC33.rebase tierCVmPl33.base (fun _ => none))
      ((tierCVmPC33.rebase tierCVmPl33.base (fun _ => none)).fnAddr "__mmap")
      (alloyRlpTierCHeapMultiLib.withCodeLoaded nestedMpl
        (tierCAllocatorVmMmapRwSpec tp errnoVal rawLen)) by
    simpa only [Program.fnAddr_rebase, tierCVmPC33_fnOff_0x0, BitVec.add_zero] using ht
  simp only [tierCAllocatorVmMmapRwSpec, stackFrame,
    show (64 : Nat) = 8 * 8 by rfl, memRegion_cells _ 8 (by decide)]
  cells_unfold
  wp_entry
  subst tp
  have hcl0 : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl _ := ‹_›
  wp_stp64_cl m1 hm1 hcl0 hcl1
  wp_step; wp_step; wp_step
  wp_stp64_cl m2 hm2 hcl1 hcl2
  wp_step; wp_step; wp_step; wp_step
  wp_if hhi
  · exfalso
    rw [BitVec.ult_iff_toNat_lt, BitVec.toNat_ofNat] at hhi
    omega
  wp_stp64_cl m3 hm3 hcl2 hcl3
  wp_steps
  refine tierC_step_svc_mmap_rw_physical (rawLen := rawLen)
    (by wp_norm_lhs) (by simp [arm64_norm, *]) (by wp_close_fetch_cl)
    (by simp [arm64_norm]) (by simp only [arm64_norm]) (by simp only [arm64_norm])
    (by simp [arm64_norm, *])
    (by simpa [arm64_norm] using ‹(s0.readReg64 (Reg.gpr 1#5)).toNat = rawLen›)
    hpos ?_ ?_
  · intro mb hne hal hfit hphysical
    clear hcl0 hcl1 hcl2
    conv in (tierCVmPl33.base + _ + _) =>
      rw [BitVec.add_assoc]; simp only [BitVec.reduceAdd]
    wp_step; wp_step; wp_step
    wp_if hccmn
    · wp_step; wp_step; wp_step; wp_step
      have hcl4 := hcl3.of_keepsFrozen
        (Memory.keepsFrozen_mapZero _ mb (pageAlignUp rawLen))
      clear hcl3
      have hsys := tierCAllocatorVm_syscallRet_ok s0.tpidrEl0 mb errnoVal
      simp only [tierCAllocatorVmSyscallRetSpec, stackFrame,
        show (32 : Nat) = 8 * 4 by rfl, memRegion_cells _ 4 (by decide)] at hsys
      cells_unfold
      wp_call_block hsys ()
      clear hcl4
      have hle : mb.toNat ≤ 2^64 - 4096 := by omega
      have _hne1 : mb ≠ BitVec.allOnes 64 := by
        intro he
        rw [he] at hfit
        have hall : (BitVec.allOnes 64).toNat = 2^64 - 1 := by decide
        omega
      simp only [tierCAllocatorVmSyscallResult, tierCAllocatorVmErrnoResult, hle,
        ↓reduceIte, MallocngProcPreserved] at *
      have hp0 : m3.perm = s0.mem.perm := hm3.trans (hm2.trans hm1)
      have _hdelta := mappedDelta_one_step hp0
        (mappedDelta_mapZero _ mb (pageAlignUp rawLen)) ‹_›
      have hp : (m3.mapZero mb (pageAlignUp rawLen)).perm =
          (s0.mem.mapZero mb (pageAlignUp rawLen)).perm := by
        funext a
        simp only [Memory.perm_mapZero, hp0]
      have _hperm := Eq.trans
        ‹sf.mem.perm = (m3.mapZero mb (pageAlignUp rawLen)).perm› hp
      have hrw3 : rwBytes m3 = rwBytes s0.mem := rwBytes_congr (congrFun hp0)
      have hrwf : rwBytes sf.mem = rwBytes (m3.mapZero mb (pageAlignUp rawLen)) :=
        rwBytes_congr (congrFun ‹sf.mem.perm = (m3.mapZero mb (pageAlignUp rawLen)).perm›)
      have _hphysical : sf.physMemAvail + rwBytes sf.mem =
          s0.physMemAvail + rwBytes s0.mem := by
        have hpf : sf.physMemAvail = s0.physMemAvail - pageAlignUp rawLen := by assumption
        rw [hrwf, hpf]
        simpa only [physPlusRw, arm64_norm, hrw3] using hphysical
      wp_done
    · exfalso
      have ht := congrArg BitVec.toNat hccmn
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at ht
      omega
  · intro hno R' hmR
    have hp0 : m3.perm = s0.mem.perm := hm3.trans (hm2.trans hm1)
    exact Satisfies.pure_intro
      ⟨rfl, rfl, rfl, hp0, rfl, mappedDelta_of_perm_eq hp0,
        hno mallocngSanitizedSvc_standard⟩ (Satisfies.drop_left hmR)

def tierCAllocatorVmMmapReserveSpec (tp : BitVec 64) (errnoVal : BitVec 32)
    (rawLen : Nat) : Spec Unit where
  pre := fun _ s0 =>
    ⌜s0.tpidrEl0 = tp ∧ s0.readReg64 .x0 = 0#64 ∧
      (s0.readReg64 .x1).toNat = rawLen ∧
      s0.readReg32 .x2 = 0#32 ∧ s0.readReg32 .x3 = 0x22#32 ∧
      s0.readReg32 .x4 = BitVec.allOnes 32 ∧ s0.readReg64 .x5 = 0#64⌝ ∗
    stackFrame s0 64 ∗ ((tp - 0xa4#64) ↦₃₂ errnoVal)
  post := fun _ s0 sf =>
    ∃∗ mb : BitVec 64,
      ⌜MallocngProcPreserved s0 sf ∧ sf.brk = s0.brk ∧
        sf.readReg64 .x0 = mb ∧ mb ≠ 0#64 ∧ mb ≠ BitVec.allOnes 64 ∧
        4096 ∣ mb.toNat ∧ mb.toNat + pageAlignUp rawLen ≤ 2^48 ∧
        MallocngMappedDelta 1 (pageAlignUp rawLen) s0.mem sf.mem ∧
        sf.mem.perm = ((s0.mem.mapZero mb (pageAlignUp rawLen)).setPermNonFrozen
          mb (pageAlignUp rawLen) Perm.protNone).perm ∧
        sf.physMemAvail = s0.physMemAvail ∧
        sf.physMemAvail + rwBytes sf.mem = s0.physMemAvail + rwBytes s0.mem ∧
        s0.mem.canMap mb (pageAlignUp rawLen) = true⌝ ∗
      stackFrame s0 64 ∗ ((tp - 0xa4#64) ↦₃₂ errnoVal) ∗
      (mb ↦ₙ List.replicate (pageAlignUp rawLen) 0#8) ∗ memMapped mb (pageAlignUp rawLen)
  onOom := fun _ s0 sf =>
    ⌜sf.fs = s0.fs ∧ sf.trace = s0.trace ∧ sf.sigActions = s0.sigActions ∧
      sf.mem.perm = s0.mem.perm ∧ sf.physMemAvail = s0.physMemAvail ∧
      MallocngMappedDelta 0 0 s0.mem sf.mem ∧
      ¬ MallocngHasGap sf.mem (pageAlignUp rawLen)⌝

/-- Anonymous PROT_NONE reserves virtual addresses and owns the rounded
bytes without consuming physical memory. It uses the original standard
handler and actual syscall-return tail call, even with zero physical reserve. -/
theorem tierCAllocatorVm_mmapReserve_ok [RlpTierCHeapPlaced] (tp : BitVec 64)
    (errnoVal : BitVec 32) (rawLen : Nat)
    (hpos : 0 < rawLen) (hmax : rawLen ≤ 2^63 - 2) :
    subroutine_ok (tierCVmPC33.rebase tierCVmPl33.base (fun _ => none)) tierCVmPl33.base
      (alloyRlpTierCHeapMultiLib.withCodeLoaded nestedMpl
        (tierCAllocatorVmMmapReserveSpec tp errnoVal rawLen)) := by
  suffices ht : subroutine_ok (tierCVmPC33.rebase tierCVmPl33.base (fun _ => none))
      ((tierCVmPC33.rebase tierCVmPl33.base (fun _ => none)).fnAddr "__mmap")
      (alloyRlpTierCHeapMultiLib.withCodeLoaded nestedMpl
        (tierCAllocatorVmMmapReserveSpec tp errnoVal rawLen)) by
    simpa only [Program.fnAddr_rebase, tierCVmPC33_fnOff_0x0, BitVec.add_zero] using ht
  simp only [tierCAllocatorVmMmapReserveSpec, stackFrame,
    show (64 : Nat) = 8 * 8 by rfl, memRegion_cells _ 8 (by decide)]
  cells_unfold
  wp_entry
  subst tp
  have hcl0 : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl _ := ‹_›
  wp_stp64_cl m1 hm1 hcl0 hcl1
  wp_step; wp_step; wp_step
  wp_stp64_cl m2 hm2 hcl1 hcl2
  wp_step; wp_step; wp_step; wp_step
  wp_if hhi
  · exfalso
    rw [BitVec.ult_iff_toNat_lt, BitVec.toNat_ofNat] at hhi
    omega
  wp_stp64_cl m3 hm3 hcl2 hcl3
  wp_steps
  refine tierC_step_svc_mmap_reserve_fresh_physical (len := pageAlignUp rawLen)
    (by wp_norm_lhs) (by simp [arm64_norm, *]) (by wp_close_fetch_cl)
    (by simp [arm64_norm]) (by simp only [arm64_norm])
    (Or.inl (by simp only [arm64_norm]))
    (by simp [arm64_norm, *])
    (by simp only [arm64_norm]; rw [‹(s0.readReg64 (Reg.gpr 1#5)).toNat = rawLen›])
    (pageAlignUp_pos_of_ne_zero (by omega)) ?_ ?_
  · intro mb m' _ hne hal hfit hcan hm hphysical
    subst m'
    clear hcl0 hcl1 hcl2
    conv in (tierCVmPl33.base + _ + _) =>
      rw [BitVec.add_assoc]; simp only [BitVec.reduceAdd]
    wp_step; wp_step; wp_step
    wp_if hccmn
    · wp_step; wp_step; wp_step; wp_step
      have hcl4 := hcl3.of_keepsFrozen
        (Memory.keepsFrozen_mapZero_protNone _ mb (pageAlignUp rawLen))
      clear hcl3
      have hsys := tierCAllocatorVm_syscallRet_ok s0.tpidrEl0 mb errnoVal
      simp only [tierCAllocatorVmSyscallRetSpec, stackFrame,
        show (32 : Nat) = 8 * 4 by rfl, memRegion_cells _ 4 (by decide)] at hsys
      cells_unfold
      wp_call_block hsys ()
      clear hcl4
      have hle : mb.toNat ≤ 2^64 - 4096 := by omega
      have _hne1 : mb ≠ BitVec.allOnes 64 := by
        intro he
        rw [he] at hfit
        have hall : (BitVec.allOnes 64).toNat = 2^64 - 1 := by decide
        omega
      simp only [tierCAllocatorVmSyscallResult, tierCAllocatorVmErrnoResult, hle,
        ↓reduceIte, MallocngProcPreserved] at *
      have hp0 : m3.perm = s0.mem.perm := hm3.trans (hm2.trans hm1)
      have _hcan : s0.mem.canMap mb (pageAlignUp rawLen) = true := by
        simpa only [arm64_norm, Memory.canMap_congr hp0] using hcan
      have _hdelta := mappedDelta_one_step hp0
        (mappedDelta_mapZeroProtNone _ mb (pageAlignUp rawLen)) ‹_›
      have hp : ((m3.mapZero mb (pageAlignUp rawLen)).setPermNonFrozen
          mb (pageAlignUp rawLen) Perm.protNone).perm =
          ((s0.mem.mapZero mb (pageAlignUp rawLen)).setPermNonFrozen
            mb (pageAlignUp rawLen) Perm.protNone).perm := by
        funext a
        simp only [Memory.perm_setPermNonFrozen, Memory.perm_mapZero, hp0]
      have _hperm := Eq.trans
        ‹sf.mem.perm = ((m3.mapZero mb (pageAlignUp rawLen)).setPermNonFrozen
          mb (pageAlignUp rawLen) Perm.protNone).perm› hp
      have hrw3 : rwBytes m3 = rwBytes s0.mem := rwBytes_congr (congrFun hp0)
      have hrwf : rwBytes sf.mem = rwBytes ((m3.mapZero mb (pageAlignUp rawLen)).setPermNonFrozen
          mb (pageAlignUp rawLen) Perm.protNone) :=
        rwBytes_congr (congrFun ‹sf.mem.perm = ((m3.mapZero mb (pageAlignUp rawLen)).setPermNonFrozen
          mb (pageAlignUp rawLen) Perm.protNone).perm›)
      have _hphysical : sf.physMemAvail + rwBytes sf.mem =
          s0.physMemAvail + rwBytes s0.mem := by
        have hpf : sf.physMemAvail = s0.physMemAvail := by assumption
        rw [hrwf, hpf]
        simpa only [physPlusRw, arm64_norm, hrw3] using hphysical
      wp_done
    · exfalso
      have ht := congrArg BitVec.toNat hccmn
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at ht
      omega
  · intro hno R' hmR
    have hp0 : m3.perm = s0.mem.perm := hm3.trans (hm2.trans hm1)
    have hgap : ¬ MallocngHasGap m3 (pageAlignUp rawLen) := by
      rintro ⟨gap, hmin, hal, hfit, hmap⟩
      obtain ⟨base, hs⟩ := sanitizeMmapAddr_exists_of_gap
        (s0.oracle.mmap s0.oracleIdx) (pageAlignUp_pos_of_ne_zero (by omega))
        (pageAlignUp_mod_pageSize rawLen) hmin hal hfit hmap
      simp only [arm64_norm] at hno
      rw [hno] at hs
      contradiction
    exact Satisfies.pure_intro
      ⟨rfl, rfl, rfl, hp0, rfl, mappedDelta_of_perm_eq hp0,
        hgap⟩ (Satisfies.drop_left hmR)

def tierCAllocatorVmMmapDecommitSpec (tp addr : BitVec 64) (errnoVal : BitVec 32)
    (bs : List (BitVec 8)) (len : Nat) : Spec Unit where
  pre := fun _ s0 =>
    ⌜s0.tpidrEl0 = tp ∧ s0.readReg64 .x0 = addr ∧
      (s0.readReg64 .x1).toNat = len ∧
      s0.readReg32 .x2 = 0#32 ∧ s0.readReg32 .x3 = 0x32#32 ∧
      s0.readReg32 .x4 = BitVec.allOnes 32 ∧ s0.readReg64 .x5 = 0#64⌝ ∗
    stackFrame s0 64 ∗ ((tp - 0xa4#64) ↦₃₂ errnoVal) ∗
    (addr ↦ₛ bs) ∗ memMapped addr len
  post := fun _ s0 sf =>
    ⌜MallocngProcPreserved s0 sf ∧ sf.brk = s0.brk ∧ sf.readReg64 .x0 = addr ∧
      MallocngMappedDelta 0 0 s0.mem sf.mem ∧
      sf.mem.perm = (((s0.mem.unmapNonFrozen addr len).mapZero addr len).setPermNonFrozen
        addr len Perm.protNone).perm ∧ sf.physMemAvail = s0.physMemAvail + len ∧
      sf.physMemAvail + rwBytes sf.mem = s0.physMemAvail + rwBytes s0.mem⌝ ∗
    stackFrame s0 64 ∗ ((tp - 0xa4#64) ↦₃₂ errnoVal) ∗
    (addr ↦ₙ List.replicate len 0#8) ∗ memMapped addr len

private theorem countRw_congr {m1 m2 : Memory} (hp : m1.perm = m2.perm)
    (addr : BitVec 64) (n : Nat) : m1.countRw addr n = m2.countRw addr n := by
  induction n generalizing addr with
  | zero => rfl
  | succ n ih =>
    simp only [Memory.countRw, Memory.countPerm] at ih ⊢
    rw [hp, ih]

/-- The real MAP_FIXED decommit path calls VM-wait, releases physical backing
and retains the virtual reservation. Exact owned RW bytes justify the full
physical credit. This wrapper cannot OOM and needs no physical-memory reserve. -/
theorem tierCAllocatorVm_mmapDecommit_ok [RlpTierCHeapPlaced] (tp addr : BitVec 64)
    (errnoVal : BitVec 32) (bs : List (BitVec 8)) (len : Nat)
    (hbs : bs.length = len) (hpos : 0 < len) (hl : 4096 ∣ len)
    (hmin : 65536 ≤ addr.toNat) (ha : 4096 ∣ addr.toNat)
    (hfit : addr.toNat + len ≤ 2^48) :
    subroutine_ok (tierCVmPC33.rebase tierCVmPl33.base (fun _ => none)) tierCVmPl33.base
      (alloyRlpTierCHeapMultiLib.withCodeLoaded nestedMpl
        (tierCAllocatorVmMmapDecommitSpec tp addr errnoVal bs len)) := by
  suffices ht : subroutine_ok (tierCVmPC33.rebase tierCVmPl33.base (fun _ => none))
      ((tierCVmPC33.rebase tierCVmPl33.base (fun _ => none)).fnAddr "__mmap")
      (alloyRlpTierCHeapMultiLib.withCodeLoaded nestedMpl
        (tierCAllocatorVmMmapDecommitSpec tp addr errnoVal bs len)) by
    simpa only [Program.fnAddr_rebase, tierCVmPC33_fnOff_0x0, BitVec.add_zero] using ht
  simp only [tierCAllocatorVmMmapDecommitSpec, stackFrame,
    show (64 : Nat) = 8 * 8 by rfl, memRegion_cells _ 8 (by decide)]
  cells_unfold
  wp_entry
  subst tp addr
  have hown : s0.mem ⊨
      (s0.readReg64 (Reg.gpr 0#5)) ↦ₛ bs ∗
        memMapped (s0.readReg64 (Reg.gpr 0#5)) len ∗ R := by
    iterate 9 apply Satisfies.drop_left
    exact hpre
  have hreg := Satisfies.mono (sepConj_mono_left
    ((IsBlock.pointsToBytes _ bs).entails (IsBlock.memRegion _ _) fun _ _ => trivial)) hown
  rw [hbs] at hreg
  have hcnt := Satisfies.countRw_eq_of_memRegion hreg
  have hcl0 : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl _ := ‹_›
  wp_stp64_cl m1 hm1 hcl0 hcl1
  wp_step; wp_step; wp_step
  wp_stp64_cl m2 hm2 hcl1 hcl2
  wp_step; wp_step; wp_step; wp_step
  wp_if hhi
  · exfalso
    rw [BitVec.ult_iff_toNat_lt, BitVec.toNat_ofNat] at hhi
    omega
  wp_stp64_cl m3 hm3 hcl2 hcl3
  wp_step; wp_step; wp_step; wp_step
  wp_stp64_cl m4 hm4 hcl3 hcl4
  wp_step
  wp_call_block tierCAllocatorVm_vmWait_ok ()
  simp only [MallocngProcPreserved] at *
  have hcl5 : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl sf.mem := by
    rw [‹sf.mem = m4›]
    exact hcl4
  wp_steps
  refine SepWP.weaken_pre
    (P' := ((s0.readReg64 (Reg.gpr 0#5)) ↦ₛ bs) ∗ _) (by sep_frame) ?_
  refine tierC_step_svc_mmap_fixed_protNone_physical (len := len)
    (by wp_norm_lhs) (by simp [arm64_norm, *]) (by wp_close_fetch_cl)
    (by simp [arm64_norm]) (by simp [arm64_norm])
    (by simpa [arm64_norm] using ‹(s0.readReg64 (Reg.gpr 1#5)).toNat = len›)
    (by simp only [arm64_norm]) (by simp only [arm64_norm])
    (by simp [arm64_norm, *]) hbs hpos hl hmin ha hfit ?_
  intro hmap hphysical
  simp only [arm64_norm, ‹sf.mem = m4›] at hmap
  clear hcl0 hcl1 hcl2 hcl3 hcl4
  conv in (tierCVmPl33.base + _ + _) =>
    rw [BitVec.add_assoc]; simp only [BitVec.reduceAdd]
  wp_step; wp_step; wp_step
  wp_if hccmn
  · wp_step; wp_step; wp_step; wp_step
    have hcl6 := hcl5.of_keepsFrozen
      (Memory.keepsFrozen_mmapFixedProtNone _ (s0.readReg64 (Reg.gpr 0#5)) len)
    clear hcl5
    have hsys := tierCAllocatorVm_syscallRet_ok s0.tpidrEl0
      (s0.readReg64 (Reg.gpr 0#5)) errnoVal
    simp only [tierCAllocatorVmSyscallRetSpec, stackFrame,
      show (32 : Nat) = 8 * 4 by rfl, memRegion_cells _ 4 (by decide)] at hsys
    cells_unfold
    wp_call_block hsys ()
    clear hcl6
    have hle : (s0.readReg64 (Reg.gpr 0#5)).toNat ≤ 2^64 - 4096 := by omega
    simp only [tierCAllocatorVmSyscallResult, tierCAllocatorVmErrnoResult, hle,
      ↓reduceIte, MallocngProcPreserved] at *
    have hp0 : m4.perm = s0.mem.perm := hm4.trans (hm3.trans (hm2.trans hm1))
    have _hdelta := mappedDelta_zero_step hp0 (mappedDelta_mmapFixedProtNone hmap) ‹_›
    have hp :
        (((m4.unmapNonFrozen (s0.readReg64 (Reg.gpr 0#5)) len).mapZero
          (s0.readReg64 (Reg.gpr 0#5)) len).setPermNonFrozen
          (s0.readReg64 (Reg.gpr 0#5)) len Perm.protNone).perm =
        (((s0.mem.unmapNonFrozen (s0.readReg64 (Reg.gpr 0#5)) len).mapZero
          (s0.readReg64 (Reg.gpr 0#5)) len).setPermNonFrozen
          (s0.readReg64 (Reg.gpr 0#5)) len Perm.protNone).perm := by
      funext a
      simp only [Memory.perm_setPermNonFrozen, Memory.perm_mapZero,
        Memory.perm_unmapNonFrozen, hp0]
    have _hperm := Eq.trans
      ‹sf_1.mem.perm =
        (((m4.unmapNonFrozen (s0.readReg64 (Reg.gpr 0#5)) len).mapZero
          (s0.readReg64 (Reg.gpr 0#5)) len).setPermNonFrozen
          (s0.readReg64 (Reg.gpr 0#5)) len Perm.protNone).perm› hp
    have hc := (countRw_congr hp0 (s0.readReg64 (Reg.gpr 0#5)) len).trans hcnt
    simp only [hc] at *
    have hrw4 : rwBytes m4 = rwBytes s0.mem := rwBytes_congr (congrFun hp0)
    have hrwf : rwBytes sf_1.mem = rwBytes
        (((m4.unmapNonFrozen (s0.readReg64 (Reg.gpr 0#5)) len).mapZero
          (s0.readReg64 (Reg.gpr 0#5)) len).setPermNonFrozen
          (s0.readReg64 (Reg.gpr 0#5)) len Perm.protNone) :=
      rwBytes_congr (congrFun ‹sf_1.mem.perm =
        (((m4.unmapNonFrozen (s0.readReg64 (Reg.gpr 0#5)) len).mapZero
          (s0.readReg64 (Reg.gpr 0#5)) len).setPermNonFrozen
          (s0.readReg64 (Reg.gpr 0#5)) len Perm.protNone).perm›)
    have _hphysical : sf_1.physMemAvail + rwBytes sf_1.mem =
        s0.physMemAvail + rwBytes s0.mem := by
      have hmwait : sf.mem = m4 := by assumption
      have hpwait : sf.physMemAvail = s0.physMemAvail := by assumption
      have hpf : sf_1.physMemAvail = s0.physMemAvail + len := by assumption
      rw [hrwf, hpf]
      simpa only [physPlusRw, arm64_norm, hmwait, hpwait, hrw4, countRw_congr hp0, hcnt] using hphysical
    wp_done
  · exfalso
    have hn : s0.readReg64 (Reg.gpr 0#5) ≠ 0#64 := by
      intro he
      rw [he, BitVec.toNat_ofNat] at hmin
      omega
    simp only [hn, ↓reduceIte] at hccmn
    exact hccmn trivial

def tierCAllocatorVmMmapRejectSpec (tp offset : BitVec 64) (errnoVal : BitVec 32)
    (rawLen : Nat) : Spec Unit where
  pre := fun _ s0 =>
    ⌜s0.tpidrEl0 = tp ∧ s0.readReg64 .x5 = offset ∧
      (s0.readReg64 .x1).toNat = rawLen⌝ ∗
    stackFrame s0 64 ∗ ((tp - 0xa4#64) ↦₃₂ errnoVal)
  post := fun _ s0 sf =>
    ⌜MallocngProcPreserved s0 sf ∧ sf.brk = s0.brk ∧
      sf.mem.perm = s0.mem.perm ∧ sf.physMemAvail = s0.physMemAvail ∧
      sf.readReg64 .x0 = BitVec.allOnes 64⌝ ∗
    stackFrame s0 64 ∗
      ((tp - 0xa4#64) ↦₃₂ (if offset &&& 4095#64 = 0#64 then 12#32 else 22#32))

/-- Both wrapper-local rejections precede any SVC. Misaligned offsets have
EINVAL priority over oversized lengths, regardless of the other arguments. -/
theorem tierCAllocatorVm_mmapReject_ok [RlpTierCHeapPlaced] (tp offset : BitVec 64)
    (errnoVal : BitVec 32) (rawLen : Nat)
    (hbad : offset &&& 4095#64 ≠ 0#64 ∨ 2^63 - 2 < rawLen) :
    subroutine_ok (tierCVmPC33.rebase tierCVmPl33.base (fun _ => none)) tierCVmPl33.base
      (alloyRlpTierCHeapMultiLib.withCodeLoaded nestedMpl
        (tierCAllocatorVmMmapRejectSpec tp offset errnoVal rawLen)) := by
  suffices ht : subroutine_ok (tierCVmPC33.rebase tierCVmPl33.base (fun _ => none))
      ((tierCVmPC33.rebase tierCVmPl33.base (fun _ => none)).fnAddr "__mmap")
      (alloyRlpTierCHeapMultiLib.withCodeLoaded nestedMpl
        (tierCAllocatorVmMmapRejectSpec tp offset errnoVal rawLen)) by
    simpa only [Program.fnAddr_rebase, tierCVmPC33_fnOff_0x0, BitVec.add_zero] using ht
  simp only [tierCAllocatorVmMmapRejectSpec, stackFrame,
    show (64 : Nat) = 8 * 8 by rfl, memRegion_cells _ 8 (by decide)]
  cells_unfold
  wp_entry
  subst tp offset
  have hcl0 : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl _ := ‹_›
  wp_stp64_cl m1 hm1 hcl0 hcl1
  wp_step; wp_step; wp_step
  wp_if hoff
  · simp only [hoff, ↓reduceIte]
    wp_step
    wp_call_block tierCAllocatorVm_errno_ok ()
    simp only [MallocngProcPreserved] at *
    have hcl2 : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl sf.mem := by
      rw [‹sf.mem = m1›]
      exact hcl1
    wp_step
    wp_str32_cl m2 hm2 hcl2 hcl3
    wp_steps
    have _hp : m2.perm = s0.mem.perm := by
      rw [‹sf.mem = m1›] at hm2
      exact hm2.trans hm1
    wp_done
  · have hlen : 2^63 - 2 < rawLen := hbad.resolve_left (by simpa using hoff)
    simp only [hoff, ↓reduceIte]
    wp_stp64_cl m2 hm2 hcl1 hcl2
    wp_step; wp_step; wp_step; wp_step
    wp_if hhi
    · wp_step
      wp_call_block tierCAllocatorVm_errno_ok ()
      simp only [MallocngProcPreserved] at *
      have hcl3 : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl sf.mem := by
        rw [‹sf.mem = m2›]
        exact hcl2
      wp_step
      wp_str32_cl m3 hm3 hcl3 hcl4
      wp_steps
      have _hp : m3.perm = s0.mem.perm := by
        rw [‹sf.mem = m2›] at hm3
        exact hm3.trans (hm2.trans hm1)
      wp_done
    · exfalso
      apply hhi
      rw [BitVec.ult_iff_toNat_lt, BitVec.toNat_ofNat]
      omega

theorem tierCAllocatorVm_mmap_sxtw (v : BitVec 32) :
    v.zeroExtend 64 >>> 0 &&& 4294967295#64 |||
      (if (v.zeroExtend 64).getLsbD 31 = true then 18446744073709551615#64 else 0#64) &&&
        18446744069414584320#64 = v.signExtend 64 := by
  bv_slice

/-- Exact anonymous-map permissions discharge the pointwise upgrade
obligation for any dynamic cover, without inferring it from mapped-delta. -/
theorem tierCAllocatorVm_mmapRw_upgrade {s0 sf : State} {base : BitVec 64} {len : Nat}
    (hp : sf.mem.perm = (s0.mem.mapZero base len).perm)
    (ivs : List (BitVec 64 × Nat)) : HeapRwUpgrade s0.mem sf.mem ivs := by
  intro a hm hr
  apply heapRwUpgrade_mapZero s0.mem base len ivs a hm
  simpa only [← hp] using hr

theorem tierCAllocatorVm_mmapReserve_upgrade {s0 sf : State} {base : BitVec 64} {len : Nat}
    (hp : sf.mem.perm = ((s0.mem.mapZero base len).setPermNonFrozen
      base len Perm.protNone).perm)
    (ivs : List (BitVec 64 × Nat)) : HeapRwUpgrade s0.mem sf.mem ivs := by
  intro a hm hr
  apply heapRwUpgrade_mapZero s0.mem base len ivs a hm
  rw [hp, Memory.perm_setPermNonFrozen] at hr
  split at hr
  · contradiction
  · exact hr

theorem tierCAllocatorVm_mmapDecommit_upgrade {s0 sf : State} {base : BitVec 64} {len : Nat}
    (hp : sf.mem.perm = (((s0.mem.unmapNonFrozen base len).mapZero base len).setPermNonFrozen
      base len Perm.protNone).perm)
    (ivs : List (BitVec 64 × Nat)) : HeapRwUpgrade s0.mem sf.mem ivs := by
  intro a _ hr
  apply Or.inl
  simp only [hp, Memory.perm_setPermNonFrozen, Memory.perm_mapZero,
    Memory.perm_unmapNonFrozen] at hr
  generalize (a - base).toNat = off at hr
  by_cases hi : off < len <;> cases hp0 : s0.mem.perm a with
  | none => simp [hi, hp0, Perm.rw, Perm.protNone, Perm.frozen, Perm.rwx] at hr
  | some p =>
    rcases p with ⟨r, w, x, lazyFree, anon⟩
    cases r <;> cases w <;> cases x <;>
      simp [hi, hp0, Perm.rw, Perm.protNone, Perm.frozen, Perm.rwx] at hr ⊢ <;> exact hr

/-- Actual anonymous-path entry-to-SVC execution. No allocation, ownership
of a future mapping, positive length, errno cell or physical reserve is
assumed merely to reach the syscall with the allocator policy. -/
theorem tierCAllocatorVm_mmap_toSvc [RlpTierCHeapPlaced] (s0 : State)
    (hint : BitVec 64) (prot : BitVec 32) (rawLen : Nat)
    (hcl0 : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem)
    (hpc : s0.pc = tierCVmPl33.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx0 : s0.readReg64 .x0 = hint)
    (hx1 : (s0.readReg64 .x1).toNat = rawLen) (hx2 : s0.readReg32 .x2 = prot)
    (hx3 : s0.readReg32 .x3 = 0x22#32) (hx5 : s0.readReg64 .x5 = 0#64)
    (hmax : rawLen ≤ 2^63 - 2) :
    SepWP (tierCVmPC33.rebase tierCVmPl33.base (fun _ => none)) (tierCVmPl33.base + 76#64)
      s0 (stackFrame s0 64)
      (sepPost (fun sf =>
        HeapAllocSvcState sf ∧ sf.readReg64 .x0 = hint ∧
        (sf.readReg64 .x1).toNat = rawLen ∧ sf.readReg64 .x2 = prot.signExtend 64 ∧
        sf.readReg64 .x3 = 0x22#64 ∧
        sf.readReg64 .x4 = (s0.readReg32 .x4).signExtend 64 ∧
        sf.readReg64 .x5 = 0#64 ∧ sf.sp = s0.sp - 64#64 ∧
        sf.mem.perm = s0.mem.perm ∧ sf.physMemAvail = s0.physMemAvail)
        (((s0.sp - 64#64) ↦₆₄ s0.readReg64 .fp) ∗
          ((s0.sp - 56#64) ↦₆₄ s0.readReg64 .lr) ∗
          ((s0.sp - 48#64) ↦₆₄ s0.readReg64 .x19) ∗
          ((s0.sp - 40#64) ↦₆₄ s0.readReg64 .x20) ∗
          ((s0.sp - 32#64) ↦₆₄ s0.readReg64 .x21) ∗
          ((s0.sp - 24#64) ↦₆₄ s0.readReg64 .x22) ∗
          memRegion (s0.sp - 16#64) 16)) := by
  simp only [Reg.x0, Reg.x1, Reg.x2, Reg.x3, Reg.x5] at hx0 hx1 hx2 hx3 hx5
  simp only [arm64_norm] at hx2 hx3
  subst hint
  simp only [HeapAllocSvcState, SYS_BRK, SYS_MUNMAP, SYS_MREMAP, SYS_MMAP,
    SYS_MPROTECT, SYS_MADVISE, MMAP_PROT_RW, stackFrame,
    show (64 : Nat) = 8 * 8 by rfl, show (16 : Nat) = 8 * 2 by rfl,
    memRegion_cells _ 8 (by decide), memRegion_cells _ 2 (by decide)]
  cells_unfold
  iterate 8 (apply SepWP.exists_left; intro)
  wp_stp64_cl m1 hm1 hcl0 hcl1
  wp_step; wp_step; wp_step
  wp_stp64_cl m2 hm2 hcl1 hcl2
  wp_step; wp_step; wp_step; wp_step
  wp_if hhi
  · exfalso
    rw [BitVec.ult_iff_toNat_lt, BitVec.toNat_ofNat] at hhi
    omega
  wp_stp64_cl m3 hm3 hcl2 hcl3
  wp_steps
  have hp : m3.perm = s0.mem.perm := hm3.trans (hm2.trans hm1)
  apply SepWP.done (by simp [arm64_norm]) (by simp [arm64_norm, hrun])
  constructor
  · simp [arm64_norm, hx1, hx5, hp]
    constructor
    · simpa using tierCAllocatorVm_mmap_sxtw prot
    · simpa [arm64_norm] using tierCAllocatorVm_mmap_sxtw (s0.readReg32 .x4)
  · sep_frame

end CaseStudies.AlloyRlp.Proofs
