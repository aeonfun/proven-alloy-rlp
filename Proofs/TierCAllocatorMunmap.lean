module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorMprotect
public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorMunmapStep

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib ProofLib.ProgramReflection ProofLib.GenPlacedFetches
open VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

gen_block_fetches tierCVm 32 alloyRlpTierCHeapMultiLib RlpTierCHeapPlaced 1 rebase rho sub [0 → 0]
gen_block_fetches tierCVm 37 alloyRlpTierCHeapMultiLib RlpTierCHeapPlaced 14 rebase rho sub [0 → 52]

def tierCAllocatorVmVmWaitCharSyms := sym_chars_of% tierCVmProg32
theorem tierCAllocatorVmVmWaitSyms_eq :
    tierCVmLib32.text.symbols = toStringSymbols tierCAllocatorVmVmWaitCharSyms := rfl
theorem tierCAllocatorVmVmWaitSyms_fresh :
    allFreshCharSymbols tierCAllocatorVmVmWaitCharSyms = true := by decide
gen_placed_fnOffs tierCVmPC32 tierCVmLib32 tierCAllocatorVmVmWaitCharSyms
  tierCAllocatorVmVmWaitSyms_eq tierCAllocatorVmVmWaitSyms_fresh

def tierCAllocatorVmMunmapCharSyms := sym_chars_of% tierCVmProg37
theorem tierCAllocatorVmMunmapSyms_eq :
    tierCVmLib37.text.symbols = toStringSymbols tierCAllocatorVmMunmapCharSyms := rfl
theorem tierCAllocatorVmMunmapSyms_fresh :
    allFreshCharSymbols tierCAllocatorVmMunmapCharSyms = true := by decide
gen_placed_fnOffs tierCVmPC37 tierCVmLib37 tierCAllocatorVmMunmapCharSyms
  tierCAllocatorVmMunmapSyms_eq tierCAllocatorVmMunmapSyms_fresh

@[simp, arm64_norm, wp_norm] theorem tierCAllocatorVm_munmap_vmWait [RlpTierCHeapPlaced] :
    tierCVmPl37.base + 20#64 +
      (tierCVmPl37.ρ "__vm_wait" - tierCVmPl37.base - 20#64) = tierCVmPl32.base := by
  have hl : lookupBlockSym "__vm_wait" alloyRlpTierCHeapMultiLib.blocks =
      some (32, 0) := by decide
  have ha : tierCVmPl37.ρ "__vm_wait" = tierCVmPl32.base := by
    simp [tierCVmPl37, tierCVmPl32, MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, hl]
  rw [ha]
  bv_arith

@[simp, arm64_norm, wp_norm] theorem tierCAllocatorVm_munmap_syscallRet [RlpTierCHeapPlaced] :
    tierCVmPl37.base + 40#64 +
      (tierCVmPl37.ρ "__syscall_ret" - tierCVmPl37.base - 40#64) = tierCVmPl34.base := by
  have hl : lookupBlockSym "__syscall_ret" alloyRlpTierCHeapMultiLib.blocks =
      some (34, 0) := by decide
  have ha : tierCVmPl37.ρ "__syscall_ret" = tierCVmPl34.base := by
    simp [tierCVmPl37, tierCVmPl34, MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, hl]
  rw [ha]
  bv_arith

def tierCAllocatorVmVmWaitSpec : Spec Unit where
  pre := fun _ _ => emp
  post := fun _ s0 sf =>
    ⌜MallocngProcPreserved s0 sf ∧ sf.brk = s0.brk ∧
      sf.mem = s0.mem ∧ sf.mem.perm = s0.mem.perm ∧
      sf.physMemAvail = s0.physMemAvail⌝

/-- The actual stock single-threaded VM-wait leaf is just RET. -/
theorem tierCAllocatorVm_vmWait_ok [RlpTierCHeapPlaced] :
    subroutine_ok (tierCVmPC32.rebase tierCVmPl32.base (fun _ => none)) tierCVmPl32.base
      (alloyRlpTierCHeapMultiLib.withCodeLoaded nestedMpl tierCAllocatorVmVmWaitSpec) := by
  suffices ht : subroutine_ok (tierCVmPC32.rebase tierCVmPl32.base (fun _ => none))
      ((tierCVmPC32.rebase tierCVmPl32.base (fun _ => none)).fnAddr "__vm_wait")
      (alloyRlpTierCHeapMultiLib.withCodeLoaded nestedMpl tierCAllocatorVmVmWaitSpec) by
    simpa only [Program.fnAddr_rebase, tierCVmPC32_fnOff_0x0, BitVec.add_zero] using ht
  wp_entry
  wp_steps
  wp_done

def tierCAllocatorVmMunmapSpec (addr : BitVec 64) (rawLen : Nat) : Spec Unit where
  pre := fun _ s0 =>
    ⌜s0.readReg64 .x0 = addr ∧ (s0.readReg64 .x1).toNat = rawLen⌝ ∗
    stackFrame s0 64 ∗
    memRegion addr (pageAlignUp rawLen) ∗ memMapped addr (pageAlignUp rawLen)
  post := fun _ s0 sf =>
    ⌜MallocngProcPreserved s0 sf ∧ sf.brk = s0.brk ∧ sf.readReg64 .x0 = 0#64 ∧
      MallocngMappedDelta 0 0 s0.mem sf.mem ∧
      sf.mem.perm = (s0.mem.unmapNonFrozen addr (pageAlignUp rawLen)).perm ∧
      sf.physMemAvail = s0.physMemAvail + s0.mem.countRw addr (pageAlignUp rawLen) ∧
      (∀ a, (a - addr).toNat < pageAlignUp rawLen → sf.mem.perm a = none) ∧
      sf.physMemAvail + rwBytes sf.mem = s0.physMemAvail + rwBytes s0.mem⌝ ∗
    stackFrame s0 64

private theorem countRw_congr {m1 m2 : Memory} (hp : m1.perm = m2.perm)
    (addr : BitVec 64) (n : Nat) : m1.countRw addr n = m2.countRw addr n := by
  induction n generalizing addr with
  | zero => rfl
  | succ n ih =>
    simp only [Memory.countRw, Memory.countPerm] at ih ⊢
    rw [hp, ih]

/-- Execute the real musl release wrapper, VM-wait and syscall-return calls
through RET using only the extracted RLP loading premise. Raw lengths need not
be page-aligned. Ownership of the entire rounded range is consumed; no OOM,
errno cell or allocation-success hypothesis is needed. The exact physical
credit counts RW bytes, not merely the virtual length of the released range. -/
theorem tierCAllocatorVm_munmap_ok [RlpTierCHeapPlaced] (addr : BitVec 64) (rawLen : Nat)
    (hpos : 0 < rawLen) (hal : 4096 ∣ addr.toNat)
    (hfit : addr.toNat + pageAlignUp rawLen ≤ 2^48) :
    subroutine_ok (tierCVmPC37.rebase tierCVmPl37.base (fun _ => none)) tierCVmPl37.base
      (alloyRlpTierCHeapMultiLib.withCodeLoaded nestedMpl
        (tierCAllocatorVmMunmapSpec addr rawLen)) := by
  suffices ht : subroutine_ok (tierCVmPC37.rebase tierCVmPl37.base (fun _ => none))
      ((tierCVmPC37.rebase tierCVmPl37.base (fun _ => none)).fnAddr "__munmap")
      (alloyRlpTierCHeapMultiLib.withCodeLoaded nestedMpl
        (tierCAllocatorVmMunmapSpec addr rawLen)) by
    simpa only [Program.fnAddr_rebase, tierCVmPC37_fnOff_0x0, BitVec.add_zero] using ht
  simp only [tierCAllocatorVmMunmapSpec, stackFrame,
    show (64 : Nat) = 8 * 8 by rfl, memRegion_cells _ 8 (by decide)]
  cells_unfold
  wp_entry
  subst addr
  have hown : s0.mem ⊨
      memRegion (s0.readReg64 (Reg.gpr 0#5)) (pageAlignUp rawLen) ∗
        memMapped (s0.readReg64 (Reg.gpr 0#5)) (pageAlignUp rawLen) ∗ R := by
    iterate 8 apply Satisfies.drop_left
    exact hpre
  have howned : ∀ a, (a - s0.readReg64 (Reg.gpr 0#5)).toNat < pageAlignUp rawLen →
      s0.mem.perm a = some Perm.rw := by
    intro a ha
    exact (IsBlock.memRegion
      (s0.readReg64 (Reg.gpr 0#5)) (pageAlignUp rawLen)).perm_rw hown ha
  have hcl0 : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl _ := ‹_›
  wp_stp64_cl m1 hm1 hcl0 hcl1
  wp_step
  wp_stp64_cl m2 hm2 hcl1 hcl2
  wp_steps
  wp_call_block tierCAllocatorVm_vmWait_ok ()
  simp only [MallocngProcPreserved] at *
  have hsys := tierCAllocatorVm_syscallZero_ok
  simp only [tierCAllocatorVmSyscallZeroSpec, stackFrame,
    show (32 : Nat) = 8 * 4 by rfl, memRegion_cells _ 4 (by decide)] at hsys
  cells_unfold
  wp_steps
  have hcl3 : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl sf.mem := by
    rw [‹sf.mem = m2›]
    exact hcl2
  refine SepWP.weaken_pre
    (P' := memRegion (s0.readReg64 (Reg.gpr 0#5)) (pageAlignUp rawLen) ∗
      memMapped (s0.readReg64 (Reg.gpr 0#5)) (pageAlignUp rawLen) ∗ _)
    (by sep_frame) ?_
  refine tierC_step_svc_munmap_physical
    (by wp_norm_lhs) (by simp [arm64_norm, *]) (by wp_close_fetch_cl)
    (by simp [arm64_norm]) (by simp [arm64_norm])
    (by simpa [arm64_norm] using ‹_›) hpos hal hfit ?_
  intro hphysical
  clear hcl0 hcl1 hcl2
  conv in (tierCVmPl37.base + _ + _) =>
    rw [BitVec.add_assoc]; simp only [BitVec.reduceAdd]
  wp_step
  have hcl4 := hcl3.of_keepsFrozen
    (Memory.keepsFrozen_unmapNonFrozen _
      (s0.readReg64 (Reg.gpr 0#5)) (pageAlignUp rawLen))
  clear hcl3
  wp_call_block hsys ()
  clear hcl4
  simp only [MallocngProcPreserved] at *
  wp_steps
  have hp0 : m2.perm = s0.mem.perm := hm2.trans hm1
  have _hdelta := mappedDelta_zero_step hp0
    (mappedDelta_unmapNonFrozen _ (s0.readReg64 (Reg.gpr 0#5)) (pageAlignUp rawLen)) ‹_›
  have hp :
      (m2.unmapNonFrozen (s0.readReg64 (Reg.gpr 0#5)) (pageAlignUp rawLen)).perm =
      (s0.mem.unmapNonFrozen (s0.readReg64 (Reg.gpr 0#5)) (pageAlignUp rawLen)).perm := by
    funext a
    simp only [Memory.perm_unmapNonFrozen, hp0]
  have _hperm := Eq.trans
    ‹sf_1.mem.perm =
      (m2.unmapNonFrozen (s0.readReg64 (Reg.gpr 0#5)) (pageAlignUp rawLen)).perm› hp
  have hc := countRw_congr hp0 (s0.readReg64 (Reg.gpr 0#5)) (pageAlignUp rawLen)
  simp only [hc] at *
  have _hunmapped : ∀ a,
      (a - s0.readReg64 (Reg.gpr 0#5)).toNat < pageAlignUp rawLen →
      sf_1.mem.perm a = none := by
    intro a ha
    rw [_hperm, Memory.perm_unmapNonFrozen, howned a ha]
    simp only [decide_eq_true ha, show (some Perm.rw).frozen = false from rfl,
      Bool.not_false, Bool.and_self, ↓reduceIte]
  simp only [_hperm] at _hunmapped
  have hrw2 : rwBytes m2 = rwBytes s0.mem := rwBytes_congr (congrFun hp0)
  have hrwf : rwBytes sf_1.mem =
      rwBytes (m2.unmapNonFrozen (s0.readReg64 (Reg.gpr 0#5)) (pageAlignUp rawLen)) :=
    rwBytes_congr (congrFun ‹sf_1.mem.perm = (m2.unmapNonFrozen _ (pageAlignUp rawLen)).perm›)
  simp only [physPlusRw, arm64_norm] at hphysical
  have _hphysical : sf_1.physMemAvail + rwBytes sf_1.mem =
      s0.physMemAvail + rwBytes s0.mem := by
    have hpwait : sf.physMemAvail = s0.physMemAvail := by assumption
    have hmwait : sf.mem = m2 := by assumption
    have hpf : sf_1.physMemAvail =
        s0.physMemAvail + s0.mem.countRw (s0.readReg64 (Reg.gpr 0#5)) (pageAlignUp rawLen) := by assumption
    rw [hrwf, hpf]
    simpa only [hmwait, hpwait, hrw2, countRw_congr hp0] using hphysical
  wp_done

/-- Exact permissions suffice for the dynamic upgrade invariant under any
cover. Releasing memory cannot promote a previously non-RW byte. -/
theorem tierCAllocatorVm_munmap_upgrade {s0 sf : State} {addr : BitVec 64} {rawLen : Nat}
    (hp : sf.mem.perm = (s0.mem.unmapNonFrozen addr (pageAlignUp rawLen)).perm)
    (ivs : List (BitVec 64 × Nat)) : HeapRwUpgrade s0.mem sf.mem ivs := by
  intro a hm hr
  apply heapRwUpgrade_unmapNonFrozen s0.mem addr (pageAlignUp rawLen) ivs a hm
  simpa only [← hp] using hr

/-- A completely released, non-frozen dynamic interval may be retired, even
if it overlaps intervals still being tracked. This is a pointwise no-orphan
result, not an inference of ownership from mapped-delta. -/
theorem tierCAllocatorVm_munmap_retire {s0 sf : State} {addr : BitVec 64} {rawLen : Nat}
    (hp : sf.mem.perm = (s0.mem.unmapNonFrozen addr (pageAlignUp rawLen)).perm)
    (hfree : ∀ a, (a - addr).toNat < pageAlignUp rawLen → sf.mem.perm a = none)
    (ivs : List (BitVec 64 × Nat)) :
    MallocngNoOrphanMappings ((addr, pageAlignUp rawLen) :: ivs) ivs s0.mem sf.mem := by
  intro a hm ha
  by_cases hin : (a - addr).toNat < pageAlignUp rawLen
  · rw [hfree a hin] at hm
    contradiction
  · rw [hp, Memory.perm_unmapNonFrozen] at hm
    simp only [decide_eq_false hin, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hm
    rcases ha with hn | ⟨iv, hiv, hrange⟩
    · rw [hn] at hm
      contradiction
    · rcases List.mem_cons.mp hiv with he | he
      · subst iv
        exact False.elim (hin hrange)
      · exact ⟨iv, he, hrange⟩

/-- The actual prefix, including BL/RET through VM-wait, reaches the standard
munmap SVC with the original raw (not rounded) length. Only the wrapper's
32-byte saved frame is touched before that SVC. -/
theorem tierCAllocatorVm_munmap_toSvc [RlpTierCHeapPlaced] (s0 : State)
    (addr : BitVec 64) (rawLen : Nat)
    (hpc : s0.pc = tierCVmPl37.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hcl0 : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem)
    (hx0 : s0.readReg64 .x0 = addr) (hx1 : (s0.readReg64 .x1).toNat = rawLen) :
    SepWP (tierCVmPC37.rebase tierCVmPl37.base (fun _ => none)) (tierCVmPl37.base + 36#64)
      s0 (stackFrame s0 32)
      (sepPost (fun sf =>
        HeapAllocSvcState sf ∧ sf.readReg64 .x0 = addr ∧
        (sf.readReg64 .x1).toNat = rawLen ∧
        sf.mem.perm = s0.mem.perm ∧ sf.physMemAvail = s0.physMemAvail ∧
        sf.sp = s0.sp - 32#64 ∧ MallocngProcPreserved s0 sf)
        (((s0.sp - 32#64) ↦₆₄ s0.readReg64 .fp) ∗
          ((s0.sp - 24#64) ↦₆₄ s0.readReg64 .lr) ∗
          ((s0.sp - 16#64) ↦₆₄ s0.readReg64 .x19) ∗
          ((s0.sp - 8#64) ↦₆₄ s0.readReg64 .x20))) := by
  simp only [Reg.x0, Reg.x1] at hx0 hx1
  subst addr
  simp only [stackFrame, show (32 : Nat) = 8 * 4 by rfl,
    memRegion_cells _ 4 (by decide)]
  cells_unfold
  apply SepWP.exists_left; intro w0
  apply SepWP.exists_left; intro w1
  apply SepWP.exists_left; intro w2
  apply SepWP.exists_left; intro w3
  wp_stp64_cl m1 hm1 hcl0 hcl1
  wp_step
  wp_stp64_cl m2 hm2 hcl1 hcl2
  wp_steps
  wp_call_block tierCAllocatorVm_vmWait_ok ()
  simp only [MallocngProcPreserved] at *
  wp_steps
  have hp := Eq.trans ‹sf.mem.perm = m2.perm› (hm2.trans hm1)
  refine SepWP.done (by wp_norm_lhs) (by simp [arm64_norm, *]) ⟨?_, ?_⟩
  · simp [HeapAllocSvcState, SYS_BRK, SYS_MUNMAP, SYS_MREMAP, SYS_MMAP,
      SYS_MPROTECT, SYS_MADVISE, MMAP_PROT_RW, arm64_norm, *]
  · sep_frame

end CaseStudies.AlloyRlp.Proofs
