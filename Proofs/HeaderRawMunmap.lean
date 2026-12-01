module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawSyscallRet

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 Arm64.Obj ProofLib ProofLib.ProgramReflection ProofLib.GenPlacedFetches
open VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

gen_block_fetches raw 32 alloyRlpTierCHeapMultiLib RlpRawPlaced 1 rebase rho sub [0 → 0]
gen_block_fetches raw 37 alloyRlpTierCHeapMultiLib RlpRawPlaced 14 rebase rho sub [0 → 52]

def rawAllocatorVmWaitCharSyms := sym_chars_of% rawProg32
theorem rawAllocatorVmWaitSyms_eq :
    rawLib32.text.symbols = toStringSymbols rawAllocatorVmWaitCharSyms := rfl
theorem rawAllocatorVmWaitSyms_fresh :
    allFreshCharSymbols rawAllocatorVmWaitCharSyms = true := by decide
gen_placed_fnOffs rawPC32 rawLib32 rawAllocatorVmWaitCharSyms
  rawAllocatorVmWaitSyms_eq rawAllocatorVmWaitSyms_fresh

def rawAllocatorMunmapCharSyms := sym_chars_of% rawProg37
theorem rawAllocatorMunmapSyms_eq :
    rawLib37.text.symbols = toStringSymbols rawAllocatorMunmapCharSyms := rfl
theorem rawAllocatorMunmapSyms_fresh :
    allFreshCharSymbols rawAllocatorMunmapCharSyms = true := by decide
gen_placed_fnOffs rawPC37 rawLib37 rawAllocatorMunmapCharSyms
  rawAllocatorMunmapSyms_eq rawAllocatorMunmapSyms_fresh

@[simp, arm64_norm, wp_norm] theorem rawAllocator_munmap_vmWait [RlpRawPlaced] :
    rawPl37.base + 20#64 +
      (rawPl37.ρ "__vm_wait" - rawPl37.base - 20#64) = rawPl32.base := by
  have hl : lookupBlockSym "__vm_wait" alloyRlpTierCHeapMultiLib.blocks =
      some (32, 0) := by decide
  have ha : rawPl37.ρ "__vm_wait" = rawPl32.base := by
    simp [rawPl37, rawPl32, MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, hl]
  rw [ha]
  bv_arith

@[simp, arm64_norm, wp_norm] theorem rawAllocator_munmap_syscallRet [RlpRawPlaced] :
    rawPl37.base + 40#64 +
      (rawPl37.ρ "__syscall_ret" - rawPl37.base - 40#64) = rawPl34.base := by
  have hl : lookupBlockSym "__syscall_ret" alloyRlpTierCHeapMultiLib.blocks =
      some (34, 0) := by decide
  have ha : rawPl37.ρ "__syscall_ret" = rawPl34.base := by
    simp [rawPl37, rawPl34, MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, hl]
  rw [ha]
  bv_arith

def rawAllocatorVmWaitSpec : Spec Unit where
  pre := fun _ _ => emp
  post := fun _ s0 sf =>
    ⌜MallocngProcPreserved s0 sf ∧ sf.brk = s0.brk ∧
      sf.mem = s0.mem ∧ sf.mem.perm = s0.mem.perm ∧
      sf.physMemAvail = s0.physMemAvail⌝

/-- The actual stock single-threaded VM-wait leaf is just RET. -/
theorem rawAllocator_vmWait_ok [RlpRawPlaced] :
    subroutine_ok (rawPC32.rebase rawPl32.base (fun _ => none)) rawPl32.base
      (alloyRlpTierCHeapMultiLib.withCodeLoaded rawMpl rawAllocatorVmWaitSpec) := by
  suffices ht : subroutine_ok (rawPC32.rebase rawPl32.base (fun _ => none))
      ((rawPC32.rebase rawPl32.base (fun _ => none)).fnAddr "__vm_wait")
      (alloyRlpTierCHeapMultiLib.withCodeLoaded rawMpl rawAllocatorVmWaitSpec) by
    simpa only [Program.fnAddr_rebase, rawPC32_fnOff_0x0, BitVec.add_zero] using ht
  wp_entry
  wp_steps
  wp_done

def rawAllocatorMunmapSpec (addr : BitVec 64) (rawLen : Nat) : Spec Unit where
  pre := fun _ s0 =>
    ⌜s0.readReg64 .x0 = addr ∧ (s0.readReg64 .x1).toNat = rawLen⌝ ∗
    stackFrame s0 64 ∗
    memRegion addr (pageAlignUp rawLen) ∗ memMapped addr (pageAlignUp rawLen)
  post := fun _ s0 sf =>
    ⌜MallocngProcPreserved s0 sf ∧ sf.brk = s0.brk ∧ sf.readReg64 .x0 = 0#64 ∧
      MallocngMappedDelta 0 0 s0.mem sf.mem ∧
      sf.mem.perm = (s0.mem.unmapNonFrozen addr (pageAlignUp rawLen)).perm ∧
      sf.physMemAvail = s0.physMemAvail + s0.mem.countRw addr (pageAlignUp rawLen) ∧
      (∀ a, (a - addr).toNat < pageAlignUp rawLen → sf.mem.perm a = none)⌝ ∗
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
theorem rawAllocator_munmap_ok [RlpRawPlaced] (addr : BitVec 64) (rawLen : Nat)
    (hpos : 0 < rawLen) (hal : 4096 ∣ addr.toNat)
    (hfit : addr.toNat + pageAlignUp rawLen ≤ 2^48) :
    subroutine_ok (rawPC37.rebase rawPl37.base (fun _ => none)) rawPl37.base
      (alloyRlpTierCHeapMultiLib.withCodeLoaded rawMpl
        (rawAllocatorMunmapSpec addr rawLen)) := by
  suffices ht : subroutine_ok (rawPC37.rebase rawPl37.base (fun _ => none))
      ((rawPC37.rebase rawPl37.base (fun _ => none)).fnAddr "__munmap")
      (alloyRlpTierCHeapMultiLib.withCodeLoaded rawMpl
        (rawAllocatorMunmapSpec addr rawLen)) by
    simpa only [Program.fnAddr_rebase, rawPC37_fnOff_0x0, BitVec.add_zero] using ht
  simp only [rawAllocatorMunmapSpec, stackFrame,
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
  have hcl0 : alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl _ := ‹_›
  wp_stp64_cl m1 hm1 hcl0 hcl1
  wp_step
  wp_stp64_cl m2 hm2 hcl1 hcl2
  wp_steps
  wp_call_block rawAllocator_vmWait_ok ()
  simp only [MallocngProcPreserved] at *
  have hsys := rawAllocator_syscallZero_ok
  simp only [rawAllocatorSyscallZeroSpec, stackFrame,
    show (32 : Nat) = 8 * 4 by rfl, memRegion_cells _ 4 (by decide)] at hsys
  cells_unfold
  wp_steps
  have hcl3 : alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl sf.mem := by
    rw [‹sf.mem = m2›]
    exact hcl2
  refine SepWP.weaken_pre
    (P' := memRegion (s0.readReg64 (Reg.gpr 0#5)) (pageAlignUp rawLen) ∗
      memMapped (s0.readReg64 (Reg.gpr 0#5)) (pageAlignUp rawLen) ∗ _)
    (by sep_frame) ?_
  refine step_svc_munmap_rawLen mallocngSvcValid_standard
    (by wp_norm_lhs) (by simp [arm64_norm, *]) (by wp_close_fetch_cl)
    (by simp [arm64_norm]) (by simp [arm64_norm])
    (by simpa [arm64_norm] using ‹_›) hpos hal hfit ?_
  clear hcl0 hcl1 hcl2
  conv in (rawPl37.base + _ + _) =>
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
  wp_done

/-- Exact permissions suffice for the dynamic upgrade invariant under any
cover. Releasing memory cannot promote a previously non-RW byte. -/
theorem rawAllocator_munmap_upgrade {s0 sf : State} {addr : BitVec 64} {rawLen : Nat}
    (hp : sf.mem.perm = (s0.mem.unmapNonFrozen addr (pageAlignUp rawLen)).perm)
    (ivs : List (BitVec 64 × Nat)) : HeapRwUpgrade s0.mem sf.mem ivs := by
  intro a hm hr
  apply heapRwUpgrade_unmapNonFrozen s0.mem addr (pageAlignUp rawLen) ivs a hm
  simpa only [← hp] using hr

/-- A completely released, non-frozen dynamic interval may be retired, even
if it overlaps intervals still being tracked. This is a pointwise no-orphan
result, not an inference of ownership from mapped-delta. -/
theorem rawAllocator_munmap_retire {s0 sf : State} {addr : BitVec 64} {rawLen : Nat}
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
theorem rawAllocator_munmap_toSvc [RlpRawPlaced] (s0 : State)
    (addr : BitVec 64) (rawLen : Nat)
    (hpc : s0.pc = rawPl37.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hcl0 : alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl s0.mem)
    (hx0 : s0.readReg64 .x0 = addr) (hx1 : (s0.readReg64 .x1).toNat = rawLen) :
    SepWP (rawPC37.rebase rawPl37.base (fun _ => none)) (rawPl37.base + 36#64)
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
  wp_call_block rawAllocator_vmWait_ok ()
  simp only [MallocngProcPreserved] at *
  wp_steps
  have hp := Eq.trans ‹sf.mem.perm = m2.perm› (hm2.trans hm1)
  refine SepWP.done (by wp_norm_lhs) (by simp [arm64_norm, *]) ⟨?_, ?_⟩
  · simp [HeapAllocSvcState, SYS_BRK, SYS_MUNMAP, SYS_MREMAP, SYS_MMAP,
      SYS_MPROTECT, SYS_MADVISE, MMAP_PROT_RW, arm64_norm, *]
  · sep_frame

end CaseStudies.AlloyRlp.Proofs.Raw
