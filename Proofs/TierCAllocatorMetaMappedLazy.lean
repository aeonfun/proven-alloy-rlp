module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorMetaMappedGrowth
public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorMetaLazy

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 2000000
set_option Elab.async false

/-- The actual query, page-rounding arithmetic, context store and second
brk-growth setup. The query preserves X8, so the second SVC is also SYS_BRK.
The exact wraparound arithmetic is retained for arbitrary initial brk. -/
theorem tierCAllocatorVm_meta_brk_query_toGrow_saved [RlpTierCHeapPlaced] (s0 : State)
    (ctx old : BitVec 64)
    (hpc : s0.pc = tierCMetaPl25.base + 424#64) (hrun : s0.status = .Running)
    (hcl0 : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem)
    (hx1 : s0.readReg64 .x1 = ctx) (hx24 : s0.readReg64 .x24 = 4096#64) :
    let aligned := s0.brk + ((0#64 - s0.brk) &&& 4095#64)
    SepWP (tierCMetaPC25.rebase tierCMetaPl25.base (fun _ => none))
      (tierCMetaPl25.base + 464#64) s0 ((ctx + 920#64) ↦₆₄ old)
      (sepPost (fun sf => HeapAllocSvcState sf ∧ sf.readReg64 .x8 = SYS_BRK ∧
        sf.readReg64 .x0 = aligned + 8192#64 ∧ sf.readReg64 .x22 = aligned + 8192#64 ∧
        sf.readReg64 .x1 = ctx ∧ sf.brk = s0.brk ∧
        sf.mem.perm = s0.mem.perm ∧ sf.physMemAvail = s0.physMemAvail ∧
        sf.sp = s0.sp ∧ MallocngProcPreserved s0 sf ∧
        CalleeSavedPreserved (s0.writeReg64 .x22 (aligned + 8192#64)) sf)
        ((ctx + 920#64) ↦₆₄ aligned)) := by
  dsimp only
  simp only [Reg.x1, Reg.x24] at hx1 hx24
  wp_step; wp_step
  refine SepWP.step_svc_brk_query (pc := tierCMetaPl25.base + 432#64) ?_ ?_ ?_ ?_ ?_ ?_ (hsvc := ?_)
  · wp_norm_lhs
  · simp [arm64_norm, hrun]
  · wp_close_fetch_cl
  · simp [arm64_norm]
  · simp [arm64_norm]
  · wp_step; wp_step; wp_step; wp_step
    wp_str64_cl m1 hm1 hcl0 hcl1
    wp_steps
    apply SepWP.done (by wp_norm_lhs) (by simp [arm64_norm, hrun])
    constructor
    · simp [HeapAllocSvcState, SYS_BRK, SYS_MUNMAP, SYS_MREMAP, SYS_MMAP,
        SYS_MPROTECT, SYS_MADVISE, MMAP_PROT_RW, MallocngProcPreserved,
        CalleeSavedPreserved, arm64_norm, hm1, hx1, BitVec.add_comm]
    · simpa only [BitVec.zero_sub, BitVec.add_comm] using (Entails.refl ((ctx + 920#64) ↦₆₄ ((-s0.brk &&& 4095#64) + s0.brk)))
  · rw [Program.evalInst_svc0]
    change evalSvc Syscall.standard _ = _
    rw [evalSvc_standard]
    exact execSyscall_brk _ (by simp [arm64_norm])

/-- The actual lazy metadata brk query, page arithmetic, context store and
second growth SVC. The intermediate state is an execution witness, carrying
exact preservation from the original entry to the in-body allocator call.
Growth success and recoverable rejection retain the exact owned bytes/post;
the genuine physical-OOM branch preserves permissions and physical bytes. -/
theorem tierCAllocatorVm_meta_lazy_growth_mapped [RlpTierCHeapPlaced] (s0 : State)
    (ctx old : BitVec 64)
    (hpc : s0.pc = tierCMetaPl25.base + 424#64) (hrun : s0.status = .Running)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem)
    (hx1 : s0.readReg64 .x1 = ctx) (hx24 : s0.readReg64 .x24 = 4096#64)
    (hal : 4096 ∣ s0.brk.toNat) (hmin : s0.brkStart.toNat ≤ s0.brk.toNat)
    (hfit : s0.brk.toNat + 8192 < 2^64) :
    let next := s0.brk + 8192#64
    SepWP (tierCMetaGrowPC25.rebase tierCMetaGrowPl25.base (fun _ => none))
      (tierCMetaGrowPl25.base + 468#64) s0 ((ctx + 920#64) ↦₆₄ old)
      (fun sf Q => ∃ sm : State,
        Steps (tierCMetaGrowPC25.rebase tierCMetaGrowPl25.base (fun _ => none)) s0 sm ∧
        sm.pc = tierCMetaGrowPl25.base + 464#64 ∧ sm.status = .Running ∧
        sm.brk = s0.brk ∧ sm.mem.perm = s0.mem.perm ∧ sm.physMemAvail = s0.physMemAvail ∧
        MallocngProcPreserved s0 sm ∧ sf.sp = s0.sp ∧
        sf.readReg64 .x1 = ctx ∧ sf.readReg64 .x22 = next ∧
        CalleeSavedPreserved (s0.writeReg64 .x22 next) sf ∧
        (Q ⊢ tierCAllocatorVmMetaMappedGrowthPost sm next sf ∗ ((ctx + 920#64) ↦₆₄ s0.brk)))
      (fun sf => ⌜sf.mem.perm = s0.mem.perm ∧ sf.physMemAvail = s0.physMemAvail ∧
        sf.fs = s0.fs ∧ sf.trace = s0.trace ∧ sf.sigActions = s0.sigActions ∧
        sf.physMemAvail < 8192⌝) := by
  dsimp only
  have hneg : (-s0.brk) &&& 4095#64 = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and]
    change (-s0.brk).toNat &&& (2^12 - 1) = 0
    rw [Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_neg]
    have hm := Nat.mod_eq_zero_of_dvd hal
    omega
  have hnext : (s0.brk + 8192#64).toNat = s0.brk.toNat + 8192 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hn : s0.brk + 8192#64 ≠ 0#64 := by
    intro he
    rw [he] at hnext
    simp at hnext
  have halNext : 4096 ∣ (s0.brk + 8192#64).toNat := by
    rw [hnext]
    exact Nat.dvd_add hal (by decide)
  have hquery := heapVecU8_with_steps
    (tierCAllocatorVm_meta_brk_query_toGrow_saved s0 ctx old hpc hrun hcl hx1 hx24)
  simp only [BitVec.zero_sub, hneg, BitVec.add_zero] at hquery
  apply MultiPlacedLib.seq_codeLoaded (mid := tierCMetaGrowPl25.base + 464#64) hcl
  refine SepWP.seq (SepWP.mono hquery (fun _ _ _ _ hp => hp)
    (by wp_close_oom_default)) ?_
  intro sm Q hpcm hrunm hp
  rcases hp with ⟨hsteps, ⟨hpolicy, h8m, h0m, h22m, h1m, hbrk, hperm, hphys, hspm, hproc, hcsquery⟩, hent⟩
  apply SepWP.weaken_pre hent
  apply SepWP.done hpcm hrunm
  intro hclm
  have hcall := tierCAllocatorVm_meta_grow_svc_mapped sm (s0.brk + 8192#64) 464 (Or.inr rfl)
    hpcm hrunm h0m h8m hn
    (by rw [hproc.2.2.2.1, hnext]; omega)
    (by rw [hbrk, hnext]; omega) (by rwa [hbrk]) halNext
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hcall
  have hframed := heapVecU8_frame hcall (F := ((ctx + 920#64) ↦₆₄ s0.brk))
  simp only [emp_sepConj] at hframed
  refine SepWP.mono hframed ?_ ?_
  · intro sf Qf hpcf hrunf hf
    rcases hf with ⟨Qcall, ⟨hspf, hcsf, h1f, hQcall⟩, hQframe⟩
    have hcsAll : CalleeSavedPreserved (s0.writeReg64 .x22 (s0.brk + 8192#64)) sf := by
      rcases hcsquery with ⟨a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, afp, av⟩
      rcases hcsf with ⟨b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, bfp, bv⟩
      exact ⟨b19.trans a19, b20.trans a20, b21.trans a21, b22.trans a22,
        b23.trans a23, b24.trans a24, b25.trans a25, b26.trans a26,
        b27.trans a27, b28.trans a28, bfp.trans afp, bv.trans av⟩
    have h22f : sf.readReg64 .x22 = s0.brk + 8192#64 := by
      simpa only [arm64_norm] using hcsAll.readReg64_x22
    exact ⟨sm, hsteps, hpcm, hrunm, hbrk, hperm, hphys, hproc,
      hspf.trans hspm, h1f.trans h1m, h22f, hcsAll,
      Entails.trans hQframe (sepConj_mono_left hQcall)⟩
  · intro sf R hstatus hm
    simp only [tierCAllocatorVmMetaGrowthOom, satisfies_pure_sepConj] at hm ⊢
    rcases hm.1 with ⟨hmem, hphy, hfs, htr, hsig, hshort, _⟩
    have hshort' : sf.physMemAvail < 8192 := by
      rw [hbrk, hnext] at hshort
      omega
    exact ⟨⟨(congrArg Memory.perm hmem).trans hperm, hphy.trans hphys,
      hfs.trans hproc.1, htr.trans hproc.2.1, hsig.trans hproc.2.2.2.2.2.2, hshort'⟩, hm.2⟩


end CaseStudies.AlloyRlp.Proofs
