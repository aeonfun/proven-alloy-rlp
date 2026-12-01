module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorMetaGrowth
public import CaseStudies.AlloyRlp.Proofs.HeapVecU8GrowingLoop

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng
open VerifiedLibraries.Mallocng.Proofs

/-- The actual lazy metadata brk query, page arithmetic, context store and
second growth SVC. The intermediate state is an execution witness, carrying
exact preservation from the original entry to the in-body allocator call.
Growth success and recoverable rejection retain the exact owned bytes/post;
the genuine physical-OOM branch preserves permissions and physical bytes. -/
theorem tierCAllocatorVm_meta_lazy_growth_of_nowrap [RlpTierCHeapPlaced] (s0 : State)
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
        MallocngProcPreserved s0 sm ∧ sf.sp = s0.sp ∧ CalleeSavedPreserved sm sf ∧
        (Q ⊢ tierCAllocatorVmMetaGrowthPost sm next sf ∗ ((ctx + 920#64) ↦₆₄ s0.brk)))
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
    (tierCAllocatorVm_meta_brk_query_toGrow s0 ctx old hpc hrun hcl hx1 hx24)
  simp only [BitVec.zero_sub, hneg, BitVec.add_zero] at hquery
  apply MultiPlacedLib.seq_codeLoaded (mid := tierCMetaGrowPl25.base + 464#64) hcl
  refine SepWP.seq (SepWP.mono hquery (fun _ _ _ _ hp => hp)
    (by wp_close_oom_default)) ?_
  intro sm Q hpcm hrunm hp
  rcases hp with ⟨hsteps, ⟨hpolicy, h8m, h0m, h22m, h1m, hbrk, hperm, hphys, hspm, hproc⟩, hent⟩
  apply SepWP.weaken_pre hent
  apply SepWP.done hpcm hrunm
  intro hclm
  have hcall := tierCAllocatorVm_meta_grow_svc sm (s0.brk + 8192#64) 464 (Or.inr rfl)
    hpcm hrunm h0m h8m hn
    (by rw [hproc.2.2.2.1, hnext]; omega)
    (by rw [hbrk, hnext]; omega) (by rwa [hbrk]) halNext
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hcall
  have hframed := heapVecU8_frame hcall (F := ((ctx + 920#64) ↦₆₄ s0.brk))
  simp only [emp_sepConj] at hframed
  refine SepWP.mono hframed ?_ ?_
  · intro sf Qf hpcf hrunf hf
    rcases hf with ⟨Qcall, ⟨hspf, hcsf, hQcall⟩, hQframe⟩
    exact ⟨sm, hsteps, hpcm, hrunm, hbrk, hperm, hphys, hproc,
      hspf.trans hspm, hcsf, Entails.trans hQframe (sepConj_mono_left hQcall)⟩
  · intro sf R hstatus hm
    simp only [tierCAllocatorVmMetaGrowthOom, satisfies_pure_sepConj] at hm ⊢
    rcases hm.1 with ⟨hmem, hphy, hfs, htr, hsig, hshort, _⟩
    have hshort' : sf.physMemAvail < 8192 := by
      rw [hbrk, hnext] at hshort
      omega
    exact ⟨⟨(congrArg Memory.perm hmem).trans hperm, hphy.trans hphys,
      hfs.trans hproc.1, htr.trans hproc.2.1, hsig.trans hproc.2.2.2.2.2.2, hshort'⟩, hm.2⟩

/-- Original bounded-growth specialization, retained for existing callers. -/
theorem tierCAllocatorVm_meta_lazy_growth [RlpTierCHeapPlaced] (s0 : State)
    (ctx old : BitVec 64)
    (hpc : s0.pc = tierCMetaPl25.base + 424#64) (hrun : s0.status = .Running)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem)
    (hx1 : s0.readReg64 .x1 = ctx) (hx24 : s0.readReg64 .x24 = 4096#64)
    (hal : 4096 ∣ s0.brk.toNat) (hmin : s0.brkStart.toNat ≤ s0.brk.toNat)
    (hfit : s0.brk.toNat + 8192 ≤ 2^48) :
    let next := s0.brk + 8192#64
    SepWP (tierCMetaGrowPC25.rebase tierCMetaGrowPl25.base (fun _ => none))
      (tierCMetaGrowPl25.base + 468#64) s0 ((ctx + 920#64) ↦₆₄ old)
      (fun sf Q => ∃ sm : State,
        Steps (tierCMetaGrowPC25.rebase tierCMetaGrowPl25.base (fun _ => none)) s0 sm ∧
        sm.pc = tierCMetaGrowPl25.base + 464#64 ∧ sm.status = .Running ∧
        sm.brk = s0.brk ∧ sm.mem.perm = s0.mem.perm ∧ sm.physMemAvail = s0.physMemAvail ∧
        MallocngProcPreserved s0 sm ∧ sf.sp = s0.sp ∧ CalleeSavedPreserved sm sf ∧
        (Q ⊢ tierCAllocatorVmMetaGrowthPost sm next sf ∗ ((ctx + 920#64) ↦₆₄ s0.brk)))
      (fun sf => ⌜sf.mem.perm = s0.mem.perm ∧ sf.physMemAvail = s0.physMemAvail ∧
        sf.fs = s0.fs ∧ sf.trace = s0.trace ∧ sf.sigActions = s0.sigActions ∧
        sf.physMemAvail < 8192⌝) := by
  exact tierCAllocatorVm_meta_lazy_growth_of_nowrap s0 ctx old hpc hrun hcl hx1 hx24 hal hmin
    (by omega)

/-- Compose the checked query/context-store preservation with the actual
second-growth result. Writable-byte conservation and the no-promotion fact
are relative to the original lazy-init entry, under arbitrary frames. -/
theorem tierCAllocatorVm_meta_lazy_accounting (s0 sm sf : State) (newBrk : BitVec 64)
    (R : SepProp) (ivs : List (BitVec 64 × Nat))
    (hp : sm.mem.perm = s0.mem.perm) (hf : sm.physMemAvail = s0.physMemAvail)
    (hm : sf.mem ⊨ tierCAllocatorVmMetaGrowthPost sm newBrk sf ∗ R) :
    physPlusRw sf = physPlusRw s0 ∧ HeapRwUpgrade s0.mem sf.mem ivs := by
  have hc := tierCAllocatorVm_meta_growth_accounting sm sf newBrk R ivs hm
  refine ⟨hc.1.trans ?_, ?_⟩
  · unfold physPlusRw
    rw [hf, rwBytes_congr (congrFun hp)]
  · intro a hmap hrw
    rw [← hp] at hmap
    rcases hc.2 a hmap hrw with hold | hin
    · exact Or.inl (by simpa only [hp] using hold)
    · exact Or.inr hin

end CaseStudies.AlloyRlp.Proofs
