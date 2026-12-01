module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawMallocPrefix

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

set_option maxHeartbeats 8000000
set_option Elab.async false

/-- The real RW mmap call from malloc, with exact physical conservation
and the unchanged normal/terminal spatial result of the actual wrapper. -/
theorem raw_malloc_mmap_call [RlpRawPlaced] (s0 : State)
    (tp : BitVec 64) (errnoVal : BitVec 32) (rawLen : Nat)
    (hpos : 0 < rawLen) (hmax : rawLen ≤ 2^63 - 2)
    (hpc : s0.pc = rawPl33.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (htp : s0.tpidrEl0 = tp)
    (hx0 : s0.readReg64 .x0 = 0#64) (hx1 : (s0.readReg64 .x1).toNat = rawLen)
    (hx2 : s0.readReg32 .x2 = 3#32) (hx3 : s0.readReg32 .x3 = 0x22#32)
    (hx4 : s0.readReg32 .x4 = BitVec.allOnes 32) (hx5 : s0.readReg64 .x5 = 0#64)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl s0.mem) :
    SepWP (rawPC27.rebase rawPl27.base (fun _ => none)) (s0.readReg64 .lr) s0
      (stackFrame s0 64 ∗ ((tp - 0xa4#64) ↦₃₂ errnoVal))
      (fun sf Q => sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧
        physPlusRw sf = physPlusRw s0 ∧
        alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl sf.mem ∧
        (Q ⊢ (rawAllocatorMmapRwSpec tp errnoVal rawLen).post () s0 sf))
      (fun sf => ⌜physPlusRw sf = physPlusRw s0⌝ ∗
        (rawAllocatorMmapRwSpec tp errnoVal rawLen).onOom () s0 sf) := by
  have hcall := MultiPlacedLib.subroutine_ok_of_block
    (spec := rawVmPhysicalSpec (rawAllocatorMmapRwSpec tp errnoVal rawLen))
    (by decide : 33 < alloyRlpTierCHeapMultiLib.blocks.length)
    (rawAllocator_mmapRw_physical_ok tp errnoVal rawLen hpos hmax)
    (P := rawPC27.rebase rawPl27.base (fun _ => none))
    (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _) rfl
  have hex : SepWP (rawPC27.rebase rawPl27.base (fun _ => none)) (s0.readReg64 .lr) s0
      (stackFrame s0 64 ∗ ((tp - 0xa4#64) ↦₃₂ errnoVal))
      (fun sf Q => sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧
        physPlusRw sf = physPlusRw s0 ∧
        (Q ⊢ (rawAllocatorMmapRwSpec tp errnoVal rawLen).post () s0 sf))
      (fun sf => ⌜physPlusRw sf = physPlusRw s0⌝ ∗
        (rawAllocatorMmapRwSpec tp errnoVal rawLen).onOom () s0 sf) := by
    refine SepWP.call_subroutine_frame hcall (x := ()) (F := emp)
      hpc hrun hsp rfl ?_ ?_ ?_ ?_ ?_
    · intro R hm
      simpa [MultiPlacedLib.withCodeLoaded, rawVmPhysicalSpec, rawAllocatorMmapRwSpec,
        hcl, htp, hx0, hx1, hx2, hx3, hx4, hx5, sepConj_assoc] using hm
    · intro R sf hs hm
      simp [MultiPlacedLib.withCodeLoaded, rawVmPhysicalSpec, rawAllocatorMmapRwSpec] at hm
    · intro R code sf hs hm
      simp [MultiPlacedLib.withCodeLoaded, rawVmPhysicalSpec, rawAllocatorMmapRwSpec] at hm
    · intro sf hpcf hrunf hspf hcsf
      simp only [MultiPlacedLib.withCodeLoaded, rawVmPhysicalSpec, sepConj_emp]
      apply SepWP.pure_elim
      intro hphys
      apply SepWP.done hpcf hrunf
      exact ⟨hspf, hcsf, hphys, Entails.refl _⟩
    · intro R sf hs hm
      simpa [MultiPlacedLib.withCodeLoaded, rawVmPhysicalSpec, sepConj_assoc] using hm
  exact SepWP.mono_frozen (Φ := alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl)
    (fun _ _ h hf => h.of_keepsFrozen hf) hcl hex
    (fun _ _ _ _ hc ⟨hs, hcs, hp, hQ⟩ => ⟨hs, hcs, hp, hc, hQ⟩)

/-- Keep the pending large mapping in the temporary root cover until
malloc installs its group descriptor. This holds for every prior root list. -/
theorem raw_malloc_mmap_no_orphan {s0 sf : State} {mb : BitVec 64} {len : Nat}
    (hp : sf.mem.perm = (s0.mem.mapZero mb len).perm)
    (ivs : List (BitVec 64 × Nat)) :
    MallocngNoOrphanMappings ivs (ivs ++ [(mb, len)]) s0.mem sf.mem := by
  intro a hm hs
  rcases hs with hn | ⟨r, hr, hin⟩
  · rw [hp, Memory.perm_mapZero] at hm
    split at hm
    · rename_i hin
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hin
      exact ⟨(mb, len), List.mem_append_right _ (by simp), hin.1⟩
    · rw [hm] at hn
      contradiction
  · exact ⟨r, List.mem_append_left _ hr, hin⟩

/-- Earlier successful allocations' RW history composes with this actual
pending mmap, without treating it as an already resealed allocator group. -/
theorem raw_malloc_mmap_history_cover {initial s0 sf : State} {mb : BitVec 64} {len : Nat}
    {ivs : List (BitVec 64 × Nat)}
    (hc : HeapRwCover initial.mem s0.mem ivs)
    (hp : sf.mem.perm = (s0.mem.mapZero mb len).perm) :
    HeapRwCover initial.mem sf.mem (ivs ++ [(mb, len)]) :=
  heapRwCover_post initial.mem s0.mem sf.mem _ _ hc
    (rawAllocator_mmapRw_upgrade hp ivs) (raw_malloc_mmap_no_orphan hp ivs)

/-- Exact original-to-mmap-return facts for a pending large mapping. -/
def RawMallocLargeMapping (entry sf : State) (req mb : BitVec 64) : Prop :=
  let len := pageAlignUp (req.toNat + 20)
  sf.readReg64 .x0 = mb ∧ mb ≠ 0#64 ∧ mb ≠ BitVec.allOnes 64 ∧
      4096 ∣ mb.toNat ∧ mb.toNat + len ≤ 2^48 ∧ sf.brk = entry.brk ∧
      MallocngProcPreserved entry sf ∧
      MallocngMappedDelta 1 len entry.mem sf.mem ∧
      entry.mem.canMap mb len = true ∧
      sf.mem.perm = (entry.mem.mapZero mb len).perm ∧
      sf.physMemAvail = entry.physMemAvail - len ∧ len ≤ entry.physMemAvail ∧
      HeapRwUpgrade entry.mem sf.mem [] ∧
      (∀ ivs, MallocngNoOrphanMappings ivs (ivs ++ [(mb, len)]) entry.mem sf.mem)

/-- Complete ownership after the real large malloc's initial mmap. The
original prologue saves and whole 624-byte caller scratch stay available
for the following metadata call and group construction. -/
def rawMallocLargeMmapStorage [RlpRawPlaced] (entry sf : State) (req tp : BitVec 64)
    (errnoVal : BitVec 32) : SepProp :=
  let len := pageAlignUp (req.toNat + 20)
  ∃∗ mb : BitVec 64,
    ⌜RawMallocLargeMapping entry sf req mb⌝ ∗
    (mb ↦ₛ List.replicate len 0#8) ∗ memMapped mb len ∗
    ((tp - 0xa4#64) ↦₃₂ errnoVal) ∗
    memRegion (entry.sp - 704#64) 624 ∗
    rawMallocSavedRegs (entry.sp - 80#64) entry ∗ memRegion (entry.sp - 8#64) 8

/-- Caller state after the real large-malloc mmap. -/
def RawMallocLargeMmapStable [RlpRawPlaced] (entry sf : State) (req : BitVec 64) : Prop :=
  sf.sp = entry.sp - 80#64 ∧
        sf.readReg64 .fp = entry.sp - 80#64 ∧ sf.readReg64 .x20 = req ∧
        sf.readReg64 .x21 = req + 20#64 ∧
        sf.readReg64 .x26 = entry.readReg64 .x26 ∧
        sf.readReg64 .x27 = entry.readReg64 .x27 ∧
        sf.readReg64 .x28 = entry.readReg64 .x28 ∧ calleeSavedVRegs sf = calleeSavedVRegs entry ∧
        physPlusRw sf = physPlusRw entry ∧
        alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl sf.mem

/-- Actual malloc prologue, large request, mmap/SVC/helper and return to
+512, with full original-frame ownership and physical/mapping accounting.
The untouched original heap can be framed throughout; no allocation success
is assumed, and the actual terminal shortage is retained. -/
theorem raw_malloc_large_mmap [RlpRawPlaced] (s0 : State) (req tp : BitVec 64)
    (errnoVal : BitVec 32) (hlarge : 131051 < req.toNat)
    (hmax : req.toNat ≤ MallocngMaxAllocSize) (hx0 : s0.readReg64 .x0 = req)
    (hpc : s0.pc = rawPl27.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (htp : s0.tpidrEl0 = tp)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl s0.mem) :
    SepWP (rawPC27.rebase rawPl27.base (fun _ => none)) (rawPl27.base + 512#64) s0
      (stackFrame s0 704 ∗ ((tp - 0xa4#64) ↦₃₂ errnoVal))
      (sepPostState (fun sf => RawMallocLargeMmapStable s0 sf req)
        (fun sf => rawMallocLargeMmapStorage s0 sf req tp errnoVal))
      (fun sf => ⌜physPlusRw sf = physPlusRw s0 ∧ sf.mem.perm = s0.mem.perm ∧
        sf.physMemAvail = s0.physMemAvail ∧
        MallocngNoGapOrPhys sf (pageAlignUp (req.toNat + 20))⌝) := by
  have hmaxN : req.toNat ≤ 0x7fffffffffffeffe := hmax
  have hlen : (req + 20#64).toNat = req.toNat + 20 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [show stackFrame s0 704 = memRegion (s0.sp - 704#64) 624 ∗ stackFrame s0 80 from
    memRegion_split_sub s0.sp 704 624 80]
  refine SepWP.bind_sepPost (SepWP.mono
    (raw_malloc_large_request s0 req hlarge hmax hx0 hpc hrun hsp hcl)
    (fun _ _ _ _ hp => hp)) (F := memRegion (s0.sp - 704#64) 624 ∗
      ((tp - 0xa4#64) ↦₃₂ errnoVal)) (by sep_entail) ?_
  intro sm hpcm hrunm hp
  rcases hp with ⟨hspM, hfpM, hx20, hx21, hx0M, hx1, hx2, hx3, hx4, hx5, hlr,
    hx26, hx27, hx28, hv, hproc, hbrk, hperm, hphys, hpot, hclM⟩
  have hspA : sm.spAligned = true := by
    simpa only [State.spAligned, hspM] using spAligned_sub s0.sp 80#64 hsp
  have hcall := raw_malloc_mmap_call sm tp errnoVal (req.toNat + 20) (by omega) (by omega)
    hpcm hrunm hspA (hproc.2.2.1.trans htp) hx0M (by simpa only [hx1] using hlen)
    (by simp only [State.readReg32, hx2]; rfl)
    (by simp only [State.readReg32, hx3]; rfl) hx4 hx5 hclM
  rw [hlr] at hcall
  have hcall' := SepWP.mono hcall (fun _ _ _ _ h => h)
    (oom' := fun sf => ⌜physPlusRw sf = physPlusRw s0 ∧ sf.mem.perm = s0.mem.perm ∧
      sf.physMemAvail = s0.physMemAvail ∧
      MallocngNoGapOrPhys sf (pageAlignUp (req.toNat + 20))⌝) (by
        intro sf R _ hm
        simp only [rawAllocatorMmapRwSpec, sepConj_assoc, satisfies_pure_sepConj] at hm
        rw [satisfies_pure_sepConj]
        exact ⟨⟨hm.1.trans hpot, hm.2.1.2.2.2.1.trans hperm,
          hm.2.1.2.2.2.2.1.trans hphys, hm.2.1.2.2.2.2.2.2⟩, hm.2.2⟩)
  have hs : memRegion (s0.sp - 704#64) 624 =
      memRegion (s0.sp - 704#64) 560 ∗ stackFrame sm 64 := by
    rw [stackFrame, hspM]
    have he : s0.sp - 80#64 - 64#64 = s0.sp - 704#64 + BitVec.ofNat 64 560 := by bv_arith
    rw [he]
    exact memRegion_split' (n := 560) (k := 64) rfl rfl (by decide)
  rw [hs]
  refine SepWP.weaken_pre (by sep_entail) (heapVecU8_seq_frame hcall'
    (F := memRegion (s0.sp - 704#64) 560 ∗
      rawMallocSavedRegs (s0.sp - 80#64) s0 ∗ memRegion (s0.sp - 8#64) 8) ?_)
  intro sf Q hpcf hrunf ⟨hspF, hcs, hpotF, hclF, hQ⟩
  apply SepWP.weaken_pre (sepConj_mono_left hQ)
  simp only [rawAllocatorMmapRwSpec, sepExists_sepConj_left]
  apply SepWP.exists_elim
  intro mb
  simp only [sepConj_assoc]
  apply SepWP.pure_elim
  rintro ⟨hprocF, hbrkF, hx0F, hne, hn1, halign, hfit, hd, hpmap, hphysF, hbudget, hfresh⟩
  have hproc0 : MallocngProcPreserved s0 sf := by
    rcases hproc with ⟨hf, ht, hp, hb, ho, hy, ha⟩
    simpa only [MallocngProcPreserved, hf, ht, hp, hb, ho, hy, ha] using hprocF
  have hpmap0 : sf.mem.perm = (s0.mem.mapZero mb (pageAlignUp (req.toNat + 20))).perm := by
    rw [hpmap]
    funext a
    simp only [Memory.perm_mapZero, hperm]
  have hd0 : MallocngMappedDelta 1 (pageAlignUp (req.toNat + 20)) s0.mem sf.mem := by
    simpa using MallocngMappedDelta.trans (mappedDelta_of_perm_eq hperm) hd
  rcases hcs with ⟨_, hc20, hc21, _, _, _, _, hc26, hc27, hc28, hcfp, hcv⟩
  apply SepWP.done hpcf hrunf
  refine ⟨⟨hspF.trans hspM, hcfp.trans hfpM, hc20.trans hx20, hc21.trans hx21,
    hc26.trans hx26, hc27.trans hx27, hc28.trans hx28, hcv.trans hv, hpotF.trans hpot, hclF⟩, ?_⟩
  unfold rawMallocLargeMmapStorage
  apply Entails.sepExists_right mb
  apply Entails.pure_right ⟨hx0F, hne, hn1, halign, hfit, hbrkF.trans hbrk,
    hproc0, hd0, by rwa [Memory.canMap_congr hperm] at hfresh,
    hpmap0, by rwa [hphys] at hphysF, by rwa [hphys] at hbudget,
    rawAllocator_mmapRw_upgrade hpmap0 [], raw_malloc_mmap_no_orphan hpmap0⟩
  rw [hs]
  sep_entail

end CaseStudies.AlloyRlp.Proofs.Raw
