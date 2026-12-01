module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawMallocLargeGroup

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

/-- Compose real mmap, sequence, metadata and group permissions into the
exact original-to-group no-orphan law. The pending mapping becomes a root. -/
theorem raw_malloc_large_history_no_orphan [RlpRawPlaced]
    {entry sm sc sa sf : State} {st st' : MallocngSt} {m mb req : BitVec 64} {peakCount : Nat}
    (h : RawMallocLargeGroupHistory entry sm sc sa sf st st' m mb req peakCount)
    (hlarge : 131051 < req.toNat) (hmax : req.toNat ≤ MallocngMaxAllocSize) :
    MallocngNoOrphanMappings (dynamicRootRegions st)
      (dynamicRootRegions (mkLargeGroupSt st' m mb (pageAlignUp (req.toNat + 20))))
      entry.mem sf.mem := by
  obtain ⟨_, _, _, hlo, hmod, _, _, _, _, _, _, _, _⟩ :=
    large_mmap_len_bounds (peakCount := peakCount) hlarge hmax
  have hp := h.mapping.2.2.2.2.2.2.2.2.2.1
  have hmap : ∀ a, (sm.mem.perm a).mapped = true →
      (entry.mem.perm a).mapped = true ∨ InRegion mb (pageAlignUp (req.toNat + 20)) a := by
    intro a hm
    rw [hp, Memory.perm_mapZero] at hm
    split at hm
    · rename_i hin
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hin
      exact Or.inr hin.1
    · exact Or.inl hm
  have hno := h.metaNoOrphan
  rw [raw_malloc_seq_roots] at hno
  exact mallocngNoOrphanMappings_large_mmap hmap h.sequenceState.2.2.1 hno h.groupPerm
    (fun r hr => raw_malloc_large_group_roots st' m mb _ hlo hmod r (List.mem_append_left _ hr))
    (raw_malloc_large_group_roots st' m mb _ hlo hmod _ (List.mem_append_right _ (by simp)))

/-- The two actual fresh-mapping stages give a two-interval bound; sequence
maintenance and group stores preserve permissions exactly. -/
theorem raw_malloc_large_history_delta [RlpRawPlaced]
    {entry sm sc sa sf : State} {st st' : MallocngSt} {m mb req : BitVec 64} {peakCount : Nat}
    (h : RawMallocLargeGroupHistory entry sm sc sa sf st st' m mb req peakCount) :
    MallocngMappedDelta 2 (pageAlignUp (req.toNat + 20) + allocMetaPlacedByteBound peakCount)
      entry.mem sf.mem := by
  have hd := h.mapping.2.2.2.2.2.2.2.1
  obtain ⟨ivs, hl, hs, hc⟩ := h.metaDelta
  have hm : MallocngMappedDelta 1 (allocMetaPlacedByteBound peakCount) sm.mem sf.mem := by
    refine ⟨ivs, hl, hs, ?_⟩
    intro a ha
    rw [h.groupPerm] at ha
    rcases hc a ha with hold | hin
    · exact Or.inl (by simpa only [h.sequenceState.2.2.1] using hold)
    · exact Or.inr hin
  exact MallocngMappedDelta.trans hd hm

/-- Old mapped-byte promotions are confined to original dynamic roots.
The large mmap only adds fresh RW bytes; group construction changes none. -/
theorem raw_malloc_large_history_upgrade [RlpRawPlaced]
    {entry sm sc sa sf : State} {st st' : MallocngSt} {m mb req : BitVec 64} {peakCount : Nat}
    (h : RawMallocLargeGroupHistory entry sm sc sa sf st st' m mb req peakCount) :
    HeapRwUpgrade entry.mem sf.mem (dynamicRootRegions st) := by
  have hu := raw_meta_upgrade_roots h.metaUpgrade
  rw [raw_malloc_seq_roots] at hu
  have hp := h.mapping.2.2.2.2.2.2.2.2.2.1
  intro a hm hr
  have he : sm.mem.perm a = entry.mem.perm a := by
    rw [hp, Memory.perm_mapZero]
    simp only [hm, Bool.not_true, Bool.and_false, Bool.false_eq_true, ite_false]
  have hsc : sc.mem.perm a = entry.mem.perm a := (congrFun h.sequenceState.2.2.1 a).trans he
  have hm' : (sc.mem.perm a).mapped = true := by rwa [hsc]
  have hr' : sa.mem.perm a = some Perm.rw := by rwa [h.groupPerm] at hr
  simpa only [hsc] using hu a hm' hr'

/-- Preserve any decoder-entry RW history through this successful actual
large prefix, including a previously successful descriptor allocation. -/
theorem raw_malloc_large_history_cover [RlpRawPlaced]
    {initial entry sm sc sa sf : State} {st st' : MallocngSt} {m mb req : BitVec 64} {peakCount : Nat}
    (h : RawMallocLargeGroupHistory entry sm sc sa sf st st' m mb req peakCount)
    (hlarge : 131051 < req.toNat) (hmax : req.toNat ≤ MallocngMaxAllocSize)
    (hc : HeapRwCover initial.mem entry.mem (dynamicRootRegions st)) :
    HeapRwCover initial.mem sf.mem
      (dynamicRootRegions (mkLargeGroupSt st' m mb (pageAlignUp (req.toNat + 20)))) :=
  heapRwCover_post initial.mem entry.mem sf.mem _ _ hc
    (raw_malloc_large_history_upgrade h) (raw_malloc_large_history_no_orphan h hlarge hmax)

/-- Concrete physical charge and RW growth of the successful large prefix.
No bound on unrelated original memory is assumed. -/
theorem raw_malloc_large_history_growth [RlpRawPlaced]
    {entry sm sc sa sf : State} {st st' : MallocngSt} {m mb req : BitVec 64} {peakCount : Nat}
    (h : RawMallocLargeGroupHistory entry sm sc sa sf st st' m mb req peakCount) :
    rwBytes sf.mem ≤ rwBytes entry.mem + pageAlignUp (req.toNat + 20) +
      4096 + allocMetaPlacedByteBound peakCount ∧
    entry.physMemAvail ≤ sf.physMemAvail + pageAlignUp (req.toNat + 20) +
      4096 + allocMetaPlacedByteBound peakCount := by
  rcases h.mmapStable with ⟨_, _, _, _, _, _, _, _, hpot, _⟩
  rcases h.mapping with ⟨_, _, _, _, _, _, _, _, _, _, hphys, hbudget, _, _⟩
  have hrw := rwBytes_congr (fun a => congrFun h.groupPerm a)
  have hmeta := h.metaRw
  unfold physPlusRw at hpot
  exact ⟨by omega, h.physical⟩

/-- The exact failed request retained by actual large malloc lies within
the existing allocator step envelope. This introduces no new OOM outcome. -/
theorem raw_malloc_large_oom_step {s0 sf : State} {req : BitVec 64} {peakCount : Nat}
    (hlarge : 131051 < req.toNat) (hmax : req.toNat ≤ MallocngMaxAllocSize)
    (h : RawMallocLargeOom s0 sf req peakCount) :
    physPlusRw sf = physPlusRw s0 ∧ HeapRwUpgrade s0.mem sf.mem [] ∧
      ∃ sz : Nat, sz ≤ MallocngStepBound req.toNat peakCount ∧ MallocngNoGapOrPhys sf sz := by
  obtain ⟨_, _, _, _, _, _, _, _, _, hbound, _, _, _⟩ :=
    large_mmap_len_bounds (peakCount := peakCount) hlarge hmax
  rcases h with ⟨hpot, hup, sz, hsz, hshort, hphys⟩
  exact ⟨hpot, hup, sz, Nat.le_trans hsz hbound, hshort⟩

end CaseStudies.AlloyRlp.Proofs.Raw
