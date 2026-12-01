module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorMetaLazyComplete
public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorMetaReserveResources

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

set_option maxHeartbeats 2000000
set_option Elab.async false

/-- Zero-init WF has no dynamic roots. This is derived from the original
concrete model, not an independent absence-of-mappings premise. -/
theorem tierCAllocatorMetaLazy_initial_roots {inflight : Nat}
    {base brkStart brk : BitVec 64} {liveCost peakCost : Nat} {st : MallocngSt}
    (hw : MallocngWFInflight inflight base brkStart brk liveCost peakCost st)
    (hinit : st.ctx.initDone = 0#32) : dynamicRootRegions st = [] := by
  obtain ⟨_, hma, _, hgp, _, hav, _, _, _, hgs, _, _⟩ := hw.initZero_wf hinit
  simp only [dynamicRootRegions, hma, hgp, hav, hgs,
    List.filter_nil, List.map_nil, List.append_nil]

/-- Lazy growth and real guard decommit change no permission outside the
actual new8192byte region. This follows from the exact returned memory updates. -/
theorem tierCAllocatorMetaLazy_outside_permissions (m0 m1 mf : Memory) (brkStart : BitVec 64)
    (hgrow : m1.perm = (m0.mapZero brkStart 8192).perm)
    (hfinal : mf.perm = (((m1.unmapNonFrozen brkStart 4096).mapZero brkStart 4096).setPermNonFrozen
      brkStart 4096 Perm.protNone).perm)
    (a : BitVec 64) (hout : ¬ InRegion brkStart 8192 a) : mf.perm a = m0.perm a := by
  have h8192 : ¬ (a - brkStart).toNat < 8192 := hout
  have h4096 : ¬ (a - brkStart).toNat < 4096 := by omega
  rw [hfinal]
  simp only [Memory.perm_setPermNonFrozen, Memory.perm_mapZero, Memory.perm_unmapNonFrozen,
    decide_eq_false h4096, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  rw [hgrow]
  simp only [Memory.perm_mapZero, decide_eq_false h8192, Bool.false_and, Bool.false_eq_true, ↓reduceIte]

/-- The actual accepted canMap check excludes old mapped bytes from the new
region, so lazy success cannot promote or alter unrelated mapped permissions. -/
theorem tierCAllocatorMetaLazy_old_permissions (m0 m1 mf : Memory) (brkStart : BitVec 64)
    (hcan : m0.canMap brkStart 8192 = true)
    (hgrow : m1.perm = (m0.mapZero brkStart 8192).perm)
    (hfinal : mf.perm = (((m1.unmapNonFrozen brkStart 4096).mapZero brkStart 4096).setPermNonFrozen
      brkStart 4096 Perm.protNone).perm)
    (a : BitVec 64) (hmap : (m0.perm a).mapped = true) : mf.perm a = m0.perm a := by
  apply tierCAllocatorMetaLazy_outside_permissions m0 m1 mf brkStart hgrow hfinal a
  intro hin
  rw [m0.unmapped_of_canMap hcan hin] at hmap
  contradiction

/-- No unrelated RW promotion occurs across successful lazy growth/decommit. -/
theorem tierCAllocatorMetaLazy_upgrade (m0 m1 mf : Memory) (brkStart : BitVec 64)
    (ivs : List (BitVec 64 × Nat))
    (hcan : m0.canMap brkStart 8192 = true)
    (hgrow : m1.perm = (m0.mapZero brkStart 8192).perm)
    (hfinal : mf.perm = (((m1.unmapNonFrozen brkStart 4096).mapZero brkStart 4096).setPermNonFrozen
      brkStart 4096 Perm.protNone).perm) : HeapRwUpgrade m0 mf ivs := by
  intro a hm hrw
  exact Or.inl ((tierCAllocatorMetaLazy_old_permissions m0 m1 mf brkStart hcan hgrow hfinal a hm).symm.trans hrw)

/-- The full current successor contains every new mapped byte after lazy
growth/decommit. The two current roots cover the actual new8192byte region,
including the decommitted guard; no historical mapping envelope is used. -/
theorem tierCAllocatorMetaLazy_no_orphans {inflight : Nat}
    {base brkStart brk : BitVec 64} {liveCost peakCost : Nat} {st : MallocngSt}
    (hw : MallocngWFInflight inflight base brkStart brk liveCost peakCost st)
    (hinit : st.ctx.initDone = 0#32) (secret : BitVec 64)
    (m0 m1 mf : Memory) (hfit : brkStart.toNat + 8192 ≤ 2^48)
    (hgrow : m1.perm = (m0.mapZero brkStart 8192).perm)
    (hfinal : mf.perm = (((m1.unmapNonFrozen brkStart 4096).mapZero brkStart 4096).setPermNonFrozen
      brkStart 4096 Perm.protNone).perm) :
    MallocngNoOrphanMappings (dynamicRootRegions st)
      (dynamicRootRegions (tierCAllocatorMetaAfterLazy st brkStart secret)) m0 mf := by
  rw [tierCAllocatorMetaLazy_initial_roots hw hinit,
    tierCAllocatorMetaAfterLazy_roots hw hinit secret]
  intro a hm hsrc
  have hnot : (m0.perm a).mapped = false := by
    rcases hsrc with h | ⟨r, hr, _⟩
    · exact h
    · cases hr
  have hin : InRegion brkStart 8192 a := by
    apply Classical.byContradiction
    intro hn
    rw [tierCAllocatorMetaLazy_outside_permissions m0 m1 mf brkStart hgrow hfinal a hn,
      hnot] at hm
    contradiction
  have ha := (inRegion_toNat (by omega)).mp hin
  have hap : (brkStart + 4096#64).toNat = brkStart.toNat + 4096 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  by_cases hlo : a.toNat < brkStart.toNat + 4096
  · exact ⟨(brkStart, 4096), by simp,
      (inRegion_toNat (b := brkStart) (n := 4096) (by omega)).mpr ⟨ha.1, hlo⟩⟩
  · exact ⟨(brkStart + 4096#64, 4096), by simp,
      (inRegion_toNat (b := brkStart + 4096#64) (n := 4096) (by omega)).mpr ⟨by omega, by omega⟩⟩

end CaseStudies.AlloyRlp.Proofs
