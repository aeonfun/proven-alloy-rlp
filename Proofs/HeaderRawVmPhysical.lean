module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawMmap
import all ProofLib.MallocngBridge
import all ProofLib.Hoare.SubroutineOk

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

/- Kernel-checked aliases of the existing exact byte-counting theorems.
All original range and freshness premises are retained. -/
open Lean Meta Elab Command in
run_cmd do
  for (suffix, target) in
      [(".ProofLib.rwBytes_unmapNonFrozen", `raw_vm_unmap_balance),
       (".ProofLib.rwBytes_mmapFixed_protNone", `raw_vm_decommit_balance),
       (".ProofLib.rwBytes_mapZero_of_canMap", `raw_vm_map_balance),
       (".ProofLib.rwBytes_mapZero_protNone_of_canMap", `raw_vm_reserve_balance)] do
    let env ← getEnv
    let some (name, ci) := env.constants.toList.find? (fun (n, _) =>
      n.toString.startsWith "_private.ProofLib.MallocngBridge." &&
        n.toString.endsWith suffix)
      | throwError "missing upstream counting lemma {suffix}"
    let .thmInfo thm := ci | throwError "expected a proved theorem"
    liftTermElabM do
      addDecl (.thmDecl {
        name := `CaseStudies.AlloyRlp.Proofs.Raw ++ target
        levelParams := thm.levelParams, type := thm.type
        value := mkConst name (thm.levelParams.map Level.param) })

/-- The fresh anonymous RW mapping's physical charge exactly matches its
new RW bytes. Freshness and sufficiency are proved by the actual sanitizer
and SVC in rawAllocator_mmapRw_ok. -/
theorem raw_mmap_rw_physical (s0 sf : State) (base : BitVec 64) (len : Nat)
    (hfit : base.toNat + len ≤ 2^64) (hcan : s0.mem.canMap base len = true)
    (hbudget : len ≤ s0.physMemAvail)
    (hperm : sf.mem.perm = (s0.mem.mapZero base len).perm)
    (hphys : sf.physMemAvail = s0.physMemAvail - len) :
    physPlusRw sf = physPlusRw s0 := by
  have hb := raw_vm_map_balance hfit hcan
  unfold physPlusRw
  rw [hphys, rwBytes_congr (fun a => congrFun hperm a), hb]
  omega

theorem raw_mmap_reserve_physical (s0 sf : State) (base : BitVec 64) (len : Nat)
    (hfit : base.toNat + len ≤ 2^64) (hcan : s0.mem.canMap base len = true)
    (hperm : sf.mem.perm =
      ((s0.mem.mapZero base len).setPermNonFrozen base len Perm.protNone).perm)
    (hphys : sf.physMemAvail = s0.physMemAvail) :
    physPlusRw sf = physPlusRw s0 := by
  have hb := raw_vm_reserve_balance hfit hcan
  unfold physPlusRw
  rw [hphys, rwBytes_congr (fun a => congrFun hperm a), hb]

theorem raw_munmap_physical (s0 sf : State) (base : BitVec 64) (len : Nat)
    (hfit : base.toNat + len ≤ 2^64)
    (hperm : sf.mem.perm = (s0.mem.unmapNonFrozen base len).perm)
    (hphys : sf.physMemAvail = s0.physMemAvail + s0.mem.countRw base len) :
    physPlusRw sf = physPlusRw s0 := by
  have hb := raw_vm_unmap_balance s0.mem base len hfit
  unfold physPlusRw
  rw [hphys, rwBytes_congr (fun a => congrFun hperm a)]
  omega

theorem raw_mmap_decommit_physical (s0 sf : State) (base : BitVec 64) (len : Nat)
    (hfit : base.toNat + len ≤ 2^64)
    (hcount : s0.mem.countRw base len = len)
    (hperm : sf.mem.perm =
      (((s0.mem.unmapNonFrozen base len).mapZero base len).setPermNonFrozen
        base len Perm.protNone).perm)
    (hphys : sf.physMemAvail = s0.physMemAvail + len) :
    physPlusRw sf = physPlusRw s0 := by
  have hb := raw_vm_decommit_balance s0.mem base len hfit
  unfold physPlusRw
  rw [hphys, rwBytes_congr (fun a => congrFun hperm a)]
  omega

/-- Internal accounting refinement of an actual VM wrapper. All original
normal and abnormal clauses remain present. -/
def rawVmPhysicalSpec {α : Type} (spec : Spec α) : Spec α :=
  { spec with
    post := fun x s0 sf => ⌜physPlusRw sf = physPlusRw s0⌝ ∗ spec.post x s0 sf
    onOom := fun x s0 sf => ⌜physPlusRw sf = physPlusRw s0⌝ ∗ spec.onOom x s0 sf }

theorem raw_vm_physical_ok {α : Type} {P : Program} {entry : BitVec 64}
    {spec : Spec α} (h : subroutine_ok P entry spec)
    (hnormal : ∀ x R s0 sf, (s0.mem ⊨ spec.pre x s0 ∗ R) →
      (sf.mem ⊨ spec.post x s0 sf ∗ R) → physPlusRw sf = physPlusRw s0)
    (hoom : ∀ x R s0 sf, (s0.mem ⊨ spec.pre x s0 ∗ R) →
      (sf.mem ⊨ spec.onOom x s0 sf ∗ R) → physPlusRw sf = physPlusRw s0) :
    subroutine_ok P entry (rawVmPhysicalSpec spec) := by
  refine subroutine_ok_iff.mpr fun x R s0 hpc hrun hpre hsp => ?_
  have hex := subroutine_ok_iff.mp h x R s0 hpc hrun hpre hsp
  refine hex.mono_outcome fun sf hout => ?_
  dsimp only [SubroutineOutcome] at hout ⊢
  rcases hout with ⟨hret, habi, hp⟩ | hpanic | hexit | ⟨hstatus, hp⟩
  · left
    refine ⟨hret, habi, ?_⟩
    change sf.mem ⊨ (⌜physPlusRw sf = physPlusRw s0⌝ ∗ spec.post x s0 sf) ∗ R
    rw [sepConj_assoc, satisfies_pure_sepConj]
    exact ⟨hnormal x R s0 sf hpre hp, hp⟩
  · exact Or.inr (Or.inl hpanic)
  · exact Or.inr (Or.inr (Or.inl hexit))
  · right; right; right
    refine ⟨hstatus, ?_⟩
    change sf.mem ⊨ (⌜physPlusRw sf = physPlusRw s0⌝ ∗ spec.onOom x s0 sf) ∗ R
    rw [sepConj_assoc, satisfies_pure_sepConj]
    exact ⟨hoom x R s0 sf hpre hp, hp⟩

/-- Complete actual Tier C anonymous-RW mmap, SVC and syscall-return helper,
with exact physical conservation at normal return and terminal OOM. -/
theorem rawAllocator_mmapRw_physical_ok [RlpRawPlaced] (tp : BitVec 64)
    (errnoVal : BitVec 32) (rawLen : Nat)
    (hpos : 0 < rawLen) (hmax : rawLen ≤ 2^63 - 2) :
    subroutine_ok (rawPC33.rebase rawPl33.base (fun _ => none)) rawPl33.base
      (rawVmPhysicalSpec (alloyRlpTierCHeapMultiLib.withCodeLoaded rawMpl
        (rawAllocatorMmapRwSpec tp errnoVal rawLen))) := by
  apply raw_vm_physical_ok (rawAllocator_mmapRw_ok tp errnoVal rawLen hpos hmax)
  · intro x R s0 sf _ hp
    simp only [MultiPlacedLib.withCodeLoaded, rawAllocatorMmapRwSpec,
      sepExists_sepConj_left] at hp
    rw [satisfies_sepExists] at hp
    obtain ⟨base, hp⟩ := hp
    simp only [sepConj_assoc, satisfies_pure_sepConj] at hp
    rcases hp.1 with ⟨_, _, _, _, _, _, hfit, _, hperm, hphys, hbudget, hcan⟩
    exact raw_mmap_rw_physical s0 sf base (pageAlignUp rawLen) (by omega)
      hcan hbudget hperm hphys
  · intro x R s0 sf _ hp
    simp only [MultiPlacedLib.withCodeLoaded, rawAllocatorMmapRwSpec,
      satisfies_pure_sepConj] at hp
    exact raw_mprotect_oom_physical s0 sf hp.1.2.2.2.1 hp.1.2.2.2.2.1

/-- Fresh PROT_NONE mmap reserves VA without changing physical potential,
including the actual no-gap terminal outcome. -/
theorem rawAllocator_mmapReserve_physical_ok [RlpRawPlaced] (tp : BitVec 64)
    (errnoVal : BitVec 32) (rawLen : Nat)
    (hpos : 0 < rawLen) (hmax : rawLen ≤ 2^63 - 2) :
    subroutine_ok (rawPC33.rebase rawPl33.base (fun _ => none)) rawPl33.base
      (rawVmPhysicalSpec (alloyRlpTierCHeapMultiLib.withCodeLoaded rawMpl
        (rawAllocatorMmapReserveSpec tp errnoVal rawLen))) := by
  apply raw_vm_physical_ok (rawAllocator_mmapReserve_ok tp errnoVal rawLen hpos hmax)
  · intro x R s0 sf _ hp
    simp only [MultiPlacedLib.withCodeLoaded, rawAllocatorMmapReserveSpec,
      sepExists_sepConj_left] at hp
    rw [satisfies_sepExists] at hp
    obtain ⟨base, hp⟩ := hp
    simp only [sepConj_assoc, satisfies_pure_sepConj] at hp
    rcases hp.1 with ⟨_, _, _, _, _, _, hfit, _, hperm, hphys, hcan⟩
    exact raw_mmap_reserve_physical s0 sf base (pageAlignUp rawLen) (by omega)
      hcan hperm hphys
  · intro x R s0 sf _ hp
    simp only [MultiPlacedLib.withCodeLoaded, rawAllocatorMmapReserveSpec,
      satisfies_pure_sepConj] at hp
    exact raw_mprotect_oom_physical s0 sf hp.1.2.2.2.1 hp.1.2.2.2.2.1

/-- Complete actual munmap restores physical bytes exactly, including its
VM-wait and syscall-return calls; no OOM outcome is possible. -/
theorem rawAllocator_munmap_physical_ok [RlpRawPlaced] (addr : BitVec 64) (rawLen : Nat)
    (hpos : 0 < rawLen) (hal : 4096 ∣ addr.toNat)
    (hfit : addr.toNat + pageAlignUp rawLen ≤ 2^48) :
    subroutine_ok (rawPC37.rebase rawPl37.base (fun _ => none)) rawPl37.base
      (rawVmPhysicalSpec (alloyRlpTierCHeapMultiLib.withCodeLoaded rawMpl
        (rawAllocatorMunmapSpec addr rawLen))) := by
  apply raw_vm_physical_ok (rawAllocator_munmap_ok addr rawLen hpos hal hfit)
  · intro x R s0 sf _ hp
    simp only [MultiPlacedLib.withCodeLoaded, rawAllocatorMunmapSpec,
      sepConj_assoc, satisfies_pure_sepConj] at hp
    rcases hp.1 with ⟨_, _, _, _, hperm, hphys, _⟩
    exact raw_munmap_physical s0 sf addr (pageAlignUp rawLen) (by omega) hperm hphys
  · intro x R s0 sf _ hp
    simp [MultiPlacedLib.withCodeLoaded, rawAllocatorMunmapSpec] at hp


/-- Actual MAP_FIXED decommit, VM-wait and syscall-return conserve the
physical potential. The original owned bytes justify the full refund. -/
theorem rawAllocator_mmapDecommit_physical_ok [RlpRawPlaced] (tp addr : BitVec 64)
    (errnoVal : BitVec 32) (bs : List (BitVec 8)) (len : Nat)
    (hbs : bs.length = len) (hpos : 0 < len) (hl : 4096 ∣ len)
    (hmin : 65536 ≤ addr.toNat) (ha : 4096 ∣ addr.toNat)
    (hfit : addr.toNat + len ≤ 2^48) :
    subroutine_ok (rawPC33.rebase rawPl33.base (fun _ => none)) rawPl33.base
      (rawVmPhysicalSpec (alloyRlpTierCHeapMultiLib.withCodeLoaded rawMpl
        (rawAllocatorMmapDecommitSpec tp addr errnoVal bs len))) := by
  apply raw_vm_physical_ok
    (rawAllocator_mmapDecommit_ok tp addr errnoVal bs len hbs hpos hl hmin ha hfit)
  · intro x R s0 sf hpre hp
    have hown := hpre
    simp only [MultiPlacedLib.withCodeLoaded, rawAllocatorMmapDecommitSpec,
      sepConj_assoc, satisfies_pure_sepConj] at hown
    have hbytes := Satisfies.of_sep_left
      (Satisfies.of_sep_right (Satisfies.of_sep_right hown.2))
    have hreg := Satisfies.mono
      ((IsBlock.pointsToBytes addr bs).entails (IsBlock.memRegion addr bs.length)
        fun _ _ => trivial) hbytes
    rw [hbs] at hreg
    have hreg' : s0.mem ⊨ memRegion addr len ∗ emp := by
      simpa only [sepConj_emp] using hreg
    have hcount := Satisfies.countRw_eq_of_memRegion hreg'
    simp only [MultiPlacedLib.withCodeLoaded, rawAllocatorMmapDecommitSpec,
      sepConj_assoc, satisfies_pure_sepConj] at hp
    rcases hp.1 with ⟨_, _, _, _, hperm, hphys⟩
    exact raw_mmap_decommit_physical s0 sf addr len (by omega) hcount hperm hphys
  · intro x R s0 sf _ hp
    simp [MultiPlacedLib.withCodeLoaded, rawAllocatorMmapDecommitSpec] at hp

end CaseStudies.AlloyRlp.Proofs.Raw
