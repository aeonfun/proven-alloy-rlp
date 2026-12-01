module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawMprotect
import all ProofLib.MallocngBridge
import all ProofLib.Hoare.SubroutineOk

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

/- Re-export two already kernel-proved counting lemmas under local names.
The upstream declarations are private; their exact proofs, including every
range/permission premise, remain dependencies of these audited aliases. -/
open Lean Meta Elab Command in
run_cmd do
  for (suffix, target) in
      [(".ProofLib.rwBytes_setPermNonFrozen_rw", `raw_mprotect_rw_balance),
       (".ProofLib.countRw_le_len", `raw_mprotect_count_le)] do
    let env ← getEnv
    let some (name, ci) := env.constants.toList.find? (fun (n, _) =>
      n.toString.startsWith "_private.ProofLib.MallocngBridge." &&
        n.toString.endsWith suffix)
      | throwError "missing upstream counting lemma {suffix}"
    let .thmInfo thm := ci | throwError "expected a proved theorem"
    let targetName := `CaseStudies.AlloyRlp.Proofs.Raw ++ target
    liftTermElabM do
      addDecl (.thmDecl { name := targetName, levelParams := thm.levelParams, type := thm.type, value := mkConst name (thm.levelParams.map Level.param) })

/-- The exact normal permission/physical effects of the proved real
RW-mprotect wrapper cannot decrease physical-plus-RW potential. The weaker
inequality suffices for resource discharge and does not require assuming
that the subtraction's physical budget was large enough. -/
theorem raw_mprotect_normal_physical (s0 sf : State) (addr : BitVec 64) (len : Nat)
    (hfit : addr.toNat + len ≤ 2^64)
    (hnf : s0.mem.allPerm (fun p => !p.frozen) addr len = true)
    (hmap : s0.mem.allPerm (·.mapped) addr len = true)
    (hp : sf.mem.perm = (s0.mem.setPermNonFrozen addr len Perm.rw).perm)
    (hphys : sf.physMemAvail = s0.physMemAvail - (len - s0.mem.countRw addr len)) :
    physPlusRw s0 ≤ physPlusRw sf := by
  have hb := raw_mprotect_rw_balance hfit hnf hmap
  have hc := raw_mprotect_count_le s0.mem addr len
  have hr : rwBytes sf.mem = rwBytes (s0.mem.setPermNonFrozen addr len Perm.rw) :=
    rwBytes_congr (fun a => congrFun hp a)
  unfold physPlusRw
  rw [hphys, hr]
  omega

/-- Unlike a coarse OOM accounting condition, the actual mprotect wrapper
proves unchanged permissions and physical budget at terminal OOM. -/
theorem raw_mprotect_oom_physical (s0 sf : State)
    (hp : sf.mem.perm = s0.mem.perm) (hphys : sf.physMemAvail = s0.physMemAvail) :
    physPlusRw sf = physPlusRw s0 := by
  unfold physPlusRw
  rw [hphys, rwBytes_congr (fun a => congrFun hp a)]

/-- Internal strengthening of the already proved wrapper effects. This
definition is not a replacement for any reviewed decoder contract. -/
def rawMprotectPhysicalSpec (mpl : MultiPlacement) (addr : BitVec 64)
    (bs : List (BitVec 8)) (len : Nat) : Spec Unit :=
  { rawAllocatorMprotectSpec mpl addr bs len with
    post := fun x s0 sf => ⌜physPlusRw s0 ≤ physPlusRw sf⌝ ∗
      (rawAllocatorMprotectSpec mpl addr bs len).post x s0 sf
    onOom := fun x s0 sf => ⌜physPlusRw sf = physPlusRw s0⌝ ∗
      (rawAllocatorMprotectSpec mpl addr bs len).onOom x s0 sf }

/-- Physical accounting for the complete actual Tier C mprotect wrapper,
including its syscall-return helper and terminal OOM. The permission and
range premises are precisely those of its already proved owned-page call. -/
theorem rawAllocator_mprotect_physical_ok [RlpRawPlaced] (addr : BitVec 64)
    (bs : List (BitVec 8)) (len : Nat) (hbs : bs.length = len)
    (hpos : 0 < len) (hl_al : 4096 ∣ len) (ha_al : 4096 ∣ addr.toNat)
    (hfit : addr.toNat + len ≤ 2^48) :
    subroutine_ok (rawPC35.rebase rawPl35.base (fun _ => none)) rawPl35.base
      (alloyRlpTierCHeapMultiLib.withCodeLoaded rawMpl
        (rawMprotectPhysicalSpec rawMpl addr bs len)) := by
  refine subroutine_ok_iff.mpr fun x R s0 hpc hrun hpre hsp => ?_
  have hpreOld : s0.mem ⊨
      (alloyRlpTierCHeapMultiLib.withCodeLoaded rawMpl
        (rawAllocatorMprotectSpec rawMpl addr bs len)).pre x s0 ∗ R := hpre
  have hprePN := hpreOld
  simp only [MultiPlacedLib.withCodeLoaded, rawAllocatorMprotectSpec,
    sepConj_assoc, satisfies_pure_sepConj] at hprePN
  have hpn := Satisfies.of_sep_right (Satisfies.of_sep_right hprePN.2)
  have hnf : s0.mem.allPerm (fun p => !p.frozen) addr len = true := by
    rw [← hbs]
    exact Satisfies.allPerm_not_frozen_of_pointsToBytesProtNone hpn
  have hmap : s0.mem.allPerm (·.mapped) addr len = true := by
    rw [← hbs]
    exact Satisfies.allPerm_mapped_of_pointsToBytesProtNone hpn
  have hex := subroutine_ok_iff.mp
    (rawAllocator_mprotectRw_ok addr bs len hbs hpos hl_al ha_al hfit)
    x R s0 hpc hrun hpreOld hsp
  refine hex.mono_outcome fun sf hout => ?_
  dsimp only [SubroutineOutcome] at hout ⊢
  rcases hout with ⟨hret, habi, hp⟩ | hpanic | hexit | ⟨hoom, hp⟩
  · left
    refine ⟨hret, habi, ?_⟩
    have hp' := hp
    simp only [MultiPlacedLib.withCodeLoaded, rawAllocatorMprotectSpec,
      sepConj_assoc, satisfies_pure_sepConj] at hp'
    rcases hp'.1 with ⟨_, _, _, _, hperm, hphys⟩
    have hmono := raw_mprotect_normal_physical s0 sf addr len (by omega) hnf hmap hperm hphys
    change sf.mem ⊨ (⌜physPlusRw s0 ≤ physPlusRw sf⌝ ∗
      (rawAllocatorMprotectSpec rawMpl addr bs len).post x s0 sf) ∗ R
    rw [sepConj_assoc, satisfies_pure_sepConj]
    exact ⟨hmono, hp⟩
  · exact Or.inr (Or.inl hpanic)
  · exact Or.inr (Or.inr (Or.inl hexit))
  · right; right; right
    refine ⟨hoom, ?_⟩
    have hp' := hp
    simp only [MultiPlacedLib.withCodeLoaded, rawAllocatorMprotectSpec,
      satisfies_pure_sepConj] at hp'
    rcases hp'.1 with ⟨_, _, _, hperm, _, hphys, _⟩
    have heq := raw_mprotect_oom_physical s0 sf hperm hphys
    change sf.mem ⊨ (⌜physPlusRw sf = physPlusRw s0⌝ ∗
      (rawAllocatorMprotectSpec rawMpl addr bs len).onOom x s0 sf) ∗ R
    rw [sepConj_assoc, satisfies_pure_sepConj]
    exact ⟨heq, hp⟩

end CaseStudies.AlloyRlp.Proofs.Raw
