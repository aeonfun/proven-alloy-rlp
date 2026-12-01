module

public import CaseStudies.AlloyRlp.Proofs.HeapPlaced
public import VerifiedLibraries.Musl.Proofs.MemOps
public import ProofLib.MallocngBridge
public import ProofLib.SepLogic.WP.StepsProcess
public import ProofLib.Process.OracleEq

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Musl

/-- The copied bytes and exact process preservation of the actual memcpy
block used by String. Source bytes are read-only. -/
def heapStringMemcpySpec :=
  { memcpyROSymSpec with post := fun x s0 sf =>
      ⌜MallocngProcPreserved s0 sf ∧ sf.brk = s0.brk ∧ sf.mem.perm = s0.mem.perm⌝ ∗ memcpyROSymSpec.post x s0 sf }

def heapStringMemcpyMetadataSpec :=
  { memcpyROSymSpec with post := fun x s0 sf =>
      ⌜sf.oracle = s0.oracle ∧ sf.symtab = s0.symtab⌝ ∗ memcpyROSymSpec.post x s0 sf }

/-- The existing symbolic instruction proof covers all 99 actual memcpy
instructions, including every small-copy and aligned-loop size class. -/
theorem heapStringMemcpy_pure_metadata (base : BitVec 64) :
    subroutine_ok (Process.pureWordsProg base memcpySymWords) base heapStringMemcpyMetadataSpec := by
  have hw : (Process.pureWordsProg base memcpySymWords).hasWords base memcpySymWords :=
    Process.pureWordsProg_hasWords (by decide) (by
      change ((List.range memcpySymWords.length).all fun i =>
        (Process.pureWordsProg 0#64 memcpySymWords).readWordOff (4 * i) == memcpySymWords[i]?) = true
      decide)
  have ht := memcpyRO_codeAt_ok_sym (Process.pureWordsProg base memcpySymWords) base hw
  apply subroutine_ok_of_steps_outcome
  intro x R s0 hpc hrun hpre hsp hcl
  obtain ⟨sf, hs, hout⟩ := subroutine_ok_elim_steps_outcome ht x R s0 hpc hrun hpre hsp hcl
  refine ⟨sf, hs, ?_⟩
  rcases hout with ⟨hret, hcc, hpost⟩ | ⟨_, hp⟩ | ⟨_, _, he⟩ | ⟨_, ho⟩
  · exact Or.inl ⟨hret, hcc, Satisfies.mono (sepConj_mono_left
      (Entails.pure_right ⟨hs.oracle_eq_of_standard rfl (fun _ => rfl), hs.symtab_eq⟩
        (Entails.refl _))) hpost⟩
  · exact False.elim (not_satisfies_false_sepConj hp)
  · exact False.elim (not_satisfies_false_sepConj he)
  · exact False.elim (not_satisfies_false_sepConj ho)

/-- No library-wide allocator loading assumption is needed for memcpy: its
99-instruction prefix is checked directly against extracted block 41. -/
theorem heapStringMemcpy_placed [RlpHeapPlaced] (svc : State → State) :
    subroutine_ok ((alloyRlpHeapMultiLib.blockProgram heapMpl 41).withSvc svc)
      (heapMpl.base 41) heapStringMemcpySpec := by
  have hw : ((alloyRlpHeapMultiLib.blockProgram heapMpl 41).withSvc svc).hasWords
      (heapMpl.base 41) memcpySymWords := by
    have ht := (MultiPlacedLib.hasWords_of_checkSegment (lib := alloyRlpHeapMultiLib)
      (mpl := heapMpl) (i := 41) (fo := 0) (ws := memcpySymWords) (R := [])
      (X := fun _ => none) (svc := svc) (by decide) RlpHeapPlaced.placeable (by decide)).1
    simpa [patchRelocs, MultiPlacedLib.blockProgram, Program.withSvc, PlacedLib.program] using ht
  have ha : (Process.pureWordsProg (heapMpl.base 41) memcpySymWords).allInstrs
      (fun i => !i.isSvc && !i.isMsrTpidrEl0) = true := by
    change (Process.pureWordsProg 0#64 memcpySymWords).allInstrs _ = true
    decide
  have ht := subroutine_ok_lift_pureWords_process
    (heapStringMemcpy_pure_metadata (heapMpl.base 41)) ha hw
    (fun _ => MultiPlacedLib.externAt?_blockProgram_none _ _ _ _)
    (h_ne := by decide) (h_pre_mem := by intros; rfl) (h_post_mem := by intros; rfl)
  apply subroutine_ok_mono_entails (spec' := heapStringMemcpySpec) ht (fun _ _ => Entails.refl _)
  intro x s0 sf
  apply Entails.pure_left
  rintro ⟨hfs, htr, htp, hsig, hbrk, hstart, hphys, hperm⟩
  apply Entails.pure_left
  rintro ⟨horacle, hsym⟩
  exact Entails.pure_right ⟨⟨hfs, htr, htp, hstart, horacle, hsym, hsig⟩, hbrk, funext hperm⟩ (Entails.refl _)

/-- The real memcpy may be called from any unhooked heap block, with no
allocator or copy-result premise. -/
theorem heapStringMemcpy_cross [RlpHeapPlaced] (P : Program)
    (hno : ∀ pc, P.externAt? pc = none) :
    subroutine_ok P (heapMpl.base 41)
      (alloyRlpHeapMultiLib.withCodeLoaded heapMpl heapStringMemcpySpec) := by
  apply subroutine_ok_of_steps_outcome
  intro x R s0 hpc hrun hpre hsp _
  have hm : s0.mem ⊨ ⌜alloyRlpHeapMultiLib.CodeLoaded heapMpl s0.mem⌝ ∗
      (heapStringMemcpySpec.pre x s0 ∗ R) := by
    simpa only [MultiPlacedLib.withCodeLoaded,
      sepConj_comm (heapStringMemcpySpec.pre x s0) ⌜alloyRlpHeapMultiLib.CodeLoaded heapMpl s0.mem⌝,
      sepConj_assoc] using hpre
  rw [satisfies_pure_sepConj] at hm
  have hcl : ((alloyRlpHeapMultiLib.blockProgram heapMpl 41).withSvc P.svc).CodeLoaded s0.mem :=
    (hm.1 41 (by decide)).of_base_code rfl rfl
  obtain ⟨sf, hs, hout⟩ := subroutine_ok_elim_steps_outcome
    (heapStringMemcpy_placed P.svc) x R s0 hpc hrun hm.2 hsp hcl
  exact ⟨sf, Steps.of_sameHooks (P := P)
    (Q := (alloyRlpHeapMultiLib.blockProgram heapMpl 41).withSvc P.svc)
    (by intro pc; rw [hno]; exact MultiPlacedLib.externAt?_blockProgram_none _ _ _ _) rfl hs, hout⟩

end CaseStudies.AlloyRlp.Proofs
