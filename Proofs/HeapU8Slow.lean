module

public import CaseStudies.AlloyRlp.Proofs.HeapPlaced
public import CaseStudies.AlloyRlp.Proofs.U8Slow
public import ProofLib.MallocngBridge
public import ProofLib.Process.OracleEq
import all CaseStudies.AlloyRlp.Proofs.U8Slow

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib ProofLib.ProgramReflection ProofLib.GenPlacedFetches

gen_block_fetches heap 0 alloyRlpHeapMultiLib RlpHeapPlaced 104 rebase rho sub [0 → 412]

def heapU8SlowCharSyms := sym_chars_of% heapProg0
theorem heapU8SlowSyms_eq : heapLib0.text.symbols = toStringSymbols heapU8SlowCharSyms := rfl
theorem heapU8SlowSyms_fresh : allFreshCharSymbols heapU8SlowCharSyms = true := by decide
gen_placed_fnOffs heapPC0 heapLib0 heapU8SlowCharSyms heapU8SlowSyms_eq heapU8SlowSyms_fresh

theorem heap_u8Slow_code : heapLib0.text.code = rlpLib4.text.code := by decide
theorem heap_u8Slow_relocs : heapLib0.text.relocs = [] := by decide

@[simp, arm64_norm, wp_norm] theorem heapU8Slow_address [RlpHeapPlaced] (i : Nat) :
    (alloyRlpHeapMultiLib.blockPlacement heapMpl i).ρ
      "alloy_rlp::decode::decode_integer_slow::<1>" = heapPl0.base := by
  have hl : lookupBlockSym "alloy_rlp::decode::decode_integer_slow::<1>"
      alloyRlpHeapMultiLib.blocks = some (0, 0) := by decide
  simp [MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, hl, heapPl0]

/- Reinstantiate the existing instruction-level proof at the heap view's fetch
lemmas. This generates ordinary theorem declarations, checked by Lean's kernel;
it neither assumes a Tier A placement nor adds a runtime hook. -/
open Lean Meta Elab Command in
run_cmd do
  let ns := `CaseStudies.AlloyRlp.Proofs
  let replacements : List (Name × Name) :=
    [(`CaseStudies.AlloyRlp.Proofs.RlpPlaced, ``RlpHeapPlaced),
     (`CaseStudies.AlloyRlp.Proofs.RlpPlaced.mpl, ``RlpHeapPlaced.mpl),
     (`CaseStudies.AlloyRlp.Proofs.RlpPlaced.placeable, ``RlpHeapPlaced.placeable)] ++
    (["PC", "Pl", "Lib", "Prog", "Tree"].map fun part =>
      (ns ++ Name.mkSimple ("rlp" ++ part ++ "4"), ns ++ Name.mkSimple ("heap" ++ part ++ "0"))) ++
    [(`CaseStudies.AlloyRlp.Proofs.rlpMpl, ``heapMpl)]
  let translate := fun (e : Expr) => e.replace fun
    | .const n us =>
      if let some (_, newName) := replacements.find? (fun p => p.1 == n) then
        some (.const newName us)
      else if n.getPrefix == ns && n.getString!.startsWith "rlpPC4_" then
        some (.const (ns ++ Name.mkSimple (n.getString!.replace "rlpPC4_" "heapPC0_")) us)
      else none
    | _ => none
  for (source, target) in [(`u8slow_empty, `heapU8Slow_empty), (`u8slow_cons, `heapU8Slow_cons)] do
    let .thmInfo ci ← getConstInfo (ns ++ source) | throwError "expected a proved theorem"
    liftTermElabM do
      addDecl (.thmDecl {
        name := ns ++ target
        levelParams := ci.levelParams
        type := translate ci.type
        value := translate ci.value })

theorem heapU8Slow_ok [RlpHeapPlaced] (bytes : List UInt8) :
    let prog := heapPC0.rebase heapPl0.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "alloy_rlp::decode::decode_integer_slow::<1>")
      (u8FallbackSpec bytes) := by
  cases bytes with
  | nil => exact heapU8Slow_empty
  | cons first tail => exact heapU8Slow_cons first tail

def heapU8SlowWords : List (BitVec 32) :=
  (List.range 104).map fun i => heapLib0.text.wordAt (4 * i)

theorem heapU8Slow_words_code [RlpHeapPlaced] :
    (heapPC0.rebase heapPl0.base (fun _ => none)).code =
      (Process.pureWordsProg heapPl0.base heapU8SlowWords).code := by
  change heapLib0.text.patched heapPl0 = heapU8SlowWords.flatMap Program.wordToBytesLE
  simp only [CodeBlock.patched, CodeBlock.patchedWord, CodeBlock.relocAt?,
    heap_u8Slow_relocs, List.find?_nil, heapU8SlowWords, List.flatMap_map]
  rfl

theorem heap_subroutine_relabel {α : Type} {P Q : Program}
    {entry : BitVec 64} {spec : Spec α}
    (hp : ∀ pc, P.externAt? pc = none) (hq : ∀ pc, Q.externAt? pc = none)
    (hb : P.base = Q.base) (hc : P.code = Q.code) (hsvc : P.svc = Q.svc)
    (hs : subroutine_ok P entry spec) : subroutine_ok Q entry spec := by
  apply subroutine_ok_of_steps_outcome
  intro x R s0 hpc hrun hpre hsp hcl
  obtain ⟨sf, hsteps, hout⟩ := subroutine_ok_elim_steps_outcome hs x R s0 hpc hrun hpre hsp
    (hcl.of_base_code hb hc)
  exact ⟨sf, Steps.of_sameHooks (by intro pc; rw [hp, hq]) hsvc hsteps, hout⟩

theorem heapU8Slow_pureWords_ok [RlpHeapPlaced] (bytes : List UInt8) :
    subroutine_ok (Process.pureWordsProg heapPl0.base heapU8SlowWords) heapPl0.base
      (u8FallbackSpec bytes) := by
  have ht := heapU8Slow_ok bytes
  dsimp only at ht
  simp only [Program.fnAddr_rebase, heapPC0_fnOff_0x0, BitVec.add_zero] at ht
  exact heap_subroutine_relabel
    (fun _ => PlacedLib.externAt?_program_rebase_none _ _ _ _)
    (fun _ => rfl) rfl heapU8Slow_words_code rfl ht

def heapU8FallbackMetadataSpec (bytes : List UInt8) : Spec (BitVec 64 × BitVec 64 × BitVec 64) :=
  { u8FallbackSpec bytes with post := fun x s0 sf =>
      ⌜sf.oracle = s0.oracle ∧ sf.symtab = s0.symtab⌝ ∗ (u8FallbackSpec bytes).post x s0 sf }

theorem heapU8Slow_pureWords_metadata_ok [RlpHeapPlaced] (bytes : List UInt8) :
    subroutine_ok (Process.pureWordsProg heapPl0.base heapU8SlowWords) heapPl0.base
      (heapU8FallbackMetadataSpec bytes) := by
  apply subroutine_ok_of_steps_outcome
  intro x R s0 hpc hrun hpre hsp hcl
  obtain ⟨sf, hs, hout⟩ := subroutine_ok_elim_steps_outcome
    (heapU8Slow_pureWords_ok bytes) x R s0 hpc hrun hpre hsp hcl
  refine ⟨sf, hs, ?_⟩
  rcases hout with ⟨hret, hcc, hpost⟩ | ⟨_, hp⟩ | ⟨_, _, he⟩ | ⟨_, ho⟩
  · refine Or.inl ⟨hret, hcc, ?_⟩
    exact Satisfies.mono (sepConj_mono_left
      (Entails.pure_right ⟨hs.oracle_eq_of_standard rfl (fun _ => rfl), hs.symtab_eq⟩
        (Entails.refl _))) hpost
  · exact False.elim (not_satisfies_false_sepConj hp)
  · exact False.elim (not_satisfies_false_sepConj he)
  · exact False.elim (not_satisfies_false_sepConj ho)

def heapU8FallbackSpec (bytes : List UInt8) : Spec (BitVec 64 × BitVec 64 × BitVec 64) :=
  { u8FallbackSpec bytes with post := fun x s0 sf =>
      ⌜VerifiedLibraries.Mallocng.MallocngProcPreserved s0 sf⌝ ∗ (u8FallbackSpec bytes).post x s0 sf }

theorem heapU8Slow_process_ok [RlpHeapPlaced] (bytes : List UInt8) (svc : State → State) :
    subroutine_ok ((heapPC0.rebase heapPl0.base (fun _ => none)).withSvc svc) heapPl0.base
      (heapU8FallbackSpec bytes) := by
  have hw : ((heapPC0.rebase heapPl0.base (fun _ => none)).withSvc svc).hasWords
      heapPl0.base heapU8SlowWords := by
    have ht := (MultiPlacedLib.hasWords_of_checkSegment (lib := alloyRlpHeapMultiLib)
      (mpl := heapMpl) (i := 0) (fo := 0) (ws := heapU8SlowWords) (R := [])
      (X := fun _ => none) (svc := svc) (by decide) RlpHeapPlaced.placeable (by decide)).1
    have hb : (alloyRlpHeapMultiLib.blockPlacement heapMpl 0).base = heapMpl.base 0 :=
      heapPl0_base
    simpa [patchRelocs, heapPC0, heapPl0, heapLib0, MultiPlacedLib.blockProgram,
      Program.rebase, Program.withSvc, PlacedLib.program, hb] using ht
  have ha : (Process.pureWordsProg heapPl0.base heapU8SlowWords).allInstrs
      (fun i => !i.isSvc && !i.isMsrTpidrEl0) = true := by
    change (Process.pureWordsProg 0#64 heapU8SlowWords).allInstrs _ = true
    decide
  have ht := subroutine_ok_lift_pureWords_process
    (heapU8Slow_pureWords_metadata_ok bytes) ha hw
    (fun _ => PlacedLib.externAt?_program_rebase_none _ _ _ _)
    (h_ne := by decide) (h_pre_mem := by intros; rfl) (h_post_mem := by intros; rfl)
  apply subroutine_ok_mono_entails (spec' := heapU8FallbackSpec bytes) ht (fun _ _ => Entails.refl _)
  intro x s0 sf
  apply Entails.pure_left
  rintro ⟨hfs, htr, htp, hsig, hbrk, hstart, hphys, hperm⟩
  apply Entails.pure_left
  rintro ⟨horacle, hsym⟩
  exact Entails.pure_right ⟨hfs, htr, htp, hstart, horacle, hsym, hsig⟩ (Entails.refl _)

theorem heapU8Slow_cross [RlpHeapPlaced] (P : Program)
    (hext : ∀ pc, P.externAt? pc = none) (bytes : List UInt8) :
    subroutine_ok P heapPl0.base
      (alloyRlpHeapMultiLib.withCodeLoaded heapMpl (heapU8FallbackSpec bytes)) := by
  apply subroutine_ok_of_steps_outcome
  intro x R s0 hpc hrun hpre hsp _
  have hpre' : s0.mem ⊨ ⌜alloyRlpHeapMultiLib.CodeLoaded heapMpl s0.mem⌝ ∗
      ((heapU8FallbackSpec bytes).pre x s0 ∗ R) := by
    simpa [MultiPlacedLib.withCodeLoaded, sepConj_assoc] using hpre
  rw [satisfies_pure_sepConj] at hpre'
  have hcl : ((heapPC0.rebase heapPl0.base (fun _ => none)).withSvc P.svc).CodeLoaded s0.mem :=
    (hpre'.1 0 (by decide)).of_base_code rfl rfl
  obtain ⟨sf, hs, hout⟩ := subroutine_ok_elim_steps_outcome
    (heapU8Slow_process_ok bytes P.svc) x R s0 hpc hrun hpre'.2 hsp hcl
  exact ⟨sf, Steps.of_sameHooks (P := P)
    (Q := (heapPC0.rebase heapPl0.base (fun _ => none)).withSvc P.svc)
    (by intro pc; rw [hext]; exact PlacedLib.externAt?_program_rebase_none _ _ _ _)
    rfl hs, hout⟩

end CaseStudies.AlloyRlp.Proofs
