module

public import CaseStudies.AlloyRlp.Proofs.NestedChildPlaced
public import CaseStudies.AlloyRlp.Proofs.U8Slow
public import ProofLib.MallocngBridge
public import ProofLib.Process.OracleEq
import all CaseStudies.AlloyRlp.Proofs.U8Slow

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib ProofLib.ProgramReflection ProofLib.GenPlacedFetches

gen_block_fetches nestedChild 1 alloyRlpTierCHeapMultiLib RlpTierCHeapPlaced 104 rebase rho sub [0 → 412]

def nestedChildU8SlowCharSyms := sym_chars_of% nestedChildProg1
theorem nestedChildU8SlowSyms_eq : nestedChildLib1.text.symbols = toStringSymbols nestedChildU8SlowCharSyms := rfl
theorem nestedChildU8SlowSyms_fresh : allFreshCharSymbols nestedChildU8SlowCharSyms = true := by decide
gen_placed_fnOffs nestedChildPC1 nestedChildLib1 nestedChildU8SlowCharSyms nestedChildU8SlowSyms_eq nestedChildU8SlowSyms_fresh

theorem nested_child_u8Slow_code : nestedChildLib1.text.code = rlpLib4.text.code := by decide
theorem nested_child_u8Slow_relocs : nestedChildLib1.text.relocs = [] := by decide

@[simp, arm64_norm, wp_norm] theorem nestedChildU8Slow_address [RlpTierCHeapPlaced] (i : Nat) :
    (alloyRlpTierCHeapMultiLib.blockPlacement nestedMpl i).ρ
      "alloy_rlp::decode::decode_integer_slow::<1>" = nestedChildPl1.base := by
  have hl : lookupBlockSym "alloy_rlp::decode::decode_integer_slow::<1>"
      alloyRlpTierCHeapMultiLib.blocks = some (1, 0) := by decide
  simp [MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, hl, nestedChildPl1]

/- Reinstantiate the existing instruction-level proof at the heap view's fetch
lemmas. This generates ordinary theorem declarations, checked by Lean's kernel;
it neither assumes a Tier A placement nor adds a runtime hook. -/
open Lean Meta Elab Command in
run_cmd do
  let ns := `CaseStudies.AlloyRlp.Proofs
  let replacements : List (Name × Name) :=
    [(`CaseStudies.AlloyRlp.Proofs.RlpPlaced, ``RlpTierCHeapPlaced),
     (`CaseStudies.AlloyRlp.Proofs.RlpPlaced.mpl, ``RlpTierCHeapPlaced.mpl),
     (`CaseStudies.AlloyRlp.Proofs.RlpPlaced.placeable, ``RlpTierCHeapPlaced.placeable)] ++
    (["PC", "Pl", "Lib", "Prog", "Tree"].map fun part =>
      (ns ++ Name.mkSimple ("rlp" ++ part ++ "4"), ns ++ Name.mkSimple ("nestedChild" ++ part ++ "1"))) ++
    [(`CaseStudies.AlloyRlp.Proofs.rlpMpl, ``nestedMpl)]
  let translate := fun (e : Expr) => e.replace fun
    | .const n us =>
      if let some (_, newName) := replacements.find? (fun p => p.1 == n) then
        some (.const newName us)
      else if n.getPrefix == ns && n.getString!.startsWith "rlpPC4_" then
        some (.const (ns ++ Name.mkSimple (n.getString!.replace "rlpPC4_" "nestedChildPC1_")) us)
      else none
    | _ => none
  for (source, target) in [(`u8slow_empty, `nestedChildU8Slow_empty), (`u8slow_cons, `nestedChildU8Slow_cons)] do
    let .thmInfo ci ← getConstInfo (ns ++ source) | throwError "expected a proved theorem"
    liftTermElabM do
      addDecl (.thmDecl {
        name := ns ++ target
        levelParams := ci.levelParams
        type := translate ci.type
        value := translate ci.value })

theorem nestedChildU8Slow_ok [RlpTierCHeapPlaced] (bytes : List UInt8) :
    let prog := nestedChildPC1.rebase nestedChildPl1.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "alloy_rlp::decode::decode_integer_slow::<1>")
      (u8FallbackSpec bytes) := by
  cases bytes with
  | nil => exact nestedChildU8Slow_empty
  | cons first tail => exact nestedChildU8Slow_cons first tail

def nestedChildU8SlowWords : List (BitVec 32) :=
  (List.range 104).map fun i => nestedChildLib1.text.wordAt (4 * i)

theorem nestedChildU8Slow_words_code [RlpTierCHeapPlaced] :
    (nestedChildPC1.rebase nestedChildPl1.base (fun _ => none)).code =
      (Process.pureWordsProg nestedChildPl1.base nestedChildU8SlowWords).code := by
  change nestedChildLib1.text.patched nestedChildPl1 = nestedChildU8SlowWords.flatMap Program.wordToBytesLE
  simp only [CodeBlock.patched, CodeBlock.patchedWord, CodeBlock.relocAt?,
    nested_child_u8Slow_relocs, List.find?_nil, nestedChildU8SlowWords, List.flatMap_map]
  rfl

theorem nestedChild_subroutine_relabel {α : Type} {P Q : Program}
    {entry : BitVec 64} {spec : Spec α}
    (hp : ∀ pc, P.externAt? pc = none) (hq : ∀ pc, Q.externAt? pc = none)
    (hb : P.base = Q.base) (hc : P.code = Q.code) (hsvc : P.svc = Q.svc)
    (hs : subroutine_ok P entry spec) : subroutine_ok Q entry spec := by
  apply subroutine_ok_of_steps_outcome
  intro x R s0 hpc hrun hpre hsp hcl
  obtain ⟨sf, hsteps, hout⟩ := subroutine_ok_elim_steps_outcome hs x R s0 hpc hrun hpre hsp
    (hcl.of_base_code hb hc)
  exact ⟨sf, Steps.of_sameHooks (by intro pc; rw [hp, hq]) hsvc hsteps, hout⟩

theorem nestedChildU8Slow_pureWords_ok [RlpTierCHeapPlaced] (bytes : List UInt8) :
    subroutine_ok (Process.pureWordsProg nestedChildPl1.base nestedChildU8SlowWords) nestedChildPl1.base
      (u8FallbackSpec bytes) := by
  have ht := nestedChildU8Slow_ok bytes
  dsimp only at ht
  simp only [Program.fnAddr_rebase, nestedChildPC1_fnOff_0x0, BitVec.add_zero] at ht
  exact nestedChild_subroutine_relabel
    (fun _ => PlacedLib.externAt?_program_rebase_none _ _ _ _)
    (fun _ => rfl) rfl nestedChildU8Slow_words_code rfl ht

def nestedChildU8FallbackMetadataSpec (bytes : List UInt8) : Spec (BitVec 64 × BitVec 64 × BitVec 64) :=
  { u8FallbackSpec bytes with post := fun x s0 sf =>
      ⌜sf.oracle = s0.oracle ∧ sf.symtab = s0.symtab⌝ ∗ (u8FallbackSpec bytes).post x s0 sf }

theorem nestedChildU8Slow_pureWords_metadata_ok [RlpTierCHeapPlaced] (bytes : List UInt8) :
    subroutine_ok (Process.pureWordsProg nestedChildPl1.base nestedChildU8SlowWords) nestedChildPl1.base
      (nestedChildU8FallbackMetadataSpec bytes) := by
  apply subroutine_ok_of_steps_outcome
  intro x R s0 hpc hrun hpre hsp hcl
  obtain ⟨sf, hs, hout⟩ := subroutine_ok_elim_steps_outcome
    (nestedChildU8Slow_pureWords_ok bytes) x R s0 hpc hrun hpre hsp hcl
  refine ⟨sf, hs, ?_⟩
  rcases hout with ⟨hret, hcc, hpost⟩ | ⟨_, hp⟩ | ⟨_, _, he⟩ | ⟨_, ho⟩
  · refine Or.inl ⟨hret, hcc, ?_⟩
    exact Satisfies.mono (sepConj_mono_left
      (Entails.pure_right ⟨hs.oracle_eq_of_standard rfl (fun _ => rfl), hs.symtab_eq⟩
        (Entails.refl _))) hpost
  · exact False.elim (not_satisfies_false_sepConj hp)
  · exact False.elim (not_satisfies_false_sepConj he)
  · exact False.elim (not_satisfies_false_sepConj ho)

def nestedChildU8FallbackSpec (bytes : List UInt8) : Spec (BitVec 64 × BitVec 64 × BitVec 64) :=
  { u8FallbackSpec bytes with post := fun x s0 sf =>
      ⌜VerifiedLibraries.Mallocng.MallocngProcPreserved s0 sf⌝ ∗ (u8FallbackSpec bytes).post x s0 sf }

theorem nestedChildU8Slow_process_ok [RlpTierCHeapPlaced] (bytes : List UInt8) (svc : State → State) :
    subroutine_ok ((nestedChildPC1.rebase nestedChildPl1.base (fun _ => none)).withSvc svc) nestedChildPl1.base
      (nestedChildU8FallbackSpec bytes) := by
  have hw : ((nestedChildPC1.rebase nestedChildPl1.base (fun _ => none)).withSvc svc).hasWords
      nestedChildPl1.base nestedChildU8SlowWords := by
    have ht := (MultiPlacedLib.hasWords_of_checkSegment (lib := alloyRlpTierCHeapMultiLib)
      (mpl := nestedMpl) (i := 1) (fo := 0) (ws := nestedChildU8SlowWords) (R := [])
      (X := fun _ => none) (svc := svc) (by decide) RlpTierCHeapPlaced.placeable (by decide)).1
    have hb : (alloyRlpTierCHeapMultiLib.blockPlacement nestedMpl 1).base = nestedMpl.base 1 :=
      nestedChildPl1_base
    simpa [patchRelocs, nestedChildPC1, nestedChildPl1, nestedChildLib1, MultiPlacedLib.blockProgram,
      Program.rebase, Program.withSvc, PlacedLib.program, hb] using ht
  have ha : (Process.pureWordsProg nestedChildPl1.base nestedChildU8SlowWords).allInstrs
      (fun i => !i.isSvc && !i.isMsrTpidrEl0) = true := by
    change (Process.pureWordsProg 0#64 nestedChildU8SlowWords).allInstrs _ = true
    decide
  have ht := subroutine_ok_lift_pureWords_process
    (nestedChildU8Slow_pureWords_metadata_ok bytes) ha hw
    (fun _ => PlacedLib.externAt?_program_rebase_none _ _ _ _)
    (h_ne := by decide) (h_pre_mem := by intros; rfl) (h_post_mem := by intros; rfl)
  apply subroutine_ok_mono_entails (spec' := nestedChildU8FallbackSpec bytes) ht (fun _ _ => Entails.refl _)
  intro x s0 sf
  apply Entails.pure_left
  rintro ⟨hfs, htr, htp, hsig, hbrk, hstart, hphys, hperm⟩
  apply Entails.pure_left
  rintro ⟨horacle, hsym⟩
  exact Entails.pure_right ⟨hfs, htr, htp, hstart, horacle, hsym, hsig⟩ (Entails.refl _)

theorem nestedChildU8Slow_cross [RlpTierCHeapPlaced] (P : Program)
    (hext : ∀ pc, P.externAt? pc = none) (bytes : List UInt8) :
    subroutine_ok P nestedChildPl1.base
      (alloyRlpTierCHeapMultiLib.withCodeLoaded nestedMpl (nestedChildU8FallbackSpec bytes)) := by
  apply subroutine_ok_of_steps_outcome
  intro x R s0 hpc hrun hpre hsp _
  have hpre' : s0.mem ⊨ ⌜alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem⌝ ∗
      ((nestedChildU8FallbackSpec bytes).pre x s0 ∗ R) := by
    simpa [MultiPlacedLib.withCodeLoaded, sepConj_assoc] using hpre
  rw [satisfies_pure_sepConj] at hpre'
  have hcl : ((nestedChildPC1.rebase nestedChildPl1.base (fun _ => none)).withSvc P.svc).CodeLoaded s0.mem :=
    (hpre'.1 1 (by decide)).of_base_code rfl rfl
  obtain ⟨sf, hs, hout⟩ := subroutine_ok_elim_steps_outcome
    (nestedChildU8Slow_process_ok bytes P.svc) x R s0 hpc hrun hpre'.2 hsp hcl
  exact ⟨sf, Steps.of_sameHooks (P := P)
    (Q := (nestedChildPC1.rebase nestedChildPl1.base (fun _ => none)).withSvc P.svc)
    (by intro pc; rw [hext]; exact PlacedLib.externAt?_program_rebase_none _ _ _ _)
    rfl hs, hout⟩

end CaseStudies.AlloyRlp.Proofs
