module
public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorNontrivialFullProof
import all CaseStudies.AlloyRlp.Proofs.TierCAllocatorNontrivialFullProof
import all CaseStudies.AlloyRlp.Proofs.TierCAllocatorNontrivialAtomic
import all CaseStudies.AlloyRlp.Proofs.TierCAllocatorNontrivialFullStage1
import all CaseStudies.AlloyRlp.Proofs.TierCAllocatorNontrivialFullStage2
import all CaseStudies.AlloyRlp.Proofs.TierCAllocatorNontrivialFullStage3
import all CaseStudies.AlloyRlp.Proofs.TierCAllocatorNontrivialFullStage4
import all CaseStudies.AlloyRlp.Proofs.TierCAllocatorNontrivialFullStage5
import all CaseStudies.AlloyRlp.Proofs.TierCAllocatorNontrivialFullStage6
import all ProofLib.GenPlacedFetches
import all ProofLib.GenPlacedOddSites
import all VerifiedLibraries.Mallocng.Proofs.PlacedFetchBase
import ProofLib.TrustedClosure

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.TierCPureNf
open Arm64 Arm64.Obj ProofLib
open CaseStudies.AlloyRlp.Proofs
open VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs
arm64_proof_prelude

set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
set_option Elab.async false

def purePC [RlpTierCHeapPlaced] : Program := TierCFree.tierCNfPC23.withSvc noSyscalls

/- Recheck the complete existing recursive instruction proof with syscalls
excluded. Every new proof term is checked by the ordinary Lean kernel. The
standard no-syscall execution lifter can then recover physical preservation. -/
open Lean Meta Elab Command ProofLib.TrustedClosure in
run_cmd do
  let env ← getEnv
  let modules := #[
    `CaseStudies.AlloyRlp.Proofs.TierCAllocatorNontrivialFullProof,
    `CaseStudies.AlloyRlp.Proofs.TierCAllocatorNontrivialFullStage1,
    `CaseStudies.AlloyRlp.Proofs.TierCAllocatorNontrivialFullStage2,
    `CaseStudies.AlloyRlp.Proofs.TierCAllocatorNontrivialFullStage3,
    `CaseStudies.AlloyRlp.Proofs.TierCAllocatorNontrivialFullStage4,
    `CaseStudies.AlloyRlp.Proofs.TierCAllocatorNontrivialFullStage5,
    `CaseStudies.AlloyRlp.Proofs.TierCAllocatorNontrivialFullStage6,
    `CaseStudies.AlloyRlp.Proofs.TierCAllocatorNontrivialAtomic]
  let eligible := fun n => modules.contains (definingModuleOf env n) ||
    ((env.find? n).any fun ci => ci.type.getUsedConstants.contains ``Syscall.standard)
  let root := `CaseStudies.AlloyRlp.Proofs.TierCFreeFull.blk05_nontrivialFree_fuel
  let mut worklist := #[(root, false)]
  let mut seen : Std.HashSet Name := {}
  let mut mapping : Std.HashMap Name Name := {}
  while !worklist.isEmpty do
    let (n, expanded) := worklist.back!
    worklist := worklist.pop
    if seen.contains n then continue
    if (n.getPrefix == `CaseStudies.AlloyRlp.Proofs.TierCFree ||
        n.getPrefix == `CaseStudies.AlloyRlp.Proofs.TierCFreeFull) &&
        n.getString!.startsWith "tierCNfPC23_rebase_fetch_" then
      let target := `CaseStudies.AlloyRlp.Proofs.TierCPureNf.Fetch ++ n
      liftTermElabM do
        let ci ← getConstInfo n
        forallTelescope ci.type fun xs ty => do
          let some (_, lhs, _) := ty.eq? | throwError "expected fetch equality"
          let hsvc ← mkAppM ``ProofLib.fetch_withSvc #[lhs.getArg! 0, mkConst ``noSyscalls, lhs.getArg! 1]
          let proof ← mkAppM ``Eq.trans #[hsvc, mkAppN (mkConst n) xs]
          let value ← mkLambdaFVars xs proof
          addDecl (.thmDecl {
            name := target
            levelParams := ci.levelParams
            type := ← inferType value
            value })
      mapping := mapping.insert n target
      seen := seen.insert n
      continue
    let ci ← getConstInfo n
    let value ← match ci with
      | .thmInfo ci => pure ci.value
      | .defnInfo ci => pure ci.value
      | _ => throwError "unexpected replay declaration {n}"
    if !expanded then
      worklist := worklist.push (n, true)
      let deps := (ci.type.getUsedConstants ++ value.getUsedConstants).toList
      for d in deps do
        if eligible d && d != ``TierCFree.tierCNfPC23 && !seen.contains d then
          worklist := worklist.push (d, false)
    else
      let translate := fun e => e.replace fun
        | .const d us =>
          if d == ``TierCFree.tierCNfPC23 then some (.const ``purePC us)
          else if d == ``Syscall.standard then some (.const ``noSyscalls us)
          else mapping[d]?.map (fun d' => .const d' us)
        | _ => none
      let ty := translate ci.type
      let val := translate value
      if ty != ci.type || val != value then
        let name := `CaseStudies.AlloyRlp.Proofs.TierCPureNf.Rechecked ++ n
        liftTermElabM do
          match ci with
          | .thmInfo ci => addDecl (.thmDecl {
              name, levelParams := ci.levelParams, type := ty, value := val })
          | .defnInfo ci => addDecl (.defnDecl {
              name, levelParams := ci.levelParams, type := ty, value := val,
              hints := ci.hints, safety := ci.safety })
          | _ => throwError "unexpected replay declaration {n}"
        mapping := mapping.insert n name
      seen := seen.insert n


/-- Complete real nontrivial_free recursion with no syscall escape, retaining
its precise model/retirement post and recovering exact physical preservation.
All branch and recursive-body proofs are kernel-rechecked above; no allocator
or recursive execution hypothesis is assumed. -/
theorem nontrivial_full_raw [RlpTierCHeapPlaced]
    (γ : GhostName) (brkStart : BitVec 64) (bf : MallocngBudget)
    (st : MallocngSt) (g : GroupDesc) (idx : Nat) (s0 : State)
    (hg : g ∈ st.groups) (hi : idx < g.slots.length) (hs : g.slots[idx]'hi = .claimed)
    (hpc : s0.pc = TierCFree.tierCNfPl23.base) (hrun : s0.status = .Running)
    (hal : s0.spAligned = true)
    (h0 : s0.readReg64 .x0 = g.metaPtr) (h1 : s0.readReg64 .x1 = BitVec.ofNat 64 idx) :
    SepWP (TierCFree.tierCNfPC23.rebase TierCFree.tierCNfPl23.base (fun _ => none))
      (s0.readReg64 .lr) s0
      (MallocngRoTablesA tierCEnframeStoreAddrs ∗
        MallocngCoreStInflightA 1 γ tierCEnframeStoreAddrs brkStart s0.brk bf.liveCost bf.peakCost st ∗
        stackFrame s0 224)
      (fun sf Q => ProofLib.NonSyscallPreserved s0 sf ∧
        sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧
        (Q ⊢ (TierCFreeFull.nontrivialFreeFuelPlainSpec 0 6 γ brkStart bf st g idx).post () s0 sf)) := by
  apply SepWP.lift_noSyscalls
    (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _)
  unfold MallocngCoreStInflightA
  wp_focus_pure; intro hwf
  have hSub := Rechecked.CaseStudies.AlloyRlp.Proofs.TierCFreeFull.blk05_nontrivialFree_fuel
    rfl 6 (by decide) 0 γ brkStart bf st g idx
    (TierCFree.groupNestBound_le_six g) (TierCFree.emptyGroupKeepWf_of_wf hwf) trivial
  refine SepWP.call_subroutine_frame hSub (x := ()) (F := emp) hpc hrun hal rfl ?_ ?_ ?_ ?_ ?_
  · intro R hm
    refine Satisfies.mono ?_ hm
    dsimp only [TierCFreeFull.nontrivialFreeFuelPlainSpec, MallocngCoreStInflightA]
    rw [pure_sepConj_of_true ⟨h0, h1, hg, hi, hs⟩, pure_sepConj_of_true hwf]
    rw [stackFrameAt_eq_memRegion s0.sp 224]
    sep_entail
  · intro R sf hp hm
    exact False.elim (not_satisfies_false_sepConj hm)
  · intro R code sf hp hm
    exact False.elim (not_satisfies_false_sepConj hm)
  · intro sf hpcf hrunf hspf hcsf
    apply SepWP.done hpcf hrunf
    exact ⟨hspf, hcsf, by simp only [sepConj_emp]; exact Entails.refl _⟩
  · intro R sf hp hm
    exact False.elim (not_satisfies_false_sepConj hm)

end CaseStudies.AlloyRlp.Proofs.TierCPureNf
