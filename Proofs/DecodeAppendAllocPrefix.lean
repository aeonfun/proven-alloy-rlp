module

public import CaseStudies.AlloyRlp.Proofs.DecodeAppendGrowPure

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000

theorem appendFinishStable_trans {s0 sm sf : State}
    (hm : appendFinishStable s0 sm) (hf : appendFinishStable sm sf) : appendFinishStable s0 sf := by
  unfold appendFinishStable MallocngProcPreserved at *
  simp_all

/-- Complete first-allocation finish_grow prefix, including the actual marker
BL and RET, alignment/layout checks and direct malloc request. -/
theorem append_finish_to_malloc_pure [RlpTierCHeapPlaced] (s0 : State)
    (out data : BitVec 64) (capacity : Nat) (hmin : 4 ≤ capacity) (hcap : capacity < 2^60)
    (hpc : s0.pc = tchPl8.base) (hrun : s0.status = .Running) (hsp : s0.spAligned = true)
    (hx0 : s0.readReg64 .x0 = out) (hx1 : s0.readReg64 .x1 = 0#64)
    (hx2 : s0.readReg64 .x2 = data) (hx3 : s0.readReg64 .x3 = BitVec.ofNat 64 capacity)
    (hx4 : s0.readReg64 .x4 = 8#64) (hx5 : s0.readReg64 .x5 = 8#64)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded tchMpl s0.mem) :
    SepWP (tchPurePC8.rebase tchPl8.base (fun _ => none)) (tchMpl.base 22) s0
      (memRegion out 24 ∗ memRegion (s0.sp - 48#64) 48)
      (sepPost (fun sf =>
        sf.sp = s0.sp - 48#64 ∧ sf.readReg64 .fp = s0.sp - 48#64 ∧
        sf.readReg64 .lr = tchPl8.base + 200#64 ∧
        sf.readReg64 .x0 = BitVec.ofNat 64 (8 * capacity) ∧
        sf.readReg64 .x19 = out ∧ sf.readReg64 .x20 = BitVec.ofNat 64 (8 * capacity) ∧
        sf.readReg64 .x21 = 8#64 ∧ appendFinishStable s0 sf)
        (memRegion out 24 ∗ appendFinishSaved (s0.sp - 48#64) s0)) := by
  apply MultiPlacedLib.seq_codeLoaded (mid := tchPl40.base) hcl
  refine SepWP.bind_sepPost
    (append_finish_alloc_enter_pure s0 out data capacity hmin hcap hpc hrun hsp hx0 hx1 hx2 hx3 hx4 hx5)
    (F := emp) (by rw [sepConj_emp]; exact Entails.refl _) ?_
  intro sm hpcm hrunm hm
  apply SepWP.done hpcm hrunm
  intro hclm
  rcases hm with ⟨hspm, hfpm, hlrm, h0m, h1m, h19m, h20m, h21m, hstablem⟩
  have hmarker : SepWP (tchPurePC8.rebase tchPl8.base (fun _ => none))
      (sm.readReg64 .lr) sm emp (sepPost (fun sf => sf = sm.setPC (sm.readReg64 .lr)) emp) := by
    apply SepWP.of_sameHooks (P := tchPurePC8.rebase tchPl8.base (fun _ => none))
      (Q := tchPurePC40.rebase tchPl40.base (fun _ => none))
      (by intro pc
          have h8 : (tchPurePC8.rebase tchPl8.base (fun _ => none)).externAt? pc = none :=
            PlacedLib.externAt?_program_rebase_none _ _ _ _
          have h40 : (tchPurePC40.rebase tchPl40.base (fun _ => none)).externAt? pc = none :=
            PlacedLib.externAt?_program_rebase_none _ _ _ _
          exact h40.trans h8.symm)
      rfl ((hclm 40 (by decide)).of_base_code rfl rfl)
    exact append_alloc_marker_pure sm hpcm hrunm
  refine SepWP.bind_sepPost hmarker
    (F := memRegion out 24 ∗ appendFinishSaved (s0.sp - 48#64) s0)
    (by rw [sepConj_emp, emp_sepConj]; exact Entails.refl _) ?_
  intro sc hpcc hrunc hc
  subst sc
  have hspc : (sm.setPC (sm.readReg64 .lr)).sp = s0.sp - 48#64 := by simpa using hspm
  have h20c : (sm.setPC (sm.readReg64 .lr)).readReg64 .x20 = BitVec.ofNat 64 (8 * capacity) := by
    simpa using h20m
  have h21c : (sm.setPC (sm.readReg64 .lr)).readReg64 .x21 = 8#64 := by simpa using h21m
  have hpcRequest : (sm.setPC (sm.readReg64 .lr)).pc = tchPl8.base + 120#64 := by
    simpa using hlrm
  have hrequest := append_finish_alloc_request_pure (sm.setPC (sm.readReg64 .lr)) (8 * capacity)
    (by omega) (by omega) hpcRequest hrunc h20c h21c
  refine SepWP.done_sepPost hrequest
    (F := memRegion out 24 ∗ appendFinishSaved (s0.sp - 48#64) s0)
    (by rw [emp_sepConj]; exact Entails.refl _) ?_ ?_
  · intro sf _ _ hh
    rcases hh with ⟨h0, hlr, hsp', hfp, h19, h20, h21, hstable⟩
    refine ⟨hsp'.trans hspc, ?_, hlr, h0, ?_, h20.trans h20c, h21.trans h21c, ?_⟩
    · simpa using hfp.trans hfpm
    · simpa using h19.trans h19m
    · apply appendFinishStable_trans (sm := sm.setPC (sm.readReg64 .lr)) ?_ hstable
      simpa only [appendFinishStable, MallocngProcPreserved, wp_norm] using hstablem
  · rw [emp_sepConj]; exact Entails.refl _

/- Whole-prefix VM preservation, including stores and the marker call. -/
open Lean Meta Elab Command in
run_cmd do
  let source := ``append_finish_to_malloc_pure
  liftTermElabM do
    let ci ← getConstInfo source
    forallTelescope ci.type fun xs _ => do
      let hno := mkApp (mkConst ``appendGrow8_noHooks) xs[0]!
      let hsvc ← mkEqRefl (mkConst ``Syscall.standard)
      let prf ← mkAppM ``append_segment_preserved #[hno, hsvc, mkAppN (mkConst source) xs]
      let value ← mkLambdaFVars xs prf
      let type ← inferType value
      addDecl (.thmDecl {
        name := `CaseStudies.AlloyRlp.Proofs.append_finish_to_malloc_preserved
        levelParams := ci.levelParams
        type
        value })

end CaseStudies.AlloyRlp.Proofs
