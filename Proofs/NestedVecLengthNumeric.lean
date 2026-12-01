module

public import CaseStudies.AlloyRlp.Proofs.NestedVecLengthPass
import all CaseStudies.AlloyRlp.Proofs.NestedVecLengthPass

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- The actual length pass needs only numeric bounds derived at export entry.
It does not re-demand physical reserve after the owned-copy allocations. -/
theorem nestedVec_length_pass_numeric [RlpTierCHeapPlaced] (s0 : State)
    (children : List (List UInt8 × BitVec 64)) (data : BitVec 64)
    (hb : 24 * children.length < 2^64)
    (hchildren : ∀ child ∈ children,
      child.1.length < 2^64 ∧ byteListPayloadLength child.1 < 2^64)
    (hpc : s0.pc = nestedPl18.base + 36#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) :
    SepWP (nestedPC18.rebase nestedPl18.base (fun _ => none))
      (nestedPl18.base + (if children = [] then 208#64 else 168#64)) s0
      ((((s0.sp + 16#64) ↦₆₄ data) ∗
        ((s0.sp + 24#64) ↦₆₄ BitVec.ofNat 64 children.length)) ∗
        nestedLengthChildren data children)
      (sepPost (fun sf => sf.readReg64 .x19 = data ∧
        sf.readReg64 .x20 = BitVec.ofNat 64 (nestedListPayloadLength (children.map Prod.fst)) ∧
        sf.readReg64 .x21 = BitVec.ofNat 64 children.length ∧ nestedLengthPassStable s0 sf)
        ((((s0.sp + 16#64) ↦₆₄ data) ∗
          ((s0.sp + 24#64) ↦₆₄ BitVec.ofNat 64 children.length)) ∗
          nestedLengthChildren data children)) := by
  by_cases hne : children = []
  · subst children
    simpa only [List.map_nil, nestedListPayloadLength_nil, nestedLengthChildren,
      List.length_nil, sepConj_emp, ↓reduceIte] using
      nestedVec_length_begin_empty s0 data hpc hrun hsp
  · simp only [hne, ↓reduceIte]
    have hcount : children.length < 2^64 := by omega
    have hbegin := nestedVec_length_begin s0 data children.length
      (List.length_pos_iff.mpr hne) hcount hpc hrun hsp
    apply SepWP.seq (SepWP.frame_sepPost hbegin (F := nestedLengthChildren data children))
    intro sm Q hpcm hrunm hm
    rcases hm with ⟨⟨h19m, h20m, h21m, h8m, h9m, h10m, h11m, hstablem⟩, hQ⟩
    have hloop := nestedVec_length_loop sm children data 0 hne
      hb hchildren hpcm hrunm h8m h9m h10m h11m h20m
    refine SepWP.done_sepPost hloop
      (F := ((s0.sp + 16#64) ↦₆₄ data) ∗
        ((s0.sp + 24#64) ↦₆₄ BitVec.ofNat 64 children.length)) ?_ ?_ ?_
    · exact Entails.trans hQ (by sep_entail)
    · intro sf _ _ hf
      rcases hf with ⟨_, h20f, hstablef⟩
      have h19f : sf.readReg64 .x19 = data := hstablef.2.2.2.2.2.2.2.2.2.1.trans h19m
      have h21f : sf.readReg64 .x21 = BitVec.ofNat 64 children.length :=
        hstablef.2.2.2.2.2.2.2.2.2.2.1.trans h21m
      have hstable : nestedLengthPassStable s0 sf := by
        unfold nestedLengthPassStable nestedLengthOuterStable heapU64FinishStable MallocngProcPreserved at *
        simp_all
      exact ⟨h19f, by simpa only [Nat.zero_add] using h20f, h21f, hstable⟩
    · sep_entail

open Lean Meta Elab Command in
run_cmd do
  let ns := `CaseStudies.AlloyRlp.Proofs
  let .thmInfo ci ← getConstInfo ``nestedVec_length_pass_numeric | throwError "expected theorem"
  let translate := fun (e : Expr) => e.replace fun
    | .const n us =>
      if n == ``nestedPC18 then some (.const ``nestedPurePC18 us)
      else if n == ``Syscall.standard || n == ``execSyscall then some (.const ``noSyscalls us)
      else if n == ``nestedVec_length_begin then some (.const ``pure_nestedVec_length_begin us)
      else if n == ``nestedVec_length_begin_empty then some (.const ``pure_nestedVec_length_begin_empty us)
      else if n == ``nestedVec_length_loop then some (.const ``pure_nestedVec_length_loop us)
      else none
    | _ => none
  liftTermElabM do
    addDecl (.thmDecl {
      name := ns ++ `pure_nestedVec_length_pass_numeric
      levelParams := ci.levelParams
      type := translate ci.type
      value := translate ci.value })

end CaseStudies.AlloyRlp.Proofs
