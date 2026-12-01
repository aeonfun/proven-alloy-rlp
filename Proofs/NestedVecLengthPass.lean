module

public import CaseStudies.AlloyRlp.Proofs.NestedVecLengthLoop
public import CaseStudies.AlloyRlp.Proofs.NestedVecLengthPure
import all CaseStudies.AlloyRlp.Proofs.NestedVecLength
import all CaseStudies.AlloyRlp.Proofs.NestedVecLengthCalls

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

def nestedLengthPassStable (s0 sf : State) : Prop :=
  sf.sp = s0.sp ∧ sf.readReg64 .fp = s0.readReg64 .fp ∧
    sf.readReg64 .lr = s0.readReg64 .lr ∧ heapU64FinishStable s0 sf

/-- The actual loop initialization after the owned-copy helper returns. -/
theorem nestedVec_length_begin [RlpTierCHeapPlaced] (s0 : State)
    (data : BitVec 64) (length : Nat) (hpos : 0 < length) (hb : length < 2^64)
    (hpc : s0.pc = nestedPl18.base + 36#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) :
    SepWP (nestedPC18.rebase nestedPl18.base (fun _ => none)) (nestedPl18.base + 92#64) s0
      (((s0.sp + 16#64) ↦₆₄ data) ∗ ((s0.sp + 24#64) ↦₆₄ BitVec.ofNat 64 length))
      (sepPost (fun sf =>
        sf.readReg64 .x19 = data ∧ sf.readReg64 .x20 = 0#64 ∧
        sf.readReg64 .x21 = BitVec.ofNat 64 length ∧
        sf.readReg64 .x8 = data + BitVec.ofNat 64 (24 * length) ∧
        sf.readReg64 .x9 = 1#64 ∧ sf.readReg64 .x10 = 9#64 ∧ sf.readReg64 .x11 = data ∧
        nestedLengthPassStable s0 sf)
        (((s0.sp + 16#64) ↦₆₄ data) ∗ ((s0.sp + 24#64) ↦₆₄ BitVec.ofNat 64 length))) := by
  have hnz : BitVec.ofNat 64 length ≠ 0#64 := by bv_arith
  have hmul : (BitVec.ofNat 64 length) * 24#64 + data =
      data + BitVec.ofNat 64 (24 * length) := by bv_arith
  unfold nestedLengthPassStable heapU64FinishStable MallocngProcPreserved
  wp_steps
  wp_done

/-- Empty copied inputs skip both length loops and all child cleanup. -/
theorem nestedVec_length_begin_empty [RlpTierCHeapPlaced] (s0 : State) (data : BitVec 64)
    (hpc : s0.pc = nestedPl18.base + 36#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) :
    SepWP (nestedPC18.rebase nestedPl18.base (fun _ => none)) (nestedPl18.base + 208#64) s0
      (((s0.sp + 16#64) ↦₆₄ data) ∗ ((s0.sp + 24#64) ↦₆₄ 0#64))
      (sepPost (fun sf => sf.readReg64 .x19 = data ∧ sf.readReg64 .x20 = 0#64 ∧
        sf.readReg64 .x21 = 0#64 ∧ nestedLengthPassStable s0 sf)
        (((s0.sp + 16#64) ↦₆₄ data) ∗ ((s0.sp + 24#64) ↦₆₄ 0#64))) := by
  unfold nestedLengthPassStable heapU64FinishStable MallocngProcPreserved
  wp_steps
  wp_done

/-- The complete nested length pass after the real owned-copy helper, for all
children. Every loop count and encoded-size bound follows from the unchanged
reviewed resources, and the exact initialized fields/bytes are returned. -/
theorem nestedVec_length_pass [RlpTierCHeapPlaced] (h : HeapContext) (s0 : State)
    (children : List (List UInt8 × BitVec 64)) (data : BitVec 64)
    (hfit : TierCHeapResourcesFit h (tierCNestedSize (children.map Prod.fst)) s0)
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
    have hb := nestedLength_resources h (children.map Prod.fst) s0 hfit
    have hcount : children.length < 2^64 := by simpa only [List.length_map] using
      (show (children.map Prod.fst).length < 2^64 by omega)
    have hbegin := nestedVec_length_begin s0 data children.length
      (List.length_pos_iff.mpr hne) hcount hpc hrun hsp
    apply SepWP.seq (SepWP.frame_sepPost hbegin (F := nestedLengthChildren data children))
    intro sm Q hpcm hrunm hm
    rcases hm with ⟨⟨h19m, h20m, h21m, h8m, h9m, h10m, h11m, hstablem⟩, hQ⟩
    have hchildren : ∀ child ∈ children,
        child.1.length < 2^64 ∧ byteListPayloadLength child.1 < 2^64 := by
      intro child hc
      exact hb.2.2 child.1 (List.mem_map.mpr ⟨child, hc, rfl⟩)
    have hloop := nestedVec_length_loop sm children data 0 hne
      (by simpa only [List.length_map] using hb.1) hchildren hpcm hrunm h8m h9m h10m h11m h20m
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

/- Recheck these actual prefixes and the complete pass for execution lifting. -/
open Lean Meta Elab Command in
run_cmd do
  let ns := `CaseStudies.AlloyRlp.Proofs
  let renamed :=
    [`nestedVec_length_begin, `nestedVec_length_begin_empty, `nestedVec_length_pass].map
      (fun n => (ns ++ n, ns ++ Name.mkSimple ("pure_" ++ n.getString!))) ++
    [(``nestedVec_length_loop, ``pure_nestedVec_length_loop)]
  let translate := fun (e : Expr) => e.replace fun
    | .const n us =>
      if n == ``nestedPC18 then some (.const ``nestedPurePC18 us)
      else if n == ``Syscall.standard || n == ``execSyscall then some (.const ``noSyscalls us)
      else if let some (_, target) := renamed.find? (fun p => p.1 == n) then
        some (.const target us)
      else if n.getPrefix == ns && n.getString!.startsWith "nestedPC18_rebase_fetch_" then
        some (.const (ns ++ Name.mkSimple (n.getString!.replace "nestedPC18_" "nestedPurePC18_")) us)
      else none
    | _ => none
  for (source, target) in renamed.take 3 do
    let .thmInfo ci ← getConstInfo source | throwError "expected theorem"
    liftTermElabM do
      addDecl (.thmDecl {
        name := target
        levelParams := ci.levelParams
        type := translate ci.type
        value := translate ci.value })

end CaseStudies.AlloyRlp.Proofs
