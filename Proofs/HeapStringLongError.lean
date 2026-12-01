module

public import CaseStudies.AlloyRlp.Proofs.HeapStringLongField

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Once a nonzero long length field is present, all three rejecting outcomes
follow the actual size/payload/type checks, in their real precedence order. -/
theorem heapDecodeStr_long_error [RlpHeapPlaced] (first : UInt8) (field tail : List UInt8)
    (hp : (184 ≤ first.toNat ∧ first.toNat ≤ 191) ∨ 248 ≤ first.toNat)
    (hw : field.length = heapLongWidth first) (hz : field.head? ≠ some 0)
    (he : bigEndian field < 56 ∨ tail.length < bigEndian field ∨ 248 ≤ first.toNat) :
    let index := if bigEndian field < 56 then 4 else if tail.length < bigEndian field then 2 else 7
    let prog := heapPC6.rebase heapPl6.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "<alloy_rlp::header::Header>::decode_str")
      (heapDecodeStrErrorSpec (first :: (field ++ tail)) index) := by
  dsimp only
  wp_entry
  have hlen : (first :: (field ++ tail)).length < 2^64 := by assumption
  have hbound := heapLongWidth_bounds first hp
  have hsize : bigEndian field < 2^64 := bigEndian_fits field (by omega)
  have htail : tail.length < 2^64 := by simp only [List.length_cons, List.length_append] at hlen; omega
  have hfirst : first.toNat < 256 := first.toBitVec.isLt
  have hsp0 : s0.sp = a.sp := by assumption
  wp_conv_pre => rw [memRegion_split_sub a.sp 4096 4032 64]
  have hsp_align : s0.spAligned = true := by assumption
  have hprefix := heapDecodeStr_long_field s0 first field tail a.buf a.cursor a.out hp hw hz hlen
    hpc hrun hsp_align (by assumption) (by assumption)
  refine SepWP.bind_sepPost hprefix (F := memRegion a.out 24 ∗ memRegion (a.sp - 4096#64) 4032)
    (by rw [hsp0]; sep_entail) ?_
  intro sm hpcm hrunm hm
  unfold heapDecodeStrFieldRegs at hm
  rcases hm with ⟨hspm, hfpm, h0m, h1m, h19m, h8m, h9m, h10m, h11m,
    h20m, h21m, h22m, h23m, h24m, h25m, h26m, h27m, h28m, hvm, hprocm⟩
  unfold heapDecodeStrSaved
  wp_conv_pre => rw [memRegion_split a.out 8 16 (by decide), memRegion_eight]
  simp only [memRegion_eight, sepExists_sepConj_left, sepExists_sepConj_right]
  repeat' (apply SepWP.exists_elim; intro)
  by_cases hsmall : bigEndian field < 56
  · have hs : (56#64).ule (BitVec.ofNat 64 (bigEndian field)) = false := by bv_arith
    simp only [hsmall, ite_true]
    wp_steps
    rw [memRegion_split a.cursor 8 8 (by decide), memRegion_eight,
      memRegion_split_sub a.sp 4096 4032 64, memRegion_split_sub a.sp 64 32 32,
      memRegion_split_sub a.sp 32 8 24, memRegion_split_sub a.sp 24 8 16,
      memRegion_split_sub a.sp 16 8 8]
    unfold MallocngProcPreserved at *
    wp_done
  · have hs : (56#64).ule (BitVec.ofNat 64 (bigEndian field)) = true := by bv_arith
    by_cases hfit : tail.length < bigEndian field
    · have hf : (BitVec.ofNat 64 tail.length).ult (BitVec.ofNat 64 (bigEndian field)) = true := by bv_arith
      simp only [hsmall, hfit, ite_false, ite_true]
      wp_steps
      rw [memRegion_split a.cursor 8 8 (by decide), memRegion_eight,
        memRegion_split_sub a.sp 4096 4032 64, memRegion_split_sub a.sp 64 32 32,
        memRegion_split_sub a.sp 32 8 24, memRegion_split_sub a.sp 24 8 16,
        memRegion_split_sub a.sp 16 8 8]
      unfold MallocngProcPreserved at *
      wp_done
    · have hf : (BitVec.ofNat 64 tail.length).ult (BitVec.ofNat 64 (bigEndian field)) = false := by bv_arith
      have hl : (247#64).ult (BitVec.ofNat 64 first.toNat) = true := by bv_arith
      simp only [hsmall, hfit, ite_false]
      wp_steps
      rw [memRegion_split a.cursor 8 8 (by decide), memRegion_eight,
        memRegion_split_sub a.sp 4096 4032 64, memRegion_split_sub a.sp 64 32 32,
        memRegion_split_sub a.sp 32 8 24, memRegion_split_sub a.sp 24 8 16,
        memRegion_split_sub a.sp 16 8 8]
      unfold MallocngProcPreserved at *
      wp_done

/- Recheck the nonallocating method bodies for every caller supervisor. The
actual validator contract is itself supervisor-parametric. -/
open Lean Meta Elab Command in
run_cmd do
  let ns := `CaseStudies.AlloyRlp.Proofs
  for (source, target) in [(`heapDecodeStr_long_error, `heapDecodeStr_svc_long_error)] do
    let ci ← getConstInfo (ns ++ source)
    let body ← match ci with
      | .thmInfo v => pure v.value
      | .defnInfo v => pure v.value
      | .opaqueInfo v => pure v.value
      | _ => throwError "expected checked body for {source}"
    liftTermElabM do
      withLocalDeclD `svc (← mkArrow (mkConst ``Arm64.State) (mkConst ``Arm64.State)) fun svc => do
        let translate := fun (e : Expr) => e.replace fun
          | .const n us =>
            if n == ``heapDecodeStr_long_field then
              some (mkApp (.const (ns ++ `heapDecodeStr_svc_long_field) us) svc)
            else if n == ``heapPC6 then some (mkApp (.const ``heapSvcPC6 us) svc)
            else if n == ``Syscall.standard then some svc
            else if n.getPrefix == ns && n.getString!.startsWith "heapPC6_rebase_fetch_" then
              some (mkApp (.const (ns ++ Name.mkSimple
                (n.getString!.replace "heapPC6_" "heapSvcPC6_")) us) svc)
            else none
          | _ => none
        let type ← mkForallFVars #[svc] (translate ci.type)
        let value ← mkLambdaFVars #[svc] (translate body)
        addDecl (.thmDecl {
          name := ns ++ target
          levelParams := ci.levelParams
          type := type
          value := value })


end CaseStudies.AlloyRlp.Proofs
