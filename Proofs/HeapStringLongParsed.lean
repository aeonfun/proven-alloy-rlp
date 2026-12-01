module

public import CaseStudies.AlloyRlp.Proofs.HeapStringLongField
public import CaseStudies.AlloyRlp.Proofs.HeapStringValidate

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Every canonical long string: actual length parsing, UTF-8 validation and
method return, with no restriction on payload contents or outside suffix. -/
theorem heapDecodeStr_long_parsed [RlpHeapPlaced] (first : UInt8) (field tail : List UInt8)
    (hp : 184 ≤ first.toNat ∧ first.toNat ≤ 191)
    (hw : field.length = heapLongWidth first) (hz : field.head? ≠ some 0)
    (hlarge : 56 ≤ bigEndian field) (hfit : bigEndian field ≤ tail.length) :
    let prog := heapPC6.rebase heapPl6.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "<alloy_rlp::header::Header>::decode_str")
      (alloyRlpHeapMultiLib.withCodeLoaded heapMpl
        (heapDecodeStrParsedSpec heapMpl (first :: (field ++ tail)) (1 + field.length) (bigEndian field))) := by
  dsimp only
  wp_entry
  have hlen : (first :: (field ++ tail)).length < 2^64 := by assumption
  have hbound := heapLongWidth_bounds first (Or.inl (show 184 ≤ first.toNat ∧ first.toNat ≤ 191 by omega))
  have hsize : bigEndian field < 2^64 := bigEndian_fits field (by omega)
  have htail : tail.length < 2^64 := by simp only [List.length_cons, List.length_append] at hlen; omega
  have hfirst : first.toNat < 256 := first.toBitVec.isLt
  have hsp0 : s0.sp = a.sp := by assumption
  have hsp_align : s0.spAligned = true := by assumption
  have hcl : alloyRlpHeapMultiLib.CodeLoaded heapMpl s0.mem := by assumption
  have hs : (56#64).ule (BitVec.ofNat 64 (bigEndian field)) = true := by bv_arith
  have hf : (BitVec.ofNat 64 tail.length).ult (BitVec.ofNat 64 (bigEndian field)) = false := by bv_arith
  have hl : (247#32).ult (BitVec.truncate 32 (BitVec.ofNat 64 first.toNat)) = false := by bv_arith
  have hremaining : (first :: (field ++ tail)).length - (1 + field.length + bigEndian field) =
      tail.length - bigEndian field := by
    simp only [List.length_cons, List.length_append]
    omega
  have hoff : (first :: (field ++ tail)).drop (1 + field.length) = tail := by simp [Nat.add_comm]
  let payload := tail.take (bigEndian field)
  have hpaylen : (payload.map UInt8.toBitVec).length = bigEndian field := by
    simp only [payload, List.length_map, List.length_take]; omega
  have hpaybound : (payload.map UInt8.toBitVec).length < 2^64 := by omega
  have hslice := pointsToBytesRO_split3 a.buf ((first :: (field ++ tail)).map UInt8.toBitVec)
    (1 + field.length) (bigEndian field) (by simp only [List.length_map, List.length_cons, List.length_append]; omega)
  have hslice' : inputBytes a.buf (first :: (field ++ tail)) =
      pointsToBytesRO (a.buf + BitVec.ofNat 64 (1 + field.length)) (payload.map UInt8.toBitVec) ∗
      (pointsToBytesRO a.buf (((first :: (field ++ tail)).take (1 + field.length)).map UInt8.toBitVec) ∗
        pointsToBytesRO (a.buf + BitVec.ofNat 64 (1 + field.length + bigEndian field))
          (((first :: (field ++ tail)).drop (1 + field.length + bigEndian field)).map UInt8.toBitVec)) := by
    simpa only [inputBytes, ← List.map_drop, ← List.map_take, hoff, payload] using hslice
  wp_conv_pre => rw [memRegion_split_sub a.sp 4096 4032 64]
  apply MultiPlacedLib.seq_codeLoaded (mid := HeapUtf8.fuPl1.base) hcl
  have hprefix := heapDecodeStr_long_field s0 first field tail a.buf a.cursor a.out
    (Or.inl (by omega)) hw hz hlen hpc hrun hsp_align (by assumption) (by assumption)
  refine SepWP.bind_sepPost hprefix
    (F := memRegion a.out 24 ∗ memRegion (a.sp - 4096#64) 4032 ∗
      pointsToBytesRO (heapMpl.ρ HeapUtf8.coreUtf8CharWidthSym) VerifiedLibraries.RustStd.corePlacedData1)
    (by rw [hsp0]; try sep_entail) ?_
  intro sm hpcm hrunm hm
  unfold heapDecodeStrFieldRegs at hm
  rcases hm with ⟨hspm, hfpm, h0m, h1m, h19m, h8m, h9m, h10m, h11m,
    h20m, h21m, h22m, h23m, h24m, h25m, h26m, h27m, h28m, hvm, hprocm⟩
  unfold heapDecodeStrSaved
  wp_conv_pre =>
    rw [hsp0, heapDecodeStr_sret, hslice', memRegion_split a.out 8 16 (by decide),
      memRegion_split (a.out + 8#64) 8 8 (by decide)]
    simp only [memRegion_eight, sepExists_sepConj_left, sepExists_sepConj_right]
  repeat' (apply SepWP.exists_elim; intro)
  wp_steps
  repeat' (wp_step; wp_steps)
  apply SepWP.done
  · simp only [arm64_norm]; bv_lin
  · wp_norm_lhs
  intro hcl_m
  have hutf8 := HeapUtf8.coreFromUtf8RO_process_ok RlpHeapPlaced.placeable
    (P := heapPC6.rebase heapPl6.base (fun _ => none))
    (by intro k hk; exact PlacedLib.externAt?_program_rebase_none _ _ _ _)
  wp_call hutf8 (a.buf + BitVec.ofNat 64 (1 + field.length), a.sp - 56#64,
    payload.map UInt8.toBitVec, _, _)
  cases hutf : VerifiedLibraries.RustStd.runUtf8Validation (payload.map UInt8.toBitVec) with
  | ok value =>
    cases value
    have hv : Utf8Valid payload := (utf8_model payload 0).mp hutf
    wp_conv_pre => simp only [hutf, VerifiedLibraries.RustStd.fromUtf8SretPost]
    wp_steps
    repeat' (wp_step; wp_steps)
    simp only [hoff, show Utf8Valid (tail.take (bigEndian field)) from hv, ite_true]
    rw [hslice']
    rw [memRegion_split_sub a.sp 4096 4032 64,
      memRegion_split_sub a.sp 64 8 56, memRegion_split_sub a.sp 56 8 48,
      memRegion_split_sub a.sp 48 8 40, memRegion_split_sub a.sp 40 8 32,
      memRegion_split_sub a.sp 32 8 24, memRegion_split_sub a.sp 24 8 16,
      memRegion_split_sub a.sp 16 8 8]
    unfold MallocngProcPreserved at *
    simp only [hremaining, hw]
    wp_done
  | error error =>
    have hv : ¬Utf8Valid payload := by
      intro hv
      have hh := (utf8_model payload 0).mpr hv
      change VerifiedLibraries.RustStd.runUtf8Validation (payload.map UInt8.toBitVec) = .ok () at hh
      rw [hutf] at hh
      contradiction
    refine SepWP.weaken_pre (sepConj_mono_right (sepConj_mono_right
      (sepConj_mono_left (heapDecodeStr_error_sret _ _ _ _ _ _)))) ?_
    wp_conv_pre => rw [memRegion_eight]
    simp only [sepExists_sepConj_left, sepExists_sepConj_right]
    apply SepWP.exists_elim; intro errword
    wp_steps
    repeat' (wp_step; wp_steps)
    simp only [hoff, show ¬Utf8Valid (tail.take (bigEndian field)) from hv, ite_false]
    rw [hslice']
    rw [memRegion_split_sub a.sp 4096 4032 64,
      memRegion_split_sub a.sp 64 8 56, memRegion_split_sub a.sp 56 8 48,
      memRegion_split_sub a.sp 48 8 40, memRegion_split_sub a.sp 40 8 32,
      memRegion_split_sub a.sp 32 8 24, memRegion_split_sub a.sp 24 8 16,
      memRegion_split_sub a.sp 16 8 8, memRegion_split (a.out + 8#64) 8 8 (by decide)]
    unfold MallocngProcPreserved at *
    simp only [hremaining, hw]
    wp_done

/- Recheck the nonallocating method bodies for every caller supervisor. The
actual validator contract is itself supervisor-parametric. -/
open Lean Meta Elab Command in
run_cmd do
  let ns := `CaseStudies.AlloyRlp.Proofs
  for (source, target) in [(`heapDecodeStr_long_parsed, `heapDecodeStr_svc_long_parsed)] do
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
            else if n == ``heapPC6_pairStep_0x58 then
              some (mkApp (.const (ns ++ `heapSvcPC6_pairStep_0x58) us) svc)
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
