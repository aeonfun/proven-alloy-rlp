module

public import CaseStudies.AlloyRlp.Proofs.HeapStringHeaderShort

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Long forms reject a missing length-field byte before reading the field. -/
theorem heapDecodeStr_long_truncated [RlpHeapPlaced] (first : UInt8) (tail : List UInt8)
    (hp : (184 ≤ first.toNat ∧ first.toNat ≤ 191) ∨ 248 ≤ first.toNat)
    (hfit : tail.length < heapLongWidth first) :
    let prog := heapPC6.rebase heapPl6.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "<alloy_rlp::header::Header>::decode_str")
      (heapDecodeStrErrorSpec (first :: tail) 2) := by
  have hv : first.toBitVec.toNat = first.toNat := rfl
  have hu : first.toNat < 256 := first.toBitVec.isLt
  have hw := heapLongWidth_bounds first hp
  have hbit : (BitVec.zeroExtend 64 (BitVec.truncate 32
      (BitVec.signExtend 64 first.toBitVec))).getLsbD 31 = true := by bv_bits
  have hge : (184#64).ule (BitVec.zeroExtend 64 first.toBitVec) = true := by bv_arith
  have hlist : (200#32).ule (BitVec.truncate 32
      (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 first.toBitVec + 8#32) &&& 255#64)) = false := by bv_bits
  have hwidth : BitVec.zeroExtend 64
      (BitVec.zeroExtend 32 first.toBitVec -
        if (247#64).ult (BitVec.zeroExtend 64 first.toBitVec) = true then
          4294967287#32 else 4294967223#32) &&& 255#64 =
      BitVec.ofNat 64 (heapLongWidth first) := by
    unfold heapLongWidth
    bv_bits
  dsimp only
  wp_entry
  simp only [inputBytes, List.map_cons, pointsToBytesRO_cons]
  wp_conv_pre =>
    rw [memRegion_split_sub a.sp 4096 4032 64,
      memRegion_split_sub a.sp 64 32 32,
      memRegion_split_sub a.sp 32 8 24,
      memRegion_split_sub a.sp 24 8 16,
      memRegion_split_sub a.sp 16 8 8,
      memRegion_split a.out 8 16 (by decide), memRegion_eight]
  simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  repeat' (apply SepWP.exists_elim; intro)
  have hlen : (first :: tail).length < 2^64 := by assumption
  have hne : BitVec.ofNat 64 (first :: tail).length ≠ 0#64 := by
    have hpos : 0 < (first :: tail).length := by simp
    bv_arith
  have hcmp : (BitVec.ofNat 64 (first :: tail).length - 1#64).ult
      (BitVec.ofNat 64 (heapLongWidth first)) = true := by
    have hlen' : (first :: tail).length = tail.length + 1 := rfl
    bv_arith
  wp_steps
  repeat' (wp_step; wp_steps)
  rw [memRegion_split a.cursor 8 8 (by decide), memRegion_eight]
  simp only [sepExists_sepConj_right]
  rw [memRegion_split_sub a.sp 4096 4032 64,
    memRegion_split_sub a.sp 64 32 32,
    memRegion_split_sub a.sp 32 8 24,
    memRegion_split_sub a.sp 24 8 16,
    memRegion_split_sub a.sp 16 8 8]
  unfold MallocngProcPreserved
  wp_done


/-- Leading zero is rejected immediately for every long-form field width. -/
theorem heapDecodeStr_long_zero [RlpHeapPlaced] (first : UInt8) (tail : List UInt8)
    (hp : (184 ≤ first.toNat ∧ first.toNat ≤ 191) ∨ 248 ≤ first.toNat)
    (hfit : heapLongWidth first ≤ tail.length + 1) :
    let prog := heapPC6.rebase heapPl6.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "<alloy_rlp::header::Header>::decode_str")
      (heapDecodeStrErrorSpec (first :: 0 :: tail) 1) := by
  have hv : first.toBitVec.toNat = first.toNat := rfl
  have hu : first.toNat < 256 := first.toBitVec.isLt
  have hw := heapLongWidth_bounds first hp
  have hbit : (BitVec.zeroExtend 64 (BitVec.truncate 32
      (BitVec.signExtend 64 first.toBitVec))).getLsbD 31 = true := by bv_bits
  have hge : (184#64).ule (BitVec.zeroExtend 64 first.toBitVec) = true := by bv_arith
  have hlist : (200#32).ule (BitVec.truncate 32
      (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 first.toBitVec + 8#32) &&& 255#64)) = false := by bv_bits
  have hwidth : BitVec.zeroExtend 64
      (BitVec.zeroExtend 32 first.toBitVec -
        if (247#64).ult (BitVec.zeroExtend 64 first.toBitVec) = true then
          4294967287#32 else 4294967223#32) &&& 255#64 =
      BitVec.ofNat 64 (heapLongWidth first) := by
    unfold heapLongWidth
    bv_bits
  dsimp only
  wp_entry
  simp only [inputBytes, List.map_cons, pointsToBytesRO_cons]
  wp_conv_pre =>
    rw [memRegion_split_sub a.sp 4096 4032 64,
      memRegion_split_sub a.sp 64 32 32,
      memRegion_split_sub a.sp 32 8 24,
      memRegion_split_sub a.sp 24 8 16,
      memRegion_split_sub a.sp 16 8 8,
      memRegion_split a.out 8 16 (by decide), memRegion_eight]
  simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  repeat' (apply SepWP.exists_elim; intro)
  have hlen : (first :: 0 :: tail).length < 2^64 := by assumption
  have hne : BitVec.ofNat 64 (first :: 0 :: tail).length ≠ 0#64 := by
    have hpos : 0 < (first :: 0 :: tail).length := by simp
    bv_arith
  have hcmp : (BitVec.ofNat 64 (first :: 0 :: tail).length - 1#64).ult
      (BitVec.ofNat 64 (heapLongWidth first)) = false := by
    have hlen' : (first :: 0 :: tail).length = tail.length + 2 := rfl
    bv_arith
  wp_steps
  repeat' (wp_step; wp_steps)
  rw [memRegion_split a.cursor 8 8 (by decide), memRegion_eight]
  simp only [sepExists_sepConj_right]
  rw [memRegion_split_sub a.sp 4096 4032 64,
    memRegion_split_sub a.sp 64 32 32,
    memRegion_split_sub a.sp 32 8 24,
    memRegion_split_sub a.sp 24 8 16,
    memRegion_split_sub a.sp 16 8 8]
  unfold MallocngProcPreserved
  wp_done


/- These nonallocating instruction proofs are valid for any supervisor;
it executes no SVC. This permits a cross-block call in any caller program. -/
open Lean Meta Elab Command in
run_cmd do
  let ns := `CaseStudies.AlloyRlp.Proofs
  for (source, target) in [(`heapDecodeStr_long_truncated, `heapDecodeStr_svc_long_truncated),
      (`heapDecodeStr_long_zero, `heapDecodeStr_svc_long_zero)] do
    let .thmInfo ci ← getConstInfo (ns ++ source) | throwError "expected checked proof"
    liftTermElabM do
      withLocalDeclD `svc (← mkArrow (mkConst ``Arm64.State) (mkConst ``Arm64.State)) fun svc => do
        let translate := fun (e : Expr) => e.replace fun
          | .const n us =>
            if n == ``heapDecodeStr_81_empty then some (mkApp (.const ``heapDecodeStr_svc_81_empty us) svc)
            else if n == ``heapPC6 then some (mkApp (.const ``heapSvcPC6 us) svc)
            else if n == ``Syscall.standard then some svc
            else if n.getPrefix == ns && n.getString!.startsWith "heapPC6_rebase_fetch_" then
              some (mkApp (.const (ns ++ Name.mkSimple
                (n.getString!.replace "heapPC6_" "heapSvcPC6_")) us) svc)
            else none
          | _ => none
        let type ← mkForallFVars #[svc] (translate ci.type)
        let value ← mkLambdaFVars #[svc] (translate ci.value)
        addDecl (.thmDecl {
          name := ns ++ target
          levelParams := ci.levelParams
          type := type
          value := value })


/-- Every long-form length-field truncation, including long lists, reaches the
wrapper's exact cleared error record and RET. -/
theorem heapString_long_truncated [RlpHeapPlaced] (h : HeapContext) (first : UInt8)
    (tail initial : List UInt8)
    (hp : (184 ≤ first.toNat ∧ first.toNat ≤ 191) ∨ 248 ≤ first.toNat)
    (hf : tail.length < heapLongWidth first) :
    let prog := heapPC10.rebase heapPl10.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "rlp_decode_string")
      (alloyRlpHeapMultiLib.withCodeLoaded heapMpl
        (heapCallSpec heapMpl h (decoderArgs (first :: tail)) (first :: tail) initial 1
          (decodeStringResult (first :: tail)))) := by
  apply heapString_error_placed h (first :: tail) initial 2 (by decide)
  · apply heapString_header_error_model _ .inputTooShort
    have hs : ¬first.toNat < 128 := by omega
    have hs' : ¬first.toNat ≤ 183 := by omega
    have hl : ¬(192 ≤ first.toNat ∧ first.toNat ≤ 247) := by omega
    have hn : min (heapLongWidth first) tail.length < heapLongWidth first := by omega
    simp only [heapLongWidth] at hn
    simp [decodeHeader, hs, hs', hl, hn]
  · intro svc
    exact heapDecodeStr_svc_long_truncated svc first tail hp hf

/-- Leading-zero long length fields are rejected before any payload check. -/
theorem heapString_long_zero [RlpHeapPlaced] (h : HeapContext) (first : UInt8)
    (tail initial : List UInt8)
    (hp : (184 ≤ first.toNat ∧ first.toNat ≤ 191) ∨ 248 ≤ first.toNat)
    (hf : heapLongWidth first ≤ tail.length + 1) :
    let prog := heapPC10.rebase heapPl10.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "rlp_decode_string")
      (alloyRlpHeapMultiLib.withCodeLoaded heapMpl
        (heapCallSpec heapMpl h (decoderArgs (first :: 0 :: tail)) (first :: 0 :: tail) initial 1
          (decodeStringResult (first :: 0 :: tail)))) := by
  apply heapString_error_placed h (first :: 0 :: tail) initial 1 (by decide)
  · apply heapString_header_error_model _ .leadingZero
    have hs : ¬first.toNat < 128 := by omega
    have hs' : ¬first.toNat ≤ 183 := by omega
    have hl : ¬(192 ≤ first.toNat ∧ first.toNat ≤ 247) := by omega
    have hw := heapLongWidth_bounds first hp
    have hn : ¬min (heapLongWidth first) (tail.length + 1) < heapLongWidth first := by omega
    have hhead : ((0 :: tail : List UInt8).take (heapLongWidth first)).head? = some 0 := by
      cases hwid : heapLongWidth first with
      | zero => omega
      | succ w => simp
    simp only [heapLongWidth] at hn hhead
    simp [decodeHeader, hs, hs', hl, hn, hhead]
  · intro svc
    exact heapDecodeStr_svc_long_zero svc first tail hp hf

end CaseStudies.AlloyRlp.Proofs
