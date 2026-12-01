module

public import CaseStudies.AlloyRlp.Proofs.HeapStringHeader
public import CaseStudies.AlloyRlp.Proofs.HeapStringModel
public import CaseStudies.AlloyRlp.Proofs.HeapStringError

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Complete short lists are rejected by the actual String method. -/
theorem heapDecodeStr_shortList [RlpHeapPlaced] (first : UInt8) (tail : List UInt8)
    (hp : 192 ≤ first.toNat ∧ first.toNat ≤ 247)
    (hfit : first.toNat - 192 ≤ tail.length) :
    let prog := heapPC6.rebase heapPl6.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "<alloy_rlp::header::Header>::decode_str")
      (heapDecodeStrErrorSpec (first :: tail) 7) := by
  have hbit : (BitVec.zeroExtend 64 (BitVec.truncate 32
      (BitVec.signExtend 64 first.toBitVec))).getLsbD 31 = true := by
    cases first with
    | ofBitVec b =>
      change 192 ≤ b.toNat ∧ b.toNat ≤ 247 at hp
      bv_bits
  have hge : (184#64).ule (BitVec.zeroExtend 64 first.toBitVec) = true := by
    have hv : first.toBitVec.toNat = first.toNat := rfl
    bv_arith
  have hlist : (200#32).ule (BitVec.truncate 32
      (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 first.toBitVec + 8#32) &&& 255#64)) = true := by
    have hv : first.toBitVec.toNat = first.toNat := rfl
    bv_bits
  have hsize8 : BitVec.zeroExtend 64 (first.toBitVec + 64#8) =
      BitVec.ofNat 64 (first.toNat - 192) := by
    have hv : first.toBitVec.toNat = first.toNat := rfl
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
      (BitVec.ofNat 64 (first.toNat - 192)) = false := by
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

/-- Truncated short lists return the structural error before the type error. -/
theorem heapDecodeStr_shortList_truncated [RlpHeapPlaced] (first : UInt8) (tail : List UInt8)
    (hp : 192 ≤ first.toNat ∧ first.toNat ≤ 247)
    (hfit : tail.length < first.toNat - 192) :
    let prog := heapPC6.rebase heapPl6.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "<alloy_rlp::header::Header>::decode_str")
      (heapDecodeStrErrorSpec (first :: tail) 2) := by
  have hbit : (BitVec.zeroExtend 64 (BitVec.truncate 32
      (BitVec.signExtend 64 first.toBitVec))).getLsbD 31 = true := by
    cases first with
    | ofBitVec b =>
      change 192 ≤ b.toNat ∧ b.toNat ≤ 247 at hp
      bv_bits
  have hge : (184#64).ule (BitVec.zeroExtend 64 first.toBitVec) = true := by
    have hv : first.toBitVec.toNat = first.toNat := rfl
    bv_arith
  have hlist : (200#32).ule (BitVec.truncate 32
      (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 first.toBitVec + 8#32) &&& 255#64)) = true := by
    have hv : first.toBitVec.toNat = first.toNat := rfl
    bv_bits
  have hsize8 : BitVec.zeroExtend 64 (first.toBitVec + 64#8) =
      BitVec.ofNat 64 (first.toNat - 192) := by
    have hv : first.toBitVec.toNat = first.toNat := rfl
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
      (BitVec.ofNat 64 (first.toNat - 192)) = true := by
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

/-- The noncanonical 0x81 followed by an ASCII byte is rejected before UTF-8. -/
theorem heapDecodeStr_81_noncanonical [RlpHeapPlaced] (second : UInt8) (tail : List UInt8)
    (hs : second.toNat < 128) :
    let prog := heapPC6.rebase heapPl6.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "<alloy_rlp::header::Header>::decode_str")
      (heapDecodeStrErrorSpec (129 :: second :: tail) 3) := by
  have hbit : (BitVec.zeroExtend 64 (BitVec.truncate 32
      (BitVec.signExtend 64 second.toBitVec))).getLsbD 31 = false := by
    cases second with
    | ofBitVec b =>
      change b.toNat < 128 at hs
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
  have hlen : (129 :: second :: tail : List UInt8).length < 2^64 := by assumption
  have hne : BitVec.ofNat 64 (129 :: second :: tail : List UInt8).length ≠ 0#64 := by
    have hpos : 0 < (129 :: second :: tail : List UInt8).length := by simp
    bv_arith
  have hrest : BitVec.ofNat 64 (129 :: second :: tail : List UInt8).length - 1#64 ≠ 0#64 := by
    have hpos : 2 ≤ (129 :: second :: tail : List UInt8).length := by simp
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


/-- A truncated short string is rejected before validation or allocation. -/
theorem heapDecodeStr_shortString_truncated [RlpHeapPlaced] (first : UInt8) (tail : List UInt8)
    (hp : 128 ≤ first.toNat ∧ first.toNat ≤ 183)
    (hfit : tail.length < first.toNat - 128) :
    let prog := heapPC6.rebase heapPl6.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "<alloy_rlp::header::Header>::decode_str")
      (heapDecodeStrErrorSpec (first :: tail) 2) := by
  by_cases h1 : first.toNat - 128 = 1
  · have heq : first = 129 := UInt8.eq_iff_toBitVec_eq.mpr (BitVec.eq_of_toNat_eq (by change first.toNat = 129; omega))
    have hnil : tail = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst first
    subst tail
    exact heapDecodeStr_81_empty
  have hbit : (BitVec.zeroExtend 64 (BitVec.truncate 32
      (BitVec.signExtend 64 first.toBitVec))).getLsbD 31 = true := by
    cases first with
    | ofBitVec b =>
      change 128 ≤ b.toNat ∧ b.toNat ≤ 183 at hp
      bv_bits
  have hge : (184#64).ule (BitVec.zeroExtend 64 first.toBitVec) = false := by
    have hv : first.toBitVec.toNat = first.toNat := rfl
    bv_arith
  have hsize : BitVec.zeroExtend 64 first.toBitVec &&& 127#64 =
      BitVec.ofNat 64 (first.toNat - 128) := by
    have hv : first.toBitVec.toNat = first.toNat := rfl
    bv_bits
  have hone : (BitVec.truncate 32 (BitVec.ofNat 64 (first.toNat - 128)) != 1#32) = true := by
    have hu : first.toNat < 256 := first.toBitVec.isLt
    bv_arith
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
  have hcmp : (BitVec.ofNat 64 (first.toNat - 128)).ule
      (BitVec.ofNat 64 (first :: tail).length - 1#64) = false := by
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

/- These nonallocating instruction proofs are valid for any supervisor;
it executes no SVC. This permits a cross-block call in any caller program. -/
open Lean Meta Elab Command in
run_cmd do
  let ns := `CaseStudies.AlloyRlp.Proofs
  for (source, target) in [(`heapDecodeStr_shortList, `heapDecodeStr_svc_shortList),
      (`heapDecodeStr_shortList_truncated, `heapDecodeStr_svc_shortList_truncated),
      (`heapDecodeStr_81_noncanonical, `heapDecodeStr_svc_81_noncanonical),
      (`heapDecodeStr_shortString_truncated, `heapDecodeStr_svc_shortString_truncated)] do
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

/-- Complete short-list rejection, through the actual wrapper RET. -/
theorem heapString_shortList [RlpHeapPlaced] (h : HeapContext) (first : UInt8)
    (tail initial : List UInt8) (hp : 192 ≤ first.toNat ∧ first.toNat ≤ 247)
    (hfit : first.toNat - 192 ≤ tail.length) :
    let prog := heapPC10.rebase heapPl10.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "rlp_decode_string")
      (alloyRlpHeapMultiLib.withCodeLoaded heapMpl
        (heapCallSpec heapMpl h (decoderArgs (first :: tail)) (first :: tail) initial 1
          (decodeStringResult (first :: tail)))) := by
  apply heapString_error_placed h (first :: tail) initial 7 (by decide)
  · have hd : decodeHeader (first :: tail) = .ok (⟨true, first.toNat - 192⟩, 1) := by
      have hf : 1 + (first.toNat - 192) ≤ (first :: tail).length := by simp only [List.length_cons]; omega
      simp [decodeHeader, show ¬first.toNat < 128 by omega, show ¬first.toNat ≤ 183 by omega,
        hp, explicitHeader] <;> omega
    exact heapString_list_model _ _ _ hd rfl
  · intro svc
    exact heapDecodeStr_svc_shortList svc first tail hp hfit

/-- Short-list truncation, through the actual wrapper RET. -/
theorem heapString_shortList_truncated [RlpHeapPlaced] (h : HeapContext) (first : UInt8)
    (tail initial : List UInt8) (hp : 192 ≤ first.toNat ∧ first.toNat ≤ 247)
    (hfit : tail.length < first.toNat - 192) :
    let prog := heapPC10.rebase heapPl10.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "rlp_decode_string")
      (alloyRlpHeapMultiLib.withCodeLoaded heapMpl
        (heapCallSpec heapMpl h (decoderArgs (first :: tail)) (first :: tail) initial 1
          (decodeStringResult (first :: tail)))) := by
  apply heapString_error_placed h (first :: tail) initial 2 (by decide)
  · have hd : decodeHeader (first :: tail) = .error .inputTooShort := by
      have hf : ¬1 + (first.toNat - 192) ≤ (first :: tail).length := by simp only [List.length_cons]; omega
      simp [decodeHeader, show ¬first.toNat < 128 by omega, show ¬first.toNat ≤ 183 by omega,
        hp, explicitHeader] <;> omega
    exact heapString_header_error_model _ _ hd
  · intro svc
    exact heapDecodeStr_svc_shortList_truncated svc first tail hp hfit

/-- Noncanonical one-byte spelling, through the actual wrapper RET. -/
theorem heapString_81_noncanonical [RlpHeapPlaced] (h : HeapContext) (second : UInt8)
    (tail initial : List UInt8) (hs : second.toNat < 128) :
    let prog := heapPC10.rebase heapPl10.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "rlp_decode_string")
      (alloyRlpHeapMultiLib.withCodeLoaded heapMpl
        (heapCallSpec heapMpl h (decoderArgs (129 :: second :: tail))
          (129 :: second :: tail) initial 1 (decodeStringResult (129 :: second :: tail)))) := by
  apply heapString_error_placed h (129 :: second :: tail) initial 3 (by decide)
  · have hd : decodeHeader (129 :: second :: tail) = .error .nonCanonicalSingleByte := by
      simp [decodeHeader, hs]
    exact heapString_header_error_model _ _ hd
  · intro svc
    exact heapDecodeStr_svc_81_noncanonical svc second tail hs

/-- Truncated short-string wrapper, with the header's error precedence. -/
theorem heapString_shortString_truncated [RlpHeapPlaced] (h : HeapContext) (first : UInt8)
    (tail initial : List UInt8) (hp : 128 ≤ first.toNat ∧ first.toNat ≤ 183)
    (hfit : tail.length < first.toNat - 128) :
    let prog := heapPC10.rebase heapPl10.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "rlp_decode_string")
      (alloyRlpHeapMultiLib.withCodeLoaded heapMpl
        (heapCallSpec heapMpl h (decoderArgs (first :: tail)) (first :: tail) initial 1
          (decodeStringResult (first :: tail)))) := by
  apply heapString_error_placed h (first :: tail) initial 2 (by decide)
  · have hd : decodeHeader (first :: tail) = .error .inputTooShort := by
      by_cases h1 : first.toNat - 128 = 1
      · have heq : first = 129 := UInt8.eq_iff_toBitVec_eq.mpr (BitVec.eq_of_toNat_eq (by change first.toNat = 129; omega))
        have hnil : tail = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst first
        subst tail
        decide
      · simp [decodeHeader, show ¬first.toNat < 128 by omega, hp.2, h1, explicitHeader]
        omega
    exact heapString_header_error_model _ _ hd
  · intro svc
    exact heapDecodeStr_svc_shortString_truncated svc first tail hp hfit

/-- Every short-list input is handled, including truncated payloads and an
arbitrary outside suffix, without assuming a successful parse. -/
theorem heapString_shortLists [RlpHeapPlaced] (h : HeapContext) (first : UInt8)
    (tail initial : List UInt8) (hp : 192 ≤ first.toNat ∧ first.toNat ≤ 247) :
    let prog := heapPC10.rebase heapPl10.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "rlp_decode_string")
      (alloyRlpHeapMultiLib.withCodeLoaded heapMpl
        (heapCallSpec heapMpl h (decoderArgs (first :: tail)) (first :: tail) initial 1
          (decodeStringResult (first :: tail)))) := by
  by_cases hfit : first.toNat - 192 ≤ tail.length
  · exact heapString_shortList h first tail initial hp hfit
  · exact heapString_shortList_truncated h first tail initial hp (by omega)

end CaseStudies.AlloyRlp.Proofs
