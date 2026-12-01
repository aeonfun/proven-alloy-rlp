module

public import CaseStudies.AlloyRlp.Proofs.DecodeAppendCoreNoAllocSpec
public import CaseStudies.AlloyRlp.Proofs.DecodeAppendHeaderWrapper

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 12000000
set_option Elab.async false

def appendListWrapperSpec [RlpTierCHeapPlaced] (h : HeapContext) (bytes payload : List UInt8)
    (header : Header) (off : Nat) (data : BitVec 64) (capacity length : Nat) : Spec CallMemory :=
  let r := appendUIntItems ((bytes.drop off).take header.payloadLength).length
    ((bytes.drop off).take header.payloadLength)
  { pre := fun m s =>
      ⌜s.readReg64 .x0 = m.input ∧ s.readReg64 .x1 = BitVec.ofNat 64 bytes.length ∧
        s.readReg64 .x2 = m.output ∧ s.sp = m.sp ∧ 240 ≤ m.sp.toNat ∧
        bytes.length < 2^64 ∧ m.input.toNat + bytes.length ≤ 2^64⌝ ∗
      inputBytes m.input bytes ∗
      (m.output ↦₆₄ data) ∗ ((m.output + 8#64) ↦₆₄ BitVec.ofNat 64 length) ∗
      ((m.output + 16#64) ↦₆₄ BitVec.ofNat 64 capacity) ∗ memRegion (m.output + 24#64) 16 ∗
      memRegion (m.sp - 240#64) 240 ∗
      pointsToBytesRO (tchMpl.ρ appendErrorTableSym) alloyRlpTierCHeapPlacedData0 ∗
      tierCOwnedVec h data 8 8 length capacity payload
    post := fun m s0 sf =>
      ⌜sf.readReg64 .x0 = BitVec.ofNat 64 r.error ∧ MallocngProcPreserved s0 sf⌝ ∗
      inputBytes m.input bytes ∗
      (m.output ↦₆₄ data) ∗ ((m.output + 8#64) ↦₆₄ BitVec.ofNat 64 (length + r.values.length)) ∗
      ((m.output + 16#64) ↦₆₄ BitVec.ofNat 64 capacity) ∗
      ((m.output + 24#64) ↦₆₄ BitVec.ofNat 64 (if r.error = 0 then off + header.payloadLength else 0)) ∗
      ((m.output + 32#64) ↦₆₄ BitVec.ofNat 64 r.error) ∗
      memRegion (m.sp - 240#64) 240 ∗
      pointsToBytesRO (tchMpl.ρ appendErrorTableSym) alloyRlpTierCHeapPlacedData0 ∗
      tierCOwnedVec h data 8 8 (length + r.values.length) capacity (payload ++ (r.values.map wordLE).flatten) }

/-- The complete actual wrapper for a nonempty list whose successful prefix
fits the existing vector. Includes partial results on malformed children. -/
theorem appendListWrapper_pure [RlpTierCHeapPlaced] (h : HeapContext) (bytes payload : List UInt8)
    (header : Header) (off : Nat) (data : BitVec 64) (capacity length : Nat)
    (ho : decodeHeader bytes = .ok (header, off)) (hl : header.list = true) (hn : 0 < header.payloadLength)
    (hroom : length + (appendUIntItems ((bytes.drop off).take header.payloadLength).length
      ((bytes.drop off).take header.payloadLength)).values.length ≤ capacity) :
    let prog := tchPurePC11.rebase tchPl11.base (fun _ => none)
    subroutine_ok prog (prog.fnAddr "rlp_decode_append_u64")
      (alloyRlpTierCHeapMultiLib.withCodeLoaded tchMpl
        (appendListWrapperSpec h bytes payload header off data capacity length)) := by
  dsimp only
  wp_entry
  have hfloor : 240 ≤ a.sp.toNat := by assumption
  have hcalleeStack : 144 ≤ (a.sp - 96#64).toNat := by bv_arith
  have hb : bytes.length < 2^64 := by assumption
  have hbound := decodeHeader_bounds bytes header off ho
  have hconsumed : BitVec.ofNat 64 bytes.length -
      BitVec.ofNat 64 (bytes.length - off - header.payloadLength) =
        BitVec.ofNat 64 (off + header.payloadLength) := by bv_arith
  wp_conv_pre => rw [memRegion_split_sub a.sp 240 144 96]
  wp_cut_codeLoaded
  wp_steps
  repeat' (wp_step; wp_steps)
  have hcall : tchPl11.base + 56#64 +
      (tchPl11.ρ "alloy_rlp::decode::decode_append::<u64>" - tchPl11.base - 56#64) =
        tchPl0.base := by
    have ha := decodeAppend_address 11
    change tchPl11.ρ _ = _ at ha
    rw [ha]; bv_arith
  simp only [hcall]
  apply SepWP.done
  · wp_norm_lhs
  · wp_norm_lhs
  intro hcl_m
  have hcore := appendCore_list_noalloc_cross h bytes payload header off data capacity length ho hl hn hroom
  dsimp only [MultiPlacedLib.withCodeLoaded, appendCoreListSpec, appendRawVec] at hcore
  wp_call hcore
    ⟨a.input, a.sp - 72#64, a.sp - 56#64, a.sp - 96#64, a.sp - 96#64⟩
  rcases ‹MallocngProcPreserved _ _› with ⟨hfs, htrace, htp, hstart, horacle, hsym, hsig⟩
  simp only [wp_norm] at hfs htrace htp hstart horacle hsym hsig
  have htag := hpost
  let r := appendUIntItems ((bytes.drop off).take header.payloadLength).length
    ((bytes.drop off).take header.payloadLength)
  have htable := append_table_length
  try unfold appendRawVec
  by_cases herr : r.error = 0
  all_goals dsimp only [r] at herr
  · have ht : w = 2^64 - 1 := by simpa only [r, AppendReturnTag, herr, ↓reduceIte] using htag
    subst w
    simp only [herr, ↓reduceIte]
    unfold MallocngProcPreserved
    wp_steps
    repeat' (wp_step; wp_steps)
    rw [memRegion_split_sub a.sp 240 144 96,
      memRegion_split_sub a.sp 96 24 72, memRegion_split_sub a.sp 72 8 64,
      memRegion_split_sub a.sp 64 8 56, memRegion_split_sub a.sp 56 24 32,
      memRegion_split_sub a.sp 32 8 24, memRegion_split_sub a.sp 24 8 16,
      memRegion_split_sub a.sp 16 8 8]
    wp_done
  · have ht : w < 8 ∧ appendWrapperErrorCode w = r.error := by
      simpa only [r, AppendReturnTag, herr, ↓reduceIte] using htag
    have hcases : w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3 ∨ w = 4 ∨ w = 5 ∨ w = 6 ∨ w = 7 := by omega
    rcases hcases with he | he | he | he | he | he | he | he
    all_goals
      subst w
      have he : r.error = appendWrapperErrorCode _ := ht.2.symm
      dsimp only [r] at he
      simp only [herr, ↓reduceIte]
      simp only [he, appendWrapperErrorCode]
      unfold MallocngProcPreserved
      wp_steps
      repeat' (wp_step; wp_steps)
      rw [memRegion_split_sub a.sp 240 144 96,
        memRegion_split_sub a.sp 96 24 72, memRegion_split_sub a.sp 72 8 64,
        memRegion_split_sub a.sp 64 8 56, memRegion_split_sub a.sp 56 24 32,
        memRegion_split_sub a.sp 32 8 24, memRegion_split_sub a.sp 24 8 16,
        memRegion_split_sub a.sp 16 8 8]
      wp_done

end CaseStudies.AlloyRlp.Proofs
