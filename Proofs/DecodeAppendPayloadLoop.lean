module

public import CaseStudies.AlloyRlp.Proofs.DecodeAppendOwnedChild
public import CaseStudies.AlloyRlp.Proofs.DecodeAppendChildErrors

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000

def appendPayloadMemory (h : HeapContext) (sp p vec data : BitVec 64)
    (capacity length : Nat) (payload bytes : List UInt8) : SepProp :=
  tierCOwnedVec h data 8 8 length capacity payload ∗ appendRawVec vec data capacity length ∗
    ((sp + 8#64) ↦₆₄ p) ∗ ((sp + 16#64) ↦₆₄ BitVec.ofNat 64 bytes.length) ∗
    inputBytes p bytes ∗ memRegion (sp + 24#64) 24 ∗ memRegion (sp - 32#64) 32

def appendPayloadPost (h : HeapContext) (entry : State) (p vec data : BitVec 64)
    (capacity length : Nat) (payload bytes : List UInt8) (r : AppendResult) :=
  sepPost (fun sf => appendChildReturnStable entry sf ∧
      if r.error = 0 then sf.readReg64 .x8 = 0#64 else
        ∃ tag, tag < 8 ∧ sf.readReg64 .x19 = BitVec.ofNat 64 tag ∧ appendWrapperErrorCode tag = r.error)
    (tierCOwnedVec h data 8 8 (length + r.values.length) capacity
        (payload ++ (r.values.map wordLE).flatten) ∗
      appendRawVec vec data capacity (length + r.values.length) ∗ inputBytes p bytes ∗
      memRegion (entry.sp + 8#64) 16 ∗ memRegion (entry.sp + 24#64) 24 ∗
      memRegion (entry.sp - 32#64) 32)

/-- The complete nonallocating payload loop, including arbitrary successful
prefixes followed by malformed children. Fuel is bounded below by wire length
and is only the induction measure; the result uses the reviewed byte-length fuel. -/
theorem appendCore_payload_noalloc_pure [RlpTierCHeapPlaced] (h : HeapContext) (fuel : Nat)
    (s0 : State) (p vec data : BitVec 64) (capacity length : Nat) (payload bytes : List UInt8)
    (hn : bytes ≠ []) (hf : bytes.length ≤ fuel)
    (hroom : length + (appendUIntItems bytes.length bytes).values.length ≤ capacity)
    (hb : bytes.length < 2^64) (hptr : p.toNat + bytes.length ≤ 2^64)
    (hfloor : 32 ≤ s0.sp.toNat) (hpc : s0.pc = tchPl0.base + 340#64)
    (hrun : s0.status = .Running) (hsp : s0.spAligned = true)
    (hx2 : s0.readReg64 .x2 = vec) (hx8 : s0.readReg64 .x8 = BitVec.ofNat 64 bytes.length)
    (hx19 : s0.readReg64 .x19 = 1#64)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded tchMpl s0.mem) :
    SepWP (tchPurePC0.rebase tchPl0.base (fun _ => none))
      (tchPl0.base + (if (appendUIntItems bytes.length bytes).error = 0 then 708#64 else 756#64)) s0
      (appendPayloadMemory h s0.sp p vec data capacity length payload bytes)
      (appendPayloadPost h s0 p vec data capacity length payload bytes (appendUIntItems bytes.length bytes)) := by
  induction fuel generalizing s0 p length payload bytes with
  | zero => have hz : bytes.length = 0 := by omega
            exact False.elim (hn (List.eq_nil_of_length_eq_zero hz))
  | succ fuel ih =>
    cases bytes with
    | nil => contradiction
    | cons first tail =>
      cases hd : decodeU64 (first :: tail) with
      | error e =>
        have he0 : e.code ≠ 0 := by cases e <;> simp [DecodeError.code, RlpError.code] <;> split <;> decide
        simp only [List.length_cons, appendUIntItems, hd, he0, ↓reduceIte]
        refine SepWP.done_sepPost
          (appendCore_child_error_pure s0 (first :: tail) p e (by simp) hd hb hptr hfloor hpc hrun hsp hx8 hx19)
          (F := tierCOwnedVec h data 8 8 length capacity payload ∗ appendRawVec vec data capacity length)
          ?_ ?_ ?_
        · simp only [appendPayloadMemory, sepConj_assoc]
          apply Entails.pure_right hcl
          sep_frame
        · intro sf _ _ hh
          rcases hh with ⟨tag, ht, htag, hcode, hstable⟩
          exact ⟨hstable, by simpa only [he0, ↓reduceIte] using ⟨tag, ht, htag, hcode⟩⟩
        · simp only [appendPayloadPost, List.length_nil, Nat.add_zero, List.map_nil, List.flatten_nil,
            List.append_nil]
          sep_frame
      | ok result =>
        rcases result with ⟨value, consumed⟩
        have hprogress := heap_uint_progress 8 (first :: tail) value consumed hd
        have hrec := appendUIntItems_cons first tail value consumed hd
        have hroomChild : length < capacity := by
          rw [hrec] at hroom
          simp only [List.length_cons] at hroom
          omega
        have hroomTail : length + 1 +
            (appendUIntItems ((first :: tail).drop consumed).length ((first :: tail).drop consumed)).values.length ≤
              capacity := by
          rw [hrec] at hroom
          simp only [List.length_cons] at hroom
          omega
        rw [hrec]
        apply MultiPlacedLib.seq_codeLoaded
          (mid := tchPl0.base + (if ((first :: tail).drop consumed).length = 0 then 708#64 else 340#64)) hcl
        refine SepWP.bind_sepPost
          (appendCore_owned_child_success_pure h s0 (first :: tail) payload value consumed p vec data
            capacity length hd hroomChild hb hpc hrun hsp hx2 hx8)
          (F := memRegion (s0.sp + 24#64) 24 ∗ memRegion (s0.sp - 32#64) 32)
          (by unfold appendPayloadMemory; sep_frame) ?_
        intro sm hpcm hrunm hm
        apply SepWP.done hpcm hrunm
        intro hclm
        rcases hm with ⟨h8m, hstable⟩
        have hspm : sm.sp = s0.sp := hstable.1
        by_cases hnil : (first :: tail).drop consumed = []
        · simp only [hnil, List.length_nil, ↓reduceIte] at hpcm h8m ⊢
          unfold appendPayloadPost
          apply SepWP.done hpcm hrunm
          constructor
          · exact ⟨appendItemStable_to_return hstable, by simpa [appendUIntItems] using h8m⟩
          · simp only [appendUIntItems, List.length_cons, List.length_nil, Nat.zero_add, List.map_cons,
              List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil, Nat.add_zero]
            rw [memRegion_split (s0.sp + 8#64) 8 8 (by decide),
              memRegion_eight (s0.sp + 8#64), memRegion_eight (s0.sp + 8#64 + 8#64)]
            simp only [sepExists_sepConj_left, sepExists_sepConj_right]
            apply Entails.sepExists_right (0#64)
            apply Entails.sepExists_right (p + BitVec.ofNat 64 consumed)
            sep_entail
        · have hne : ((first :: tail).drop consumed).length ≠ 0 := by
            exact fun he => hnil (List.eq_nil_of_length_eq_zero he)
          simp only [hne, ↓reduceIte] at hpcm
          have hbt : ((first :: tail).drop consumed).length < 2^64 := by
            simp only [List.length_drop] at *; omega
          have hft : ((first :: tail).drop consumed).length ≤ fuel := by
            simp only [List.length_drop, List.length_cons] at *; omega
          have hpn : (p + BitVec.ofNat 64 consumed).toNat = p.toNat + consumed := by
            have hlt : consumed < (first :: tail).length := by
              simp only [List.length_drop] at hne; omega
            bv_arith
          have hpt : (p + BitVec.ofNat 64 consumed).toNat + ((first :: tail).drop consumed).length ≤ 2^64 := by
            rw [hpn]
            simp only [List.length_drop] at *
            omega
          have htakeLen : ((first :: tail).take consumed).length = consumed := by
            simp only [List.length_take, Nat.min_eq_left hprogress.2.1]
          have hwire : (first :: tail).take consumed ++ (first :: tail).drop consumed = first :: tail :=
            List.take_append_drop _ _
          have hsplitInput : inputBytes p (first :: tail) =
              inputBytes p ((first :: tail).take consumed) ∗
                inputBytes (p + BitVec.ofNat 64 consumed) ((first :: tail).drop consumed) := by
            unfold inputBytes
            conv =>
              lhs
              rw [← hwire]
            rw [List.map_append, pointsToBytesRO_append, List.length_map, htakeLen]
          have hnext := ih sm (p + BitVec.ofNat 64 consumed) (length + 1) (payload ++ wordLE value)
            ((first :: tail).drop consumed) hnil hft hroomTail hbt hpt
            (by simpa only [hspm] using hfloor) hpcm hrunm
            (by simpa only [State.spAligned, hspm] using hsp)
            (hstable.2.2.2.1.trans hx2) h8m (hstable.2.2.2.2.1.trans hx19) hclm
          refine SepWP.done_sepPost hnext
            (F := inputBytes p ((first :: tail).take consumed)) ?_ ?_ ?_
          · simp only [appendPayloadMemory, hspm]
            rw [hsplitInput]
            sep_frame
          · intro sf _ _ hh
            exact ⟨appendChildReturnStable_trans (appendItemStable_to_return hstable) hh.1, hh.2⟩
          · simp only [appendPayloadPost, List.map_cons, List.flatten_cons, List.length_cons,
              Nat.add_assoc, List.append_assoc, hspm]
            rw [hsplitInput]
            sep_entail

end CaseStudies.AlloyRlp.Proofs
