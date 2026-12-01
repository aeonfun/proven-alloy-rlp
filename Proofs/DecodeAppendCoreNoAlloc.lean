module

public import CaseStudies.AlloyRlp.Proofs.DecodeAppendPayloadLoop
public import CaseStudies.AlloyRlp.Proofs.DecodeAppendHeaderPureEntry
public import CaseStudies.AlloyRlp.Proofs.DecodeAppendReturnSuccess

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000

theorem append_proc_trans {s0 sm sf : State}
    (hm : MallocngProcPreserved s0 sm) (hf : MallocngProcPreserved sm sf) :
    MallocngProcPreserved s0 sf := by
  unfold MallocngProcPreserved at *
  simp_all

def AppendReturnTag (r : AppendResult) (tag : Nat) : Prop :=
  if r.error = 0 then tag = 2^64 - 1 else tag < 8 ∧ appendWrapperErrorCode tag = r.error

def appendCoreNoAllocPost (h : HeapContext) (entry : State) (p cursor out vec data : BitVec 64)
    (capacity length : Nat) (payload bytes : List UInt8) (header : Header) (off : Nat) (r : AppendResult) :=
  sepPost (fun sf => sf.sp = entry.sp ∧ CalleeSavedPreserved entry sf ∧ MallocngProcPreserved entry sf)
    (∃∗ tag : Nat, ⌜AppendReturnTag r tag⌝ ∗
      inputBytes p bytes ∗ (cursor ↦₆₄ (p + BitVec.ofNat 64 (off + header.payloadLength))) ∗
      ((cursor + 8#64) ↦₆₄ BitVec.ofNat 64 (bytes.length - off - header.payloadLength)) ∗
      (out ↦₆₄ BitVec.ofNat 64 tag) ∗ memRegion (out + 8#64) 16 ∗
      memRegion (entry.sp - 144#64) 144 ∗
      tierCOwnedVec h data 8 8 (length + r.values.length) capacity (payload ++ (r.values.map wordLE).flatten) ∗
      appendRawVec vec data capacity (length + r.values.length))

/-- Complete canonical nonempty-list core execution when the existing vector
can hold the maximal successful append prefix. Every short/long header width,
integer, malformed child, partial append and real epilogue is covered. -/
theorem appendCore_list_noalloc_pure [RlpTierCHeapPlaced] (h : HeapContext) (s0 : State)
    (bytes payload : List UInt8) (header : Header) (off : Nat) (p cursor out vec data : BitVec 64)
    (capacity length : Nat) (ho : decodeHeader bytes = .ok (header, off))
    (hl : header.list = true) (hn : 0 < header.payloadLength)
    (hroom : length + (appendUIntItems ((bytes.drop off).take header.payloadLength).length
      ((bytes.drop off).take header.payloadLength)).values.length ≤ capacity)
    (hb : bytes.length < 2^64) (hptr : p.toNat + bytes.length ≤ 2^64)
    (hfloor : 144 ≤ s0.sp.toNat) (hpc : s0.pc = tchPl0.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx0 : s0.readReg64 .x0 = out)
    (hx1 : s0.readReg64 .x1 = cursor) (hx2 : s0.readReg64 .x2 = vec)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded tchMpl s0.mem) :
    SepWP (tchPurePC0.rebase tchPl0.base (fun _ => none)) (s0.readReg64 .lr) s0
      (inputBytes p bytes ∗ (cursor ↦₆₄ p) ∗
        ((cursor + 8#64) ↦₆₄ BitVec.ofNat 64 bytes.length) ∗ memRegion (s0.sp - 144#64) 144 ∗
        memRegion out 24 ∗ tierCOwnedVec h data 8 8 length capacity payload ∗
        appendRawVec vec data capacity length)
      (appendCoreNoAllocPost h s0 p cursor out vec data capacity length payload bytes header off
        (appendUIntItems ((bytes.drop off).take header.payloadLength).length
          ((bytes.drop off).take header.payloadLength))) := by
  let wire := (bytes.drop off).take header.payloadLength
  let beforeBytes := bytes.take off
  let afterBytes := (bytes.drop off).drop header.payloadLength
  have hbound := decodeHeader_bounds bytes header off ho
  have hwirelen : wire.length = header.payloadLength := by
    simp only [wire, List.length_take, List.length_drop]; omega
  have hbefore : beforeBytes.length = off := by simp only [beforeBytes, List.length_take]; omega
  have hsplit : bytes = beforeBytes ++ (wire ++ afterBytes) := by
    calc
      bytes = beforeBytes ++ bytes.drop off := (List.take_append_drop off bytes).symm
      _ = beforeBytes ++ (wire ++ afterBytes) := by
        exact congrArg (fun xs => beforeBytes ++ xs)
          (List.take_append_drop header.payloadLength (bytes.drop off)).symm
  have hinput : inputBytes p bytes = inputBytes p beforeBytes ∗
      inputBytes (p + BitVec.ofNat 64 off) wire ∗
      inputBytes (p + BitVec.ofNat 64 off + BitVec.ofNat 64 wire.length) afterBytes := by
    simp only [hsplit, inputBytes, List.map_append, pointsToBytesRO_append, List.length_map, hbefore]
  have hwirebound : wire.length < 2^64 := by omega
  have hwirepos : wire ≠ [] := by intro he; simp [he] at hwirelen; omega
  have hpadd : (p + BitVec.ofNat 64 off).toNat = p.toNat + off := by bv_arith
  have hwireptr : (p + BitVec.ofNat 64 off).toNat + wire.length ≤ 2^64 := by rw [hpadd]; omega
  wp_conv_pre => rw [memRegion_split_sub s0.sp 144 32 112]
  apply MultiPlacedLib.seq_codeLoaded (mid := tchPl0.base + 340#64) hcl
  refine SepWP.bind_sepPost (appendCore_list_enter_pure s0 bytes header off p cursor out vec ho hl hn
    hb hpc hrun hsp hx0 hx1 hx2)
    (F := memRegion (s0.sp - 144#64) 32 ∗ memRegion out 24 ∗
      tierCOwnedVec h data 8 8 length capacity payload ∗ appendRawVec vec data capacity length)
    (by sep_frame) ?_
  intro sm hpcm hrunm hm
  apply SepWP.done hpcm hrunm
  intro hclm
  rcases hm with ⟨hspm, hfpm, h0m, h1m, h2m, h8m, h19m, h21m,
    h24m, h25m, h26m, h27m, h28m, hvm, hprocm⟩
  have hspmAligned : sm.spAligned = true := by
    have hh := hsp
    simp only [State.spAligned] at hh ⊢
    rw [hspm]
    bv_bits
  have hloop := appendCore_payload_noalloc_pure h wire.length sm (p + BitVec.ofNat 64 off) vec data
    capacity length payload wire hwirepos (Nat.le_refl _) hroom hwirebound hwireptr
    (by rw [hspm]; bv_arith) hpcm hrunm hspmAligned
    h2m (by simpa only [hwirelen] using h8m) h19m hclm
  apply MultiPlacedLib.seq_codeLoaded
    (mid := tchPl0.base + (if (appendUIntItems wire.length wire).error = 0 then 708#64 else 756#64)) hclm
  refine SepWP.bind_sepPost hloop
    (F := inputBytes p beforeBytes ∗
      inputBytes (p + BitVec.ofNat 64 off + BitVec.ofNat 64 wire.length) afterBytes ∗
      (cursor ↦₆₄ (p + BitVec.ofNat 64 (off + header.payloadLength))) ∗
      ((cursor + 8#64) ↦₆₄ BitVec.ofNat 64 (bytes.length - off - header.payloadLength)) ∗
      memRegion (s0.sp - 112#64) 8 ∗ appendCoreSaved (s0.sp - 112#64) s0 ∗ memRegion out 24)
    (by simp only [appendPayloadMemory, hspm, hwirelen, hinput]; sep_frame) ?_
  intro sb hpcb hrunb hbody
  apply SepWP.done hpcb hrunb
  intro hclb
  rcases hbody with ⟨hstable, hresult⟩
  rcases hstable with ⟨hspb, h0b, h24b, h25b, h26b, h27b, h28b, hvb, hprocb⟩
  have hspb0 : sb.sp = s0.sp - 112#64 := hspb.trans hspm
  have hspbAligned : sb.spAligned = true := by simpa only [State.spAligned, hspb] using hspmAligned
  have h0b0 : sb.readReg64 .x0 = out := h0b.trans h0m
  have hcsb : ∀ r ∈ ([.x24, .x25, .x26, .x27, .x28] : List Reg),
      sb.readReg64 r = s0.readReg64 r := by
    intro r hr
    simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · exact h24b.trans h24m
    · exact h25b.trans h25m
    · exact h26b.trans h26m
    · exact h27b.trans h27m
    · exact h28b.trans h28m
  have hvb0 := hvb.trans hvm
  have hprocb0 := append_proc_trans hprocm hprocb
  by_cases herr : (appendUIntItems wire.length wire).error = 0
  · simp only [herr, ↓reduceIte] at hpcb
    refine SepWP.done_sepPost (appendCore_return_success_pure s0 sb out hpcb hrunb
      hspbAligned h0b0 hcsb hvb0)
      (F := tierCOwnedVec h data 8 8 (length + (appendUIntItems wire.length wire).values.length) capacity
          (payload ++ ((appendUIntItems wire.length wire).values.map wordLE).flatten) ∗
        appendRawVec vec data capacity (length + (appendUIntItems wire.length wire).values.length) ∗
        inputBytes p bytes ∗
        (cursor ↦₆₄ (p + BitVec.ofNat 64 (off + header.payloadLength))) ∗
        ((cursor + 8#64) ↦₆₄ BitVec.ofNat 64 (bytes.length - off - header.payloadLength)) ∗
        memRegion (s0.sp - 144#64) 32) ?_ ?_ ?_
    · simp only [appendPayloadPost, hspb0, hspm]
      rw [memRegion_split (s0.sp - 112#64) 8 40 (by decide), memRegion_split (s0.sp - 112#64 + 8#64) 16 24 (by decide)]
      simp only [hspb0, hinput]
      sep_frame
    · intro sf _ _ hf
      exact ⟨by rw [hf.1, hspb0]; bv_arith, hf.2.1,
        append_proc_trans hprocb0 hf.2.2⟩
    · skip
      apply Entails.sepExists_right (2^64 - 1)
      apply Entails.pure_right (by
        change AppendReturnTag (appendUIntItems wire.length wire) (2^64 - 1)
        simp [AppendReturnTag, herr])
      rw [memRegion_split_sub s0.sp 144 32 112]
      simp only [hspb0]
      dsimp only [wire]
      sep_frame
  · simp only [herr, ↓reduceIte] at hpcb hresult
    rcases hresult with ⟨tag, htag, h19b, hcode⟩
    refine SepWP.done_sepPost (appendCore_return_error_pure s0 sb out tag
      (sb.readReg64 .x20).toNat (sb.readReg64 .x8).toNat hpcb hrunb
      hspbAligned h0b0 h19b
      (by simp) (by simp) hcsb hvb0)
      (F := tierCOwnedVec h data 8 8 (length + (appendUIntItems wire.length wire).values.length) capacity
          (payload ++ ((appendUIntItems wire.length wire).values.map wordLE).flatten) ∗
        appendRawVec vec data capacity (length + (appendUIntItems wire.length wire).values.length) ∗
        inputBytes p bytes ∗
        (cursor ↦₆₄ (p + BitVec.ofNat 64 (off + header.payloadLength))) ∗
        ((cursor + 8#64) ↦₆₄ BitVec.ofNat 64 (bytes.length - off - header.payloadLength)) ∗
        memRegion (s0.sp - 144#64) 32) ?_ ?_ ?_
    · simp only [appendPayloadPost, hspb0, hspm]
      rw [memRegion_split (s0.sp - 112#64) 8 40 (by decide), memRegion_split (s0.sp - 112#64 + 8#64) 16 24 (by decide)]
      simp only [hspb0, hinput]
      sep_frame
    · intro sf _ _ hf
      exact ⟨by rw [hf.1, hspb0]; bv_arith, hf.2.1,
        append_proc_trans hprocb0 hf.2.2⟩
    · skip
      apply Entails.sepExists_right tag
      apply Entails.pure_right (by
        change AppendReturnTag (appendUIntItems wire.length wire) tag
        simpa only [AppendReturnTag, herr, ↓reduceIte] using ⟨htag, hcode⟩)
      rw [memRegion_split_sub s0.sp 144 32 112,
        memRegion_split (out + 8#64) 8 8 (by decide), memRegion_eight (out + 8#64),
        memRegion_eight (out + 8#64 + 8#64)]
      simp only [sepExists_sepConj_left, sepExists_sepConj_right]
      apply Entails.sepExists_right (sb.readReg64 .x8)
      apply Entails.sepExists_right (sb.readReg64 .x20)
      simp only [hspb0, BitVec.ofNat_toNat, BitVec.setWidth_eq]
      dsimp only [wire]
      sep_entail

end CaseStudies.AlloyRlp.Proofs
