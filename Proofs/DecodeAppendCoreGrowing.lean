module

public import CaseStudies.AlloyRlp.Proofs.DecodeAppendGrowingBudget
public import CaseStudies.AlloyRlp.Proofs.DecodeAppendReturnPayload

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

theorem append_loop_scratch (sp : BitVec 64) :
    memRegion (sp - 1136#64) 1136 =
      stackFrameAt (sp - 112#64) mallocngStackBytes ∗
        memRegion (sp - 112#64) 48 ∗ memRegion (sp - 64#64) 64 := by
  have hs : stackFrameAt (sp - 112#64) mallocngStackBytes = memRegion (sp - 1136#64) 1024 := by
    rw [stackFrameAt_eq_memRegion (sp - 112#64) mallocngStackBytes (by decide)]
    congr 1
    change sp - 112#64 - 1024#64 = sp - 1136#64
    bv_arith
  rw [hs]
  change memRegion (sp - 1136#64) (1024 + (48 + 64)) = _
  rw [memRegion_split _ 1024 (48 + 64) (by decide)]
  have h1 : sp - 1136#64 + 1024#64 = sp - 112#64 := by bv_arith
  have h2 : sp - 112#64 + 48#64 = sp - 64#64 := by bv_arith
  rw [h1, memRegion_split _ 48 64 (by decide), h2]

def appendCoreGrowingPost [RlpTierCHeapPlaced] (h : HeapContext) (entry : State)
    (p cursor out vec data : BitVec 64) (capacity length : Nat) (payload bytes : List UInt8)
    (header : Header) (off : Nat) (b : MallocngBudget) (ivs : List (BitVec 64 × Nat)) (r : AppendResult) :=
  sepPostState (fun sf => sf.sp = entry.sp ∧ CalleeSavedPreserved entry sf ∧ MallocngProcPreserved entry sf)
    (fun sf => ∃∗ data' : BitVec 64, ∃∗ tag : Nat,
      ⌜AppendReturnTag r tag ∧ (length + r.values.length ≤ capacity → data' = data)⌝ ∗
      inputBytes p bytes ∗ (cursor ↦₆₄ (p + BitVec.ofNat 64 (off + header.payloadLength))) ∗
      ((cursor + 8#64) ↦₆₄ BitVec.ofNat 64 (bytes.length - off - header.payloadLength)) ∗
      (out ↦₆₄ BitVec.ofNat 64 tag) ∗ memRegion (out + 8#64) 16 ∗
      memRegion (entry.sp - 1248#64) 1248 ∗
      tierCOwnedVec h data' 8 8 (length + r.values.length)
        (appendCapacityAfter capacity length r.values.length) (payload ++ (r.values.map wordLE).flatten) ∗
      appendRawVec vec data' (appendCapacityAfter capacity length r.values.length) (length + r.values.length) ∗
      MallocngPostEnv h.iface h.γ
        (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (appendAllocatorHeapPlacement tchMpl)))
        h.tp h.brkStart (appendBudgetAfter capacity length b r.values.length) ivs entry sf)

/-- Every valid nonempty outer-list header, arbitrary growing payload and
actual success/error RET. The internal reachable-OOM witness is retained. -/
theorem appendCore_list_growing [RlpTierCHeapPlaced] (ctx : HeapContext)
    (hAlloc : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl → AllocatorContract VerifiedLibraries.Mallocng.Proofs.mallocngIface (appendAllocatorHeapPlacement mpl))
    (bound peakBound : Nat) (s0 : State) (bytes payload : List UInt8) (header : Header) (off : Nat)
    (p cursor out vec data : BitVec 64) (capacity length : Nat) (b : MallocngBudget)
    (ivs : List (BitVec 64 × Nat)) (ho : decodeHeader bytes = .ok (header, off))
    (hl : header.list = true) (hn : 0 < header.payloadLength)
    (hroom : length ≤ capacity) (hc : capacity ≤ bound) (ht : 2 * (length + header.payloadLength) + 4 ≤ bound)
    (hbound : bound < 2^59) (hmax : 8 * bound ≤ MallocngMaxAllocSize)
    (hpeak : b.peakCount ≤ peakBound) (hlive : b.liveCount + (if capacity = 0 then 2 else 1) ≤ peakBound)
    (hb : bytes.length < 2^64) (hptr : p.toNat + bytes.length ≤ 2^64)
    (hfloor : 1248 ≤ s0.sp.toNat) (hpc : s0.pc = tchPl0.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx0 : s0.readReg64 .x0 = out)
    (hx1 : s0.readReg64 .x1 = cursor) (hx2 : s0.readReg64 .x2 = vec)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded tchMpl s0.mem) :
    let h := {ctx with iface := VerifiedLibraries.Mallocng.Proofs.mallocngIface}
    SepWP (tchPC0.rebase tchPl0.base (fun _ => none)) (s0.readReg64 .lr) s0
      (inputBytes p bytes ∗ (cursor ↦₆₄ p) ∗
        ((cursor + 8#64) ↦₆₄ BitVec.ofNat 64 bytes.length) ∗ memRegion (s0.sp - 1248#64) 1248 ∗
        memRegion out 24 ∗ tierCOwnedVec h data 8 8 length capacity payload ∗ appendRawVec vec data capacity length ∗
        MallocngEnv h.iface h.γ
          (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (appendAllocatorHeapPlacement tchMpl)))
          h.tp h.brkStart b ivs s0)
      (appendCoreGrowingPost h s0 p cursor out vec data capacity length payload bytes header off b ivs
        (appendUIntItems ((bytes.drop off).take header.payloadLength).length
          ((bytes.drop off).take header.payloadLength)))
      (fun sf => ⌜AppendLoopOom tchMpl (8 * bound + MaxAlignedAllocAlign) peakBound s0 sf⌝) := by
  dsimp only
  let h := {ctx with iface := VerifiedLibraries.Mallocng.Proofs.mallocngIface}
  let wire := (bytes.drop off).take header.payloadLength
  let beforeBytes := bytes.take off
  let afterBytes := (bytes.drop off).drop header.payloadLength
  have hboundHeader := decodeHeader_bounds bytes header off ho
  have hwirelen : wire.length = header.payloadLength := by
    simp only [wire, List.length_take, List.length_drop]; omega
  have hbefore : beforeBytes.length = off := by simp only [beforeBytes, List.length_take]; omega
  have hsplit : bytes = beforeBytes ++ (wire ++ afterBytes) := by
    calc
      bytes = beforeBytes ++ bytes.drop off := (List.take_append_drop off bytes).symm
      _ = beforeBytes ++ (wire ++ afterBytes) :=
        congrArg (fun xs => beforeBytes ++ xs) (List.take_append_drop header.payloadLength (bytes.drop off)).symm
  have hinput : inputBytes p bytes = inputBytes p beforeBytes ∗
      inputBytes (p + BitVec.ofNat 64 off) wire ∗
      inputBytes (p + BitVec.ofNat 64 off + BitVec.ofNat 64 wire.length) afterBytes := by
    simp only [hsplit, inputBytes, List.map_append, pointsToBytesRO_append, List.length_map, hbefore]
  have hwirebound : wire.length < 2^64 := by omega
  have hwirepos : wire ≠ [] := by intro he; simp [he] at hwirelen; omega
  have hpadd : (p + BitVec.ofNat 64 off).toNat = p.toNat + off := by bv_arith
  have hwireptr : (p + BitVec.ofNat 64 off).toNat + wire.length ≤ 2^64 := by rw [hpadd]; omega
  wp_conv_pre => rw [memRegion_split_sub s0.sp 1248 1136 112]
  apply MultiPlacedLib.seq_codeLoaded (mid := tchPl0.base + 340#64) hcl
  have hp := heapVecU8_sepPost_with_steps (append_segment_preserved appendCore0_noHooks rfl
    (appendCore_list_enter_pure s0 bytes header off p cursor out vec ho hl hn hb hpc hrun hsp hx0 hx1 hx2))
  refine SepWP.bind_sepPost (SepWP.mono hp (fun _ _ _ _ hp => hp) (by wp_close_oom_default))
    (F := memRegion (s0.sp - 1248#64) 1136 ∗ memRegion out 24 ∗
      tierCOwnedVec h data 8 8 length capacity payload ∗ appendRawVec vec data capacity length ∗
      MallocngEnv h.iface h.γ
        (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (appendAllocatorHeapPlacement tchMpl)))
        h.tp h.brkStart b ivs s0) (by sep_frame) ?_
  intro sm hpcm hrunm hm
  rcases hm with ⟨hsteps, hnsp, hspm, hfpm, h0m, h1m, h2m, h8m, h19m, h21m,
    h24m, h25m, h26m, h27m, h28m, hvm, hprocm⟩
  apply SepWP.done hpcm hrunm
  intro hclm
  have hspmAligned : sm.spAligned = true := by
    unfold State.spAligned at *
    rw [hspm]
    bv_bits
  have hfloorM : 32 ≤ sm.sp.toNat := by rw [hspm]; bv_arith
  have hloop := appendCore_payload_growing ctx hAlloc bound peakBound wire.length sm
    (p + BitVec.ofNat 64 off) vec data capacity length payload wire b ivs hwirepos (Nat.le_refl _)
    hroom hc (by omega) hbound hmax hpeak hlive hwirebound hwireptr hfloorM hpcm hrunm
    hspmAligned h2m h21m (by simpa only [hwirelen] using h8m) h19m hclm
  apply MultiPlacedLib.seq_codeLoaded
    (mid := tchPl0.base + (if (appendUIntItems wire.length wire).error = 0 then 708#64 else 756#64)) hclm
  refine SepWP.weaken_pre ?_ (heapVecU8_seq_frame
    (F := inputBytes p beforeBytes ∗
      inputBytes (p + BitVec.ofNat 64 off + BitVec.ofNat 64 wire.length) afterBytes ∗
      (cursor ↦₆₄ (p + BitVec.ofNat 64 (off + header.payloadLength))) ∗
      ((cursor + 8#64) ↦₆₄ BitVec.ofNat 64 (bytes.length - off - header.payloadLength)) ∗
      memRegion (s0.sp - 112#64) 8 ∗ appendCoreSaved (s0.sp - 112#64) s0 ∗ memRegion out 24)
    (SepWP.mono hloop (fun _ _ _ _ hp => hp) ?_) ?_)
  · unfold appendGrowingMemory appendStepMemory
    rw [← heapVecU8_env_prefix h.iface h.γ _ h.tp h.brkStart b ivs s0 sm hprocm hnsp.2.2.1]
    have hscratch : memRegion (s0.sp - 1248#64) 1136 = memRegion (sm.sp - 1136#64) 1136 := by rw [hspm]; congr 1; bv_arith
    rw [hscratch, append_loop_scratch, hspm]
    simp only [hwirelen, hinput]
    sep_entail
  · intro sf Q hs hoom
    simp only [satisfies_pure_sepConj] at hoom ⊢
    exact ⟨appendLoopOom_prefix hsteps hoom.1, hoom.2⟩
  · intro sb Q hpcb hrunb hbody
    rcases hbody with ⟨hstable, hresult, data', hretain, hQ⟩
    apply SepWP.done hpcb hrunb
    intro hclb
    rcases hstable with ⟨hspb, h0b, h24b, h25b, h26b, h27b, h28b, hvb, hprocb⟩
    have hspb0 : sb.sp = s0.sp - 112#64 := hspb.trans hspm
    have hspbAligned : sb.spAligned = true := by simpa only [State.spAligned, hspb] using hspmAligned
    have h0b0 : sb.readReg64 .x0 = out := h0b.trans h0m
    have hcsb : ∀ reg ∈ ([.x24, .x25, .x26, .x27, .x28] : List Reg),
        sb.readReg64 reg = s0.readReg64 reg := by
      intro reg hreg
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hreg
      rcases hreg with rfl | rfl | rfl | rfl | rfl
      · exact h24b.trans h24m
      · exact h25b.trans h25m
      · exact h26b.trans h26m
      · exact h27b.trans h27m
      · exact h28b.trans h28m
    have hret := append_segment_preserved appendCore0_noHooks rfl
      (appendCore_return_payload_pure s0 sb out (appendUIntItems wire.length wire) hpcb hrunb hspbAligned
        h0b0 hresult hcsb (hvb.trans hvm))
    refine SepWP.mono (SepWP.weaken_pre ?_ (SepWP.frame_sepPost hret
      (F := tierCOwnedVec h data' 8 8 (length + (appendUIntItems wire.length wire).values.length)
          (appendCapacityAfter capacity length (appendUIntItems wire.length wire).values.length)
          (payload ++ ((appendUIntItems wire.length wire).values.map wordLE).flatten) ∗
        appendRawVec vec data' (appendCapacityAfter capacity length (appendUIntItems wire.length wire).values.length)
          (length + (appendUIntItems wire.length wire).values.length) ∗ inputBytes p bytes ∗
        (cursor ↦₆₄ (p + BitVec.ofNat 64 (off + header.payloadLength))) ∗
        ((cursor + 8#64) ↦₆₄ BitVec.ofNat 64 (bytes.length - off - header.payloadLength)) ∗
        memRegion (sm.sp - 64#64) 64 ∗ memRegion (sm.sp - 112#64) 48 ∗
        MallocngPostEnv h.iface h.γ
          (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (appendAllocatorHeapPlacement tchMpl)))
          h.tp h.brkStart (appendBudgetAfter capacity length b (appendUIntItems wire.length wire).values.length)
          ivs sm sb ∗ stackFrameAt (sm.sp - 112#64) mallocngStackBytes))) ?_ (by wp_close_oom_default)
    · apply Entails.trans (sepConj_mono_left hQ)
      unfold appendGrowingResult
      simp only [hspb0, hspm]
      rw [memRegion_split (s0.sp - 112#64) 8 40 (by decide),
        memRegion_split (s0.sp - 112#64 + 8#64) 16 24 (by decide)]
      rw [hinput]
      sep_entail
    · intro sf Qf hpcf hrunf hf
      rcases hf with ⟨⟨hnt, hspf, hcsf, hprocf⟩, hQf⟩
      refine ⟨⟨by rw [hspf, hspb0]; bv_arith, hcsf, append_proc_trans hprocm (append_proc_trans hprocb hprocf)⟩, ?_⟩
      have he := heapVecU8_postEnv_resume h.iface h.γ
        (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (appendAllocatorHeapPlacement tchMpl)))
        h.tp h.brkStart (appendBudgetAfter capacity length b (appendUIntItems wire.length wire).values.length)
        ivs sm sb sf hprocf hnt.2.2.1 hnt.2.1
      rw [heapVecU8_postEnv_prefix h.iface h.γ _ h.tp h.brkStart
        (appendBudgetAfter capacity length b (appendUIntItems wire.length wire).values.length)
        ivs s0 sm sf hnsp.2.1] at he
      apply Entails.trans hQf
      rw [sepExists_sepConj_left]
      apply Entails.sepExists_elim
      intro tag
      rw [sepConj_assoc]
      apply Entails.pure_left
      intro htag
      apply Entails.sepExists_right data'
      apply Entails.sepExists_right tag
      apply Entails.pure_right ⟨htag, hretain⟩
      let G := inputBytes p bytes ∗
        (cursor ↦₆₄ (p + BitVec.ofNat 64 (off + header.payloadLength))) ∗
        ((cursor + 8#64) ↦₆₄ BitVec.ofNat 64 (bytes.length - off - header.payloadLength)) ∗
        (out ↦₆₄ BitVec.ofNat 64 tag) ∗ memRegion (out + 8#64) 16 ∗
        memRegion (s0.sp - 1248#64) 1248 ∗
        tierCOwnedVec h data' 8 8 (length + (appendUIntItems wire.length wire).values.length)
          (appendCapacityAfter capacity length (appendUIntItems wire.length wire).values.length)
          (payload ++ ((appendUIntItems wire.length wire).values.map wordLE).flatten) ∗
        appendRawVec vec data' (appendCapacityAfter capacity length (appendUIntItems wire.length wire).values.length)
          (length + (appendUIntItems wire.length wire).values.length)
      apply Entails.trans (Q := MallocngPostEnv h.iface h.γ
        (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (appendAllocatorHeapPlacement tchMpl)))
        h.tp h.brkStart (appendBudgetAfter capacity length b (appendUIntItems wire.length wire).values.length)
        ivs sm sb ∗ G) ?_
        (Entails.trans (sepConj_mono_left he) (by dsimp only [G, wire]; sep_entail))
      dsimp only [G]
      rw [memRegion_split_sub s0.sp 1248 1136 112]
      have hscratch : memRegion (s0.sp - 1248#64) 1136 = memRegion (sm.sp - 1136#64) 1136 := by rw [hspm]; congr 1; bv_arith
      rw [hscratch, append_loop_scratch, hspb0]
      sep_entail

end CaseStudies.AlloyRlp.Proofs
