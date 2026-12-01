module

public import CaseStudies.AlloyRlp.Proofs.DecodeAppendNoOrphanCore
public import CaseStudies.AlloyRlp.Proofs.DecodeAppendWrapperGrowing
import all CaseStudies.AlloyRlp.Proofs.DecodeAppendRestrictedRecheck

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib ProofLib.StdStartup VerifiedLibraries.Mallocng
arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

theorem appendNoOrphanWrapper_noHooks [RlpTierCHeapPlaced] (pc : BitVec 64) :
    ((tchPC11.rebase tchPl11.base (fun _ => none)).withSvc allocMallocng).externAt? pc = none := by
  rw [Program.withSvc_externAt?]
  exact appendWrapper11_noHooks pc

/-- The real C wrapper with exact failed-call budget recurrence retained. -/
theorem appendWrapper_list_noOrphan [RlpTierCHeapPlaced] (ctx : HeapContext)
    (hAlloc : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl → appendProvedAllocator VerifiedLibraries.Mallocng.Proofs.mallocngIface (appendAllocatorHeapPlacement mpl))
    (bound peakBound : Nat) (s0 : State) (bytes payload : List UInt8) (header : Header) (off : Nat)
    (p out data oldConsumed oldError : BitVec 64) (capacity length : Nat) (b : MallocngBudget)
    (ivs : List (BitVec 64 × Nat)) (ho : decodeHeader bytes = .ok (header, off))
    (hl : header.list = true) (hn : 0 < header.payloadLength)
    (hroom : length ≤ capacity) (hc : capacity ≤ bound) (ht : 2 * (length + header.payloadLength) + 4 ≤ bound)
    (hbound : bound < 2^59) (hmax : 8 * bound ≤ MallocngMaxAllocSize)
    (hpeak : b.peakCount ≤ peakBound) (hlive : b.liveCount + (if capacity = 0 then 2 else 1) ≤ peakBound)
    (hb : bytes.length < 2^64) (hptr : p.toNat + bytes.length ≤ 2^64)
    (hfloor : 1344 ≤ s0.sp.toNat) (hpc : s0.pc = tchPl11.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx0 : s0.readReg64 .x0 = p)
    (hx1 : s0.readReg64 .x1 = BitVec.ofNat 64 bytes.length) (hx2 : s0.readReg64 .x2 = out)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded tchMpl s0.mem) :
    let h := {ctx with iface := VerifiedLibraries.Mallocng.Proofs.mallocngIface}
    SepWP ((tchPC11.rebase tchPl11.base (fun _ => none)).withSvc allocMallocng) (s0.readReg64 .lr) s0
      (inputBytes p bytes ∗
        (out ↦₆₄ data) ∗ ((out + 8#64) ↦₆₄ BitVec.ofNat 64 length) ∗
        ((out + 16#64) ↦₆₄ BitVec.ofNat 64 capacity) ∗
        ((out + 24#64) ↦₆₄ oldConsumed) ∗ ((out + 32#64) ↦₆₄ oldError) ∗
        memRegion (s0.sp - 1344#64) 1344 ∗
        pointsToBytesRO (tchMpl.ρ appendErrorTableSym) alloyRlpTierCHeapPlacedData0 ∗
        tierCOwnedVec h data 8 8 length capacity payload ∗
        MallocngEnv h.iface h.γ
          (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (appendAllocatorHeapPlacement tchMpl)))
          h.tp h.brkStart b ivs s0)
      (appendWrapperGrowingPost h s0 p out data capacity length (off + header.payloadLength) payload bytes b ivs
        (appendUIntItems ((bytes.drop off).take header.payloadLength).length
          ((bytes.drop off).take header.payloadLength)))
      (fun sf => ⌜AppendNoOrphanLoopOom tchMpl (8 * bound + MaxAlignedAllocAlign) peakBound
        capacity length b ivs (off + header.payloadLength) s0 sf⌝) := by
  dsimp only
  let h := {ctx with iface := VerifiedLibraries.Mallocng.Proofs.mallocngIface}
  let r := appendUIntItems ((bytes.drop off).take header.payloadLength).length
    ((bytes.drop off).take header.payloadLength)
  have hbh := decodeHeader_bounds bytes header off ho
  wp_conv_pre => rw [memRegion_split_sub s0.sp 1344 1248 96]
  apply MultiPlacedLib.seq_codeLoaded (mid := tchPl0.base) hcl
  have hp := heapVecU8_sepPost_with_steps (AppendRestrictedRechecked.CaseStudies.AlloyRlp.Proofs.append_segment_preserved appendNoOrphanWrapper_noHooks rfl
    (appendWrapper_enter_full_pure s0 p out data oldConsumed oldError capacity length bytes.length
      hpc hrun hsp hx0 hx1 hx2))
  refine SepWP.bind_sepPost (SepWP.mono hp (fun _ _ _ _ hp => hp) (by wp_close_oom_default))
    (F := inputBytes p bytes ∗ memRegion (s0.sp - 1344#64) 1248 ∗
      pointsToBytesRO (tchMpl.ρ appendErrorTableSym) alloyRlpTierCHeapPlacedData0 ∗
      tierCOwnedVec h data 8 8 length capacity payload ∗
      MallocngEnv h.iface h.γ
        (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (appendAllocatorHeapPlacement tchMpl)))
        h.tp h.brkStart b ivs s0) (by sep_frame) ?_
  intro sm hpcm hrunm hm
  rcases hm with ⟨hsteps, hnsp, hspm, hfpm, h0m, h1m, h2m, h19m, h20m, hlrm,
    h21m, h22m, h23m, h24m, h25m, h26m, h27m, h28m, hvm, hprocm⟩
  apply SepWP.done hpcm hrunm
  intro hclm
  have hspmAligned : sm.spAligned = true := by unfold State.spAligned at *; rw [hspm]; bv_bits
  have hfloorM : 1248 ≤ sm.sp.toNat := by rw [hspm]; bv_arith
  have hcore := appendCore_list_noOrphan ctx hAlloc bound peakBound sm bytes payload header off
    p (s0.sp - 72#64) (s0.sp - 56#64) (s0.sp - 96#64) data capacity length b ivs ho hl hn
    hroom hc ht hbound hmax hpeak hlive hb hptr hfloorM hpcm hrunm hspmAligned h0m h1m h2m hclm
  rw [hlrm] at hcore
  have hcore' := SepWP.of_sameHooks (P := (tchPC11.rebase tchPl11.base (fun _ => none)).withSvc allocMallocng)
    (Q := (tchPC0.rebase tchPl0.base (fun _ => none)).withSvc allocMallocng)
    (by intro pc; rw [appendNoOrphanCore_noHooks, appendNoOrphanWrapper_noHooks])
    rfl ((hclm 0 (by decide)).of_base_code rfl rfl) hcore
  apply MultiPlacedLib.seq_codeLoaded (mid := tchPl11.base + 60#64) hclm
  refine SepWP.weaken_pre ?_ (heapVecU8_seq_frame
    (F := (out ↦₆₄ data) ∗ ((out + 8#64) ↦₆₄ BitVec.ofNat 64 length) ∗
      ((out + 16#64) ↦₆₄ BitVec.ofNat 64 capacity) ∗ ((out + 24#64) ↦₆₄ oldConsumed) ∗
      ((out + 32#64) ↦₆₄ oldError) ∗ appendWrapperSaved (s0.sp - 96#64) s0 ∗
      pointsToBytesRO (tchMpl.ρ appendErrorTableSym) alloyRlpTierCHeapPlacedData0)
    (SepWP.mono hcore' (fun _ _ _ _ hp => hp) ?_) ?_)
  · rw [← heapVecU8_env_prefix h.iface h.γ _ h.tp h.brkStart b ivs s0 sm hprocm hnsp.2.2.1]
    have hs : sm.sp - 1248#64 = s0.sp - 1344#64 := by rw [hspm]; bv_arith
    simp only [hs]
    sep_entail
  · intro sf Q hs hoom
    simp only [satisfies_pure_sepConj] at hoom ⊢
    exact ⟨appendNoOrphanLoopOom_prefix appendNoOrphanWrapper_noHooks rfl hsteps
      (heap_noOrphan_of_perm ivs hnsp.2.1) (Nat.le_refl _) hoom.1, hoom.2⟩
  · intro sb Q hpcb hrunb hbody
    rcases hbody with ⟨⟨hspb, hcsb, hprocb⟩, hQ⟩
    apply SepWP.done hpcb hrunb
    intro hclb
    apply SepWP.weaken_pre (sepConj_mono_left hQ)
    wp_conv_pre => simp only [sepExists_sepConj_left, sepConj_assoc]
    apply SepWP.exists_elim
    intro data'
    apply SepWP.exists_elim
    intro tag
    apply SepWP.pure_elim
    intro htag
    have hspb0 : sb.sp = s0.sp - 96#64 := hspb.trans hspm
    have hspbAligned : sb.spAligned = true := by simpa only [State.spAligned, hspb] using hspmAligned
    have hfpb : sb.readReg64 .fp = sb.sp + 64#64 := by rw [hcsb.readReg64_fp, hfpm, hspb0]; bv_arith
    have h19b : sb.readReg64 .x19 = out := hcsb.readReg64_x19.trans h19m
    have h20b : sb.readReg64 .x20 = BitVec.ofNat 64 bytes.length := hcsb.readReg64_x20.trans h20m
    have hcs : ∀ reg ∈ ([.x21, .x22, .x23, .x24, .x25, .x26, .x27, .x28] : List Reg),
        sb.readReg64 reg = s0.readReg64 reg := by
      intro reg hreg
      simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hreg
      rcases hreg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hcsb.readReg64_x21.trans h21m
      · exact hcsb.readReg64_x22.trans h22m
      · exact hcsb.readReg64_x23.trans h23m
      · exact hcsb.readReg64_x24.trans h24m
      · exact hcsb.readReg64_x25.trans h25m
      · exact hcsb.readReg64_x26.trans h26m
      · exact hcsb.readReg64_x27.trans h27m
      · exact hcsb.readReg64_x28.trans h28m
    have ht := AppendRestrictedRechecked.CaseStudies.AlloyRlp.Proofs.append_segment_preserved appendNoOrphanWrapper_noHooks rfl
      (appendWrapper_payload_tail_pure s0 sb out data' (appendCapacityAfter capacity length r.values.length)
        (length + r.values.length) bytes.length (bytes.length - off - header.payloadLength) tag r
        (by omega) hb htag.1 hpcb hrunb hspbAligned hfpb h19b h20b hcs (hcsb.vregs.trans hvm))
    let G := inputBytes p bytes ∗
      tierCOwnedVec h data' 8 8 (length + r.values.length) (appendCapacityAfter capacity length r.values.length)
        (payload ++ (r.values.map wordLE).flatten) ∗ memRegion (sm.sp - 1248#64) 1248 ∗
      MallocngPostEnv h.iface h.γ
        (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (appendAllocatorHeapPlacement tchMpl)))
        h.tp h.brkStart (appendBudgetAfter capacity length b r.values.length) ivs sm sb
    refine SepWP.mono (SepWP.weaken_pre ?_ (SepWP.frame_sepPost ht (F := G))) ?_ (by wp_close_oom_default)
    · let T := appendRawVec sb.sp data' (appendCapacityAfter capacity length r.values.length)
        (length + r.values.length) ∗ memRegion (sb.sp + 24#64) 8 ∗
        ((sb.sp + 32#64) ↦₆₄ BitVec.ofNat 64 (bytes.length - off - header.payloadLength)) ∗
        ((sb.sp + 40#64) ↦₆₄ BitVec.ofNat 64 tag) ∗ memRegion (sb.sp + 48#64) 16 ∗
        appendWrapperSaved sb.sp s0 ∗ pointsToBytesRO (tchMpl.ρ appendErrorTableSym) alloyRlpTierCHeapPlacedData0 ∗ G
      apply Entails.trans (Q := ((out ↦₆₄ data) ∗ ((out + 8#64) ↦₆₄ BitVec.ofNat 64 length) ∗
        ((out + 16#64) ↦₆₄ BitVec.ofNat 64 capacity) ∗ ((out + 24#64) ↦₆₄ oldConsumed) ∗
        ((out + 32#64) ↦₆₄ oldError)) ∗ T) ?_
        (Entails.trans (sepConj_mono_left (appendWrapper_record_forget out data oldConsumed oldError capacity length))
          (by dsimp only [T]; sep_entail))
      dsimp only [T, G, r]
      rw [memRegion_eight (sb.sp + 24#64)]
      simp only [sepExists_sepConj_left, sepExists_sepConj_right]
      apply Entails.sepExists_right (p + BitVec.ofNat 64 (off + header.payloadLength))
      simp only [hspb0]
      sep_entail
    · intro sf Qf hpcf hrunf hf
      rcases hf with ⟨⟨hnt, h0f, hspf, hcsf, hprocf⟩, hQf⟩
      refine ⟨⟨h0f, by rw [hspf, hspb0]; bv_arith, hcsf,
        append_proc_trans hprocm (append_proc_trans hprocb hprocf)⟩, ?_⟩
      have he := heapVecU8_postEnv_resume h.iface h.γ
        (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (appendAllocatorHeapPlacement tchMpl)))
        h.tp h.brkStart (appendBudgetAfter capacity length b r.values.length) ivs sm sb sf hprocf hnt.2.2.1 hnt.2.1
      rw [heapVecU8_postEnv_prefix h.iface h.γ _ h.tp h.brkStart
        (appendBudgetAfter capacity length b r.values.length) ivs s0 sm sf hnsp.2.1] at he
      apply Entails.trans hQf
      apply Entails.sepExists_right data'
      apply Entails.pure_right htag.2
      dsimp only [G]
      have hcons : bytes.length - (bytes.length - off - header.payloadLength) = off + header.payloadLength := by omega
      rw [hcons]
      let V := inputBytes p bytes ∗
        (out ↦₆₄ data') ∗ ((out + 8#64) ↦₆₄ BitVec.ofNat 64 (length + r.values.length)) ∗
        ((out + 16#64) ↦₆₄ BitVec.ofNat 64 (appendCapacityAfter capacity length r.values.length)) ∗
        ((out + 24#64) ↦₆₄ BitVec.ofNat 64 (if r.error = 0 then off + header.payloadLength else 0)) ∗
        ((out + 32#64) ↦₆₄ BitVec.ofNat 64 r.error) ∗ memRegion (s0.sp - 1344#64) 1344 ∗
        pointsToBytesRO (tchMpl.ρ appendErrorTableSym) alloyRlpTierCHeapPlacedData0 ∗
        tierCOwnedVec h data' 8 8 (length + r.values.length) (appendCapacityAfter capacity length r.values.length)
          (payload ++ (r.values.map wordLE).flatten)
      apply Entails.trans (Q := MallocngPostEnv h.iface h.γ
        (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (appendAllocatorHeapPlacement tchMpl)))
        h.tp h.brkStart (appendBudgetAfter capacity length b r.values.length) ivs sm sb ∗ V) ?_
        (Entails.trans (sepConj_mono_left he) (by dsimp only [V, r]; sep_entail))
      dsimp only [V]
      rw [memRegion_split_sub s0.sp 1344 1248 96]
      have hs : sm.sp - 1248#64 = s0.sp - 1344#64 := by rw [hspm]; bv_arith
      simp only [hspb0, hs]
      sep_entail

end CaseStudies.AlloyRlp.Proofs
