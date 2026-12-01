module

public import CaseStudies.AlloyRlp.Proofs.NestedChildHeaderPure
public import CaseStudies.AlloyRlp.Proofs.NestedChildFundedError
public import CaseStudies.AlloyRlp.Proofs.HeapVecU8FirstContract

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Every malformed scalar payload under any valid nonempty child-list
header runs from the actual Rust entry through all accepted scalars, real
growth, error construction, stock free and RET. Exact prefix history and
no-orphan ownership survive; every allocation is directly funded. -/
theorem nestedChild_header_error_funded [RlpTierCHeapPlaced]
    (hAlloc : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl → AllocatorContract mallocngIface (tierCAllocatorPlacement mpl))
    (h : HeapContext) (n limit : Nat) (sInit : State) (γ : GhostName)
    (s0 : State) (bytes : List UInt8) (header : Header) (off : Nat)
    (p out slice tp brkStart : BitVec 64) (b : MallocngBudget) (ivs : List (BitVec 64 × Nat))
    (ho : decodeHeader bytes = .ok (header, off)) (hl : header.list = true)
    (e : DecodeError) (hcount : header.payloadLength ≤ limit)
    (hi : decodeUIntItems 1 ((bytes.drop off).take header.payloadLength).length
      ((bytes.drop off).take header.payloadLength) = .error e)
    (hb : bytes.length < 2^64) (hfit : p.toNat + bytes.length ≤ 2^64)
    (hpc : s0.pc = nestedChildPl10.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx0 : s0.readReg64 .x0 = out)
    (hx1 : s0.readReg64 .x1 = slice)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem)
    (hResources : TierCNestedDecodeResourcesFit h n sInit) (hlimit : limit ≤ n)
    (hbaseCount : heapPeakCount { h with budget := b } ≤ tierCPeakCount h n)
    (hbaseCost : heapPeakCost { h with budget := b } limit ≤ tierCPeakCost h n)
    (hconserve : physPlusRw s0 = physPlusRw sInit)
    (hcover : HeapRwCover sInit.mem s0.mem ivs)
    (hmapped : ∀ a, (s0.mem.perm a).mapped = true → MallocngInIntervals (h.staticIvs ++ ivs) a) :
    let A := mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
    SepWP (nestedChildPC10.rebase nestedChildPl10.base (fun _ => none)) (s0.readReg64 .lr) s0
      (inputBytes p bytes ∗ memRegion (s0.sp - 224#64) 224 ∗ memRegion out 32 ∗
        (slice ↦₆₄ p) ∗ ((slice + 8#64) ↦₆₄ BitVec.ofNat 64 bytes.length) ∗
        MallocngEnv mallocngIface γ A tp brkStart b ivs s0 ∗
        stackFrameAt (s0.sp - 224#64) mallocngStackBytes)
      (fun sf Q => sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧ MallocngProcPreserved s0 sf ∧
        ∃ values bad : List UInt8, ∃ index : Nat,
          (bytes.drop off).take header.payloadLength = heapU8WireList values ++ bad ∧
          bad ≠ [] ∧ decodeUInt 1 bad = .error e ∧ index < 10 ∧ heapU8ErrorCode index = e.code ∧
          (Q ⊢ inputBytes p bytes ∗ memRegion (s0.sp - 224#64) 224 ∗
            nestedChildErr out (BitVec.ofNat 64 index) ∗
            (slice ↦₆₄ (p + BitVec.ofNat 64 (off + header.payloadLength))) ∗
            ((slice + 8#64) ↦₆₄ BitVec.ofNat 64 (bytes.length - off - header.payloadLength)) ∗
            MallocngPostEnv mallocngIface γ A tp brkStart (nestedChildErrorBudget values b) ivs s0 sf ∗
            stackFrameAt (s0.sp - 224#64) mallocngStackBytes))
      := by
  dsimp only
  let pay := (bytes.drop off).take header.payloadLength
  have hnonempty : 0 < header.payloadLength := by
    by_cases hz : header.payloadLength = 0
    · simp [hz, decodeUIntItems] at hi
    · omega
  have hbound := heapU8ListHeaderShape_bounds
    (heapU8ListHeaderShape_of_decode bytes header off ho hl hnonempty)
  have hpaylen : pay.length = header.payloadLength := by
    simp only [pay, List.length_take, List.length_drop]
    omega
  let preBytes := bytes.take off
  let suffix := (bytes.drop off).drop header.payloadLength
  have hprefix : preBytes.length = off := by simp only [preBytes, List.length_take]; omega
  have hsplit : bytes = preBytes ++ (pay ++ suffix) := by
    calc
      bytes = preBytes ++ bytes.drop off := (List.take_append_drop off bytes).symm
      _ = _ := congrArg (fun xs => preBytes ++ xs)
        (List.take_append_drop header.payloadLength (bytes.drop off)).symm
  have hinput : inputBytes p bytes = inputBytes p preBytes ∗
      inputBytes (p + BitVec.ofNat 64 off) pay ∗
      inputBytes (p + BitVec.ofNat 64 off + BitVec.ofNat 64 pay.length) suffix := by
    simp only [hsplit, inputBytes, List.map_append, pointsToBytesRO_append, List.length_map, hprefix]
  have hpaybound : pay.length < 2^64 := by omega
  have hadd : (p + BitVec.ofNat 64 off).toNat = p.toNat + off := by bv_arith
  have hpayfit : (p + BitVec.ofNat 64 off).toNat + pay.length ≤ 2^64 := by rw [hadd]; omega
  have he := SepWP.lift_noSyscalls
    (prog := nestedChildPC10.rebase nestedChildPl10.base (fun _ => none))
    (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _)
    (pure_nestedChild_list_enter s0 bytes header off p out slice ho hl hnonempty hb
      hpc hrun hsp hx0 hx1)
  have he' : SepWP _ _ _ _
      (sepPost (fun sm => Steps (nestedChildPC10.rebase nestedChildPl10.base (fun _ => none)) s0 sm ∧
        ProofLib.NonSyscallPreserved s0 sm ∧ nestedChildEntryRegs s0 sm out slice header.payloadLength)
        (inputBytes p bytes ∗
          (slice ↦₆₄ (p + BitVec.ofNat 64 (off + header.payloadLength))) ∗
          ((slice + 8#64) ↦₆₄ BitVec.ofNat 64 (bytes.length - off - header.payloadLength)) ∗
          heapU8LoopLocals (s0.sp - 128#64) (p + BitVec.ofNat 64 off) 1#64 0 0 header.payloadLength ∗
          memRegion (s0.sp - 88#64) 40 ∗ nestedChildSaved (s0.sp - 128#64) s0)) :=
    SepWP.mono (heapVecU8_with_steps he)
      (fun _ _ _ _ ht => ⟨⟨ht.1, ht.2.1, ht.2.2.1⟩, ht.2.2.2⟩)
  apply MultiPlacedLib.seq_codeLoaded (mid := nestedChildPl10.base + 400#64) hcl
  refine SepWP.bind_sepPost (SepWP.mono he' (fun _ _ _ _ hp => hp))
    (F := memRegion (s0.sp - 224#64) 96 ∗ memRegion out 32 ∗
      MallocngEnv mallocngIface γ (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement
        (tierCAllocatorPlacement nestedMpl))) tp brkStart b ivs s0 ∗
      stackFrameAt (s0.sp - 224#64) mallocngStackBytes) ?_ ?_
  · rw [memRegion_split_sub s0.sp 224 96 128]
    sep_entail
  · intro sm hpcm hrunm hm
    rcases hm with ⟨hsteps, hvm, hspm, hfpm, h0m, h1m, h8m, h19m, h22m, h21m,
      h23m, h24m, h25m, h26m, h27m, h28m, hvecm, hprocm⟩
    apply SepWP.done hpcm hrunm
    intro hclm
    have hspal : sm.spAligned = true := by
      unfold State.spAligned at *
      rw [hspm]
      bv_arith
    have hg := nestedChild_growing_error_funded hAlloc h n limit sInit γ s0 sm pay
      (p + BitVec.ofNat 64 off) out tp brkStart b ivs e hi (by rw [hpaylen]; exact hcount)
      hpaybound hpayfit hpcm hrunm hspal (by rw [hfpm, hspm]; bv_arith)
      (by simpa only [hpaylen] using h8m) h22m h19m h0m h21m
      h23m h24m h25m h26m h27m h28m hvecm hclm hResources hlimit hbaseCount hbaseCost
      (by unfold physPlusRw; rw [hvm.2.2.2.2.1, rwBytes_congr (congrFun hvm.2.1)]; exact hconserve)
      (heapRwCover_of_perm _ _ _ ivs hcover (congrFun hvm.2.1))
      (by simpa only [hvm.2.1] using hmapped)
    dsimp only at hg
    let frame := inputBytes p preBytes ∗
      inputBytes (p + BitVec.ofNat 64 off + BitVec.ofNat 64 pay.length) suffix ∗
      (slice ↦₆₄ (p + BitVec.ofNat 64 (off + header.payloadLength))) ∗
      ((slice + 8#64) ↦₆₄ BitVec.ofNat 64 (bytes.length - off - header.payloadLength))
    refine SepWP.weaken_pre ?_ (heapVecU8_seq_frame (F := frame)
      hg ?_)
    · rw [hinput, ← heapVecU8_env_prefix mallocngIface γ _ tp brkStart b ivs s0 sm hprocm hvm.2.2.1]
      unfold nestedChildLoopMemoryTight
      simp only [↓reduceIte, emp_sepConj, List.length_nil]
      rw [hspm]
      have h64 : s0.sp - 128#64 - 64#64 = s0.sp - 192#64 := by bv_arith
      have h96 : s0.sp - 128#64 - 96#64 = s0.sp - 224#64 := by bv_arith
      have h40 : s0.sp - 128#64 + 40#64 = s0.sp - 88#64 := by bv_arith
      rw [h64, h96, h40, memRegion_split (s0.sp - 224#64) 32 64 (by decide),
        show s0.sp - 224#64 + 32#64 = s0.sp - 192#64 by bv_arith]
      simp only [frame, hpaylen, inputBytes]
      sep_entail
    · intro sf R hpcf hrunf hf
      apply SepWP.done hpcf hrunf
      rcases hf with ⟨hspf, hcsf, hprocf, values, bad, index, hpay, hbad, herr, hi, hcode, hR⟩
      have hproc : MallocngProcPreserved s0 sf := by
        unfold MallocngProcPreserved at *
        simp_all
      refine ⟨by rw [hspm] at hspf; simpa only [BitVec.sub_add_cancel] using hspf,
        hcsf, hproc, values, bad, index, hpay, hbad, herr, hi, hcode, ?_⟩
      apply Entails.trans (sepConj_mono_left hR)
      rw [hspm, heapVecU8_postEnv_prefix mallocngIface γ _ tp brkStart
        (nestedChildErrorBudget values b) ivs s0 sm sf hvm.2.1]
      rw [hinput, memRegion_split_sub s0.sp 224 96 128,
        memRegion_split (s0.sp - 224#64) 32 64 (by decide),
        show s0.sp - 224#64 + 32#64 = s0.sp - 192#64 by bv_arith]
      have h64 : s0.sp - 128#64 - 64#64 = s0.sp - 192#64 := by bv_arith
      have h96 : s0.sp - 128#64 - 96#64 = s0.sp - 224#64 := by bv_arith
      rw [← heapU8_growth_scratch (s0.sp - 128#64)]
      simp only [frame, h64, h96, inputBytes]
      sep_entail

end CaseStudies.AlloyRlp.Proofs
