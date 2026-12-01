module

public import CaseStudies.AlloyRlp.Proofs.NestedChildHeaderPure
public import CaseStudies.AlloyRlp.Proofs.NestedChildGrowingReturn
public import CaseStudies.AlloyRlp.Proofs.HeapVecU8FirstContract

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Complete successful nonempty child from its real Rust entry through all
headers, scalar items, actual first/repeated growth and RET. The internal OOM
witness remains reachable machine execution, with no new reviewed outcome. -/
theorem nestedChild_header_growing_success [RlpTierCHeapPlaced] {J : MallocngIface}
    (hAlloc : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl → AllocatorContract J (tierCAllocatorPlacement mpl)) (γ : GhostName)
    (n : Nat) (hn : n < 2^59) (hmax : heapMaxRequest n ≤ MallocngMaxAllocSize)
    (s0 : State) (bytes values : List UInt8) (header : Header) (off : Nat)
    (p out slice tp brkStart : BitVec 64) (b : MallocngBudget) (ivs : List (BitVec 64 × Nat))
    (ho : decodeHeader bytes = .ok (header, off)) (hl : header.list = true)
    (hvalues : values ≠ []) (hcount : values.length ≤ n)
    (hi : decodeUIntItems 1 ((bytes.drop off).take header.payloadLength).length
      ((bytes.drop off).take header.payloadLength) = .ok (values.map UInt8.toNat))
    (hb : bytes.length < 2^64)
    (hpc : s0.pc = nestedChildPl10.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx0 : s0.readReg64 .x0 = out)
    (hx1 : s0.readReg64 .x1 = slice)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem) :
    let A := mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
    let capacity := tierCVecCapacity 8 0 values.length
    let budget := nestedChildRunBudget 0 [] values b
    SepWP (nestedChildPC10.rebase nestedChildPl10.base (fun _ => none)) (s0.readReg64 .lr) s0
      (inputBytes p bytes ∗ memRegion (s0.sp - 224#64) 224 ∗ memRegion out 32 ∗
        (slice ↦₆₄ p) ∗ ((slice + 8#64) ↦₆₄ BitVec.ofNat 64 bytes.length) ∗
        MallocngEnv J γ A tp brkStart b ivs s0 ∗
        stackFrameAt (s0.sp - 224#64) mallocngStackBytes)
      (fun sf Q => sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧ MallocngProcPreserved s0 sf ∧
        ∃ data : BitVec 64, (MallocngInitBlock J γ).pureWf data
          (capacity, values.map UInt8.toBitVec) ∧
          (Q ⊢ inputBytes p bytes ∗ memRegion (s0.sp - 224#64) 224 ∗
            nestedChildOk out data capacity values.length ∗
            (slice ↦₆₄ (p + BitVec.ofNat 64 (off + header.payloadLength))) ∗
            ((slice + 8#64) ↦₆₄ BitVec.ofNat 64 (bytes.length - off - header.payloadLength)) ∗
            (MallocngInitBlock J γ).interp data (capacity, values.map UInt8.toBitVec) ∗
            MallocngPostEnv J γ A tp brkStart budget ivs s0 sf ∗
            stackFrameAt (s0.sp - 224#64) mallocngStackBytes))
      (fun sf => ⌜NestedChildLoopOom n s0 sf⌝) := by
  dsimp only
  let pay := (bytes.drop off).take header.payloadLength
  have hwire : pay = heapU8WireList values := heap_u8_items_canonical pay values hi
  have hwirepos : 0 < (heapU8WireList values).length := by
    have hv := (heapU8WireList_length values).1
    have hp := List.length_pos_iff.mpr hvalues
    omega
  have hnonempty : 0 < header.payloadLength := by
    have hh := congrArg List.length hwire
    simp only [pay, List.length_take] at hh
    omega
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
      MallocngEnv J γ (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement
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
    have hg := nestedChild_growing_return hAlloc γ n hn hmax s0 sm pay values
      (p + BitVec.ofNat 64 off) out tp brkStart b ivs hi hvalues hcount hpaybound
      hpcm hrunm hspal (by simpa only [hpaylen] using h8m) h22m h0m h21m
      h23m h24m h25m h26m h27m h28m hvecm hclm
    dsimp only at hg
    let frame := inputBytes p preBytes ∗
      inputBytes (p + BitVec.ofNat 64 off + BitVec.ofNat 64 pay.length) suffix ∗
      (slice ↦₆₄ (p + BitVec.ofNat 64 (off + header.payloadLength))) ∗
      ((slice + 8#64) ↦₆₄ BitVec.ofNat 64 (bytes.length - off - header.payloadLength))
    refine SepWP.weaken_pre ?_ (heapVecU8_seq_frame (F := frame)
      (SepWP.mono hg (fun _ _ _ _ ht => ht) ?_) ?_)
    · rw [hinput, ← heapVecU8_env_prefix J γ _ tp brkStart b ivs s0 sm hprocm hvm.2.2.1]
      unfold nestedChildLoopMemory nestedChildGrowOld
      simp only [↓reduceIte, emp_sepConj, List.length_nil]
      rw [hspm]
      have h64 : s0.sp - 128#64 - 64#64 = s0.sp - 192#64 := by bv_arith
      have h96 : s0.sp - 128#64 - 96#64 = s0.sp - 224#64 := by bv_arith
      have h40 : s0.sp - 128#64 + 40#64 = s0.sp - 88#64 := by bv_arith
      rw [h64, h96, h40, memRegion_split (s0.sp - 224#64) 32 64 (by decide),
        show s0.sp - 224#64 + 32#64 = s0.sp - 192#64 by bv_arith]
      simp only [frame, hpaylen, inputBytes]
      sep_entail
    · intro sf R hs hoom
      simp only [satisfies_pure_sepConj] at hoom ⊢
      exact ⟨nestedChildLoopOom_prefix
        (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _) rfl hsteps hoom.1,
        hoom.2⟩
    · intro sf R hpcf hrunf hf
      apply SepWP.done hpcf hrunf
      rcases hf with ⟨hspf, hcsf, hprocf, data, hwf, hR⟩
      have hproc : MallocngProcPreserved s0 sf := by
        unfold MallocngProcPreserved at *
        simp_all
      refine ⟨by rw [hspm] at hspf; simpa only [BitVec.sub_add_cancel] using hspf,
        hcsf, hproc, data, hwf, ?_⟩
      apply Entails.trans (sepConj_mono_left hR)
      rw [hspm, heapVecU8_postEnv_prefix J γ _ tp brkStart
        (nestedChildRunBudget 0 [] values b) ivs s0 sm sf hvm.2.1]
      rw [hinput, memRegion_split_sub s0.sp 224 96 128,
        memRegion_split (s0.sp - 224#64) 32 64 (by decide),
        show s0.sp - 224#64 + 32#64 = s0.sp - 192#64 by bv_arith]
      have h64 : s0.sp - 128#64 - 64#64 = s0.sp - 192#64 := by bv_arith
      have h96 : s0.sp - 128#64 - 96#64 = s0.sp - 224#64 := by bv_arith
      simp only [frame, hspm, h64, h96, inputBytes]
      sep_entail

end CaseStudies.AlloyRlp.Proofs
