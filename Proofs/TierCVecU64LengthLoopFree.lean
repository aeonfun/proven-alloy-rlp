module

public import CaseStudies.AlloyRlp.Proofs.TierCVecU64LengthFree

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- The actual all-value CLZ pass and free-call setup, rechecked with no
syscalls. The owned copy remains intact until stock free consumes it. -/
theorem pure_tierCVecU64_length_loop_free_request [RlpTierCHeapPlaced] (s0 : State)
    (values : List (BitVec 64)) (data : BitVec 64)
    (hne : values ≠ []) (hb : 8 * values.length < 2^64)
    (hpc : s0.pc = nestedPl17.base + 108#64) (hrun : s0.status = .Running)
    (hx8 : s0.readReg64 .x8 = 9#64) (hx9 : s0.readReg64 .x9 = data)
    (hx19 : s0.readReg64 .x19 = BitVec.ofNat 64 (8 * values.length))
    (hx20 : s0.readReg64 .x20 = data) (hx21 : s0.readReg64 .x21 = 0#64)
    (hx22 : s0.readReg64 .x22 = BitVec.ofNat 64 values.length) :
    SepWP (nestedPurePC17.rebase nestedPl17.base (fun _ => none)) (nestedMpl.base 21) s0
      (pointsToBytes data ((u64Slice values).map UInt8.toBitVec))
      (sepPost (fun sf =>
        sf.sp = s0.sp ∧ sf.readReg64 .x0 = data ∧
        sf.readReg64 .x21 = BitVec.ofNat 64 (u64PayloadLength values) ∧
        sf.readReg64 .lr = nestedPl17.base + 152#64 ∧
        tierCWordLengthEntryStable s0 sf)
        (pointsToBytes data ((u64Slice values).map UInt8.toBitVec))) := by
  have hloop := pure_tierCVecU64_length_loop s0 values data 0 hne hb hpc hrun hx8 hx9 hx19 hx21
  apply SepWP.seq hloop
  intro sm Q hpcm hrunm hm
  rcases hm with ⟨⟨_, _, _, h21m, hstablem⟩, hQ⟩
  rcases hstablem with ⟨hspm, _, _, _, _, _, h20m, h22m, h23m, h24m, h25m,
    h26m, h27m, h28m, hvm, hprocm⟩
  have hlen : values.length < 2^64 := by omega
  have hpos : 0 < values.length := List.length_pos_iff.mpr hne
  have hfree := pure_tierCVecU64_length_free_request sm data values.length hpos hlen hpcm hrunm
    (h20m.trans hx20) (h22m.trans hx22)
  refine SepWP.done_sepPost hfree
    (F := pointsToBytes data ((u64Slice values).map UInt8.toBitVec)) ?_ ?_ ?_
  · simpa only [emp_sepConj] using hQ
  · intro sf _ _ hf
    rcases hf with ⟨h0f, hlrf, h21f, hspf, h22f, h23f, h24f, h25f,
      h26f, h27f, h28f, hvf, hprocf⟩
    have hstable : tierCWordLengthEntryStable s0 sf := by
      unfold tierCWordLengthEntryStable MallocngProcPreserved at *
      simp_all
    exact ⟨hspf.trans hspm, h0f, by simpa only [Nat.zero_add] using h21f.trans h21m,
      hlrf, hstable⟩
  · simp only [emp_sepConj]
    exact Entails.refl _

/-- Complete nonempty length-pass suffix: all words, stock free, exact list
length, output ABI, saved frame and released-budget ownership. This internal
continuation starts with the copy owned; the initial malloc/copy composition
and its resource obligations remain separate. -/
theorem tierCVecU64_length_loop_free_return [RlpTierCHeapPlaced] {J : MallocngIface}
    (hAlloc : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl → AllocatorContract J (tierCAllocatorPlacement mpl)) (γ : GhostName)
    (entry s0 : State) (values : List (BitVec 64)) (data tp brkStart : BitVec 64)
    (b : MallocngBudget) (ivs : List (BitVec 64 × Nat))
    (hne : values ≠ []) (hb : 8 * values.length < 2^64)
    (hpayload : u64PayloadLength values < 2^64)
    (hdata : data ≠ 0#64) (halign : 16 ∣ data.toNat)
    (hwrap : data.toNat + 8 * values.length < 2^64)
    (hpc : s0.pc = nestedPl17.base + 108#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hx8 : s0.readReg64 .x8 = 9#64) (hx9 : s0.readReg64 .x9 = data)
    (hx19 : s0.readReg64 .x19 = BitVec.ofNat 64 (8 * values.length))
    (hx20 : s0.readReg64 .x20 = data) (hx21 : s0.readReg64 .x21 = 0#64)
    (hx22 : s0.readReg64 .x22 = BitVec.ofNat 64 values.length)
    (hstable : tierCWordLengthEntryStable entry s0)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem) :
    let A := mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
    let b' := mallocngFreeBudget false (8 * values.length) b
    SepWP (nestedPC17.rebase nestedPl17.base (fun _ => none)) (entry.readReg64 .lr) s0
      (pointsToBytes data ((u64Slice values).map UInt8.toBitVec) ∗
        J.Block γ data (8 * values.length) ∗
        MallocngEnv J γ A tp brkStart b ivs s0 ∗ stackFrameAt s0.sp mallocngStackBytes ∗
        tierCWordLengthSaved s0.sp entry)
      (fun sf Q =>
        sf.readReg64 .x0 = BitVec.ofNat 64
          (headerLength ⟨true, u64PayloadLength values⟩ + u64PayloadLength values) ∧
        sf.sp = s0.sp + 48#64 ∧ CalleeSavedPreserved entry sf ∧
        MallocngProcPreserved s0 sf ∧ MallocngCallAccounting 0 0 s0 sf ∧
        (Q ⊢ memRegion s0.sp 48 ∗
          MallocngPostEnv J γ A tp brkStart b' ivs s0 sf ∗
          stackFrameAt s0.sp mallocngStackBytes)) := by
  dsimp only
  have hpref := SepWP.lift_noSyscalls
    (prog := nestedPC17.rebase nestedPl17.base (fun _ => none))
    (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _)
    (pure_tierCVecU64_length_loop_free_request s0 values data hne hb hpc hrun
      hx8 hx9 hx19 hx20 hx21 hx22)
  have hpref' : SepWP _ _ _ _
      (sepPost (fun sm => ProofLib.NonSyscallPreserved s0 sm ∧
        sm.sp = s0.sp ∧ sm.readReg64 .x0 = data ∧
        sm.readReg64 .x21 = BitVec.ofNat 64 (u64PayloadLength values) ∧
        sm.readReg64 .lr = nestedPl17.base + 152#64 ∧ tierCWordLengthEntryStable s0 sm)
        (pointsToBytes data ((u64Slice values).map UInt8.toBitVec))) :=
    SepWP.mono hpref (fun _ _ _ _ hp => ⟨⟨hp.1, hp.2.1⟩, hp.2.2⟩)
  apply MultiPlacedLib.seq_codeLoaded (mid := nestedMpl.base 21) hcl
  refine SepWP.bind_sepPost hpref'
    (F := J.Block γ data (8 * values.length) ∗
      MallocngEnv J γ (mallocngAddrsOfPlacement
        (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))) tp brkStart b ivs s0 ∗
      stackFrameAt s0.sp mallocngStackBytes ∗ tierCWordLengthSaved s0.sp entry)
    (by sep_entail) ?_
  intro sm hpcm hrunm hm
  rcases hm with ⟨hvm, hspm, h0m, h21m, hlrm, hstablem⟩
  have hprocm : MallocngProcPreserved s0 sm := hstablem.2.2.2.2.2.2.2
  have hent : tierCWordLengthEntryStable entry sm := by
    unfold tierCWordLengthEntryStable MallocngProcPreserved at *
    simp_all
  apply SepWP.done hpcm hrunm
  intro hclm
  have hfree := tierCVecU64_length_free_return hAlloc γ entry sm data tp brkStart
    (8 * values.length) (u64PayloadLength values) b ivs hpayload hpcm hrunm
    (by simpa only [State.spAligned, hspm] using hsp) h0m h21m hlrm hent hclm
  dsimp only at hfree
  have hnull : (data == 0#64) = false := by simp [hdata]
  rw [hnull] at hfree
  refine SepWP.mono (SepWP.weaken_pre ?_ hfree) ?_
  · have hmem : pointsToBytes data ((u64Slice values).map UInt8.toBitVec) ⊢
        memRegion data (8 * values.length) := by
      simpa only [List.length_map, u64Slice_length] using
        pointsToBytes_entails_memRegion data ((u64Slice values).map UInt8.toBitVec)
    have hwf : (MallocngFreeableBlock J γ).pureWf data (8 * values.length) := by
      simp only [hdata, ↓reduceIte]
      exact ⟨halign, hwrap⟩
    rw [hspm, ← heapVecU8_env_prefix J γ _ tp brkStart b ivs s0 sm hprocm hvm.2.2.1]
    apply Entails.trans (sepConj_mono_left hmem)
    apply Entails.trans (Entails.pure_right hwf (Entails.refl _))
    dsimp only [MallocngFreeableBlock]
    simp only [hdata, ↓reduceIte]
    sep_entail
  · intro sf Q hpcf hrunf hf
    rcases hf with ⟨h0f, hspf, hcsf, hprocf, haccount, hQ⟩
    have hproc : MallocngProcPreserved s0 sf := by
      unfold MallocngProcPreserved at *
      simp_all
    refine ⟨h0f, by simpa only [hspm] using hspf, hcsf, hproc,
      heapVecU8_callAccounting_prefix hprocm hvm.2.1 haccount, ?_⟩
    rw [heapVecU8_postEnv_prefix J γ _ tp brkStart
      (mallocngFreeBudget false (8 * values.length) b) ivs s0 sm sf hvm.2.1, hspm] at hQ
    exact hQ

end CaseStudies.AlloyRlp.Proofs
