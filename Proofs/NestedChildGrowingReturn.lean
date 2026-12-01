module

public import CaseStudies.AlloyRlp.Proofs.NestedChildGrowingLoop

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- A successful arbitrary payload from the empty RawVec through all real
allocations and Rust ABI return. No wire-shape or allocation-success premise:
canonical bytes follow from the reviewed scalar-items model, and genuine OOM
is retained internally. All caller-owned resources can remain framed. -/
theorem nestedChild_growing_return [RlpTierCHeapPlaced] {J : MallocngIface}
    (hAlloc : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl → AllocatorContract J (tierCAllocatorPlacement mpl)) (γ : GhostName)
    (n : Nat) (hn : n < 2^59) (hmax : heapMaxRequest n ≤ MallocngMaxAllocSize)
    (entry s0 : State) (bytes values : List UInt8) (p out tp brkStart : BitVec 64)
    (b : MallocngBudget) (ivs : List (BitVec 64 × Nat))
    (ho : decodeUIntItems 1 bytes.length bytes = .ok (values.map UInt8.toNat))
    (hne : values ≠ []) (hcount : values.length ≤ n) (hb : bytes.length < 2^64)
    (hpc : s0.pc = nestedChildPl10.base + 400#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hx8 : s0.readReg64 .x8 = BitVec.ofNat 64 bytes.length)
    (hx22 : s0.readReg64 .x22 = 0#64)
    (hx0 : s0.readReg64 .x0 = out) (hx21 : s0.readReg64 .x21 = out)
    (hx23 : s0.readReg64 .x23 = entry.readReg64 .x23)
    (hx24 : s0.readReg64 .x24 = entry.readReg64 .x24)
    (hx25 : s0.readReg64 .x25 = entry.readReg64 .x25)
    (hx26 : s0.readReg64 .x26 = entry.readReg64 .x26)
    (hx27 : s0.readReg64 .x27 = entry.readReg64 .x27)
    (hx28 : s0.readReg64 .x28 = entry.readReg64 .x28)
    (hv : calleeSavedVRegs s0 = calleeSavedVRegs entry)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem) :
    let A := mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
    let capacity := tierCVecCapacity 8 0 values.length
    let budget := nestedChildRunBudget 0 [] values b
    SepWP (nestedChildPC10.rebase nestedChildPl10.base (fun _ => none)) (entry.readReg64 .lr) s0
      ((nestedChildLoopMemory J γ s0.sp p 1#64 0 [] bytes ∗
        MallocngEnv J γ A tp brkStart b ivs s0) ∗
        memRegion (s0.sp + 40#64) 40 ∗ nestedChildSaved s0.sp entry ∗ memRegion out 32)
      (fun sf Q => sf.sp = s0.sp + 128#64 ∧ CalleeSavedPreserved entry sf ∧
        MallocngProcPreserved s0 sf ∧
        ∃ data : BitVec 64, (MallocngInitBlock J γ).pureWf data
          (capacity, values.map UInt8.toBitVec) ∧
          (Q ⊢ nestedChildOk out data capacity values.length ∗ memRegion s0.sp 128 ∗
            pointsToBytesRO p (bytes.map UInt8.toBitVec) ∗
            memRegion (s0.sp - 64#64) 64 ∗ memRegion (s0.sp - 96#64) 32 ∗
            (MallocngInitBlock J γ).interp data (capacity, values.map UInt8.toBitVec) ∗
            MallocngPostEnv J γ A tp brkStart budget ivs s0 sf ∗
            stackFrameAt (s0.sp - 96#64) mallocngStackBytes))
      (fun sf => ⌜NestedChildLoopOom n s0 sf⌝) := by
  dsimp only
  have hwire := heap_u8_items_canonical bytes values ho
  have hcap : nestedChildRunCapacity 0 0 values.length = tierCVecCapacity 8 0 values.length := by
    simpa only [tierCVecCapacity, Nat.zero_add] using nestedChildRunCapacity_reviewed 0 values.length
  have hg := nestedChild_growing_loop hAlloc γ n hn hmax values s0 p 1#64 tp brkStart 0 [] b ivs
    hne (by simp) (by simp) (by simpa using hcount) (by simp) (by simpa only [← hwire] using hb)
    hpc hrun hsp (by simpa only [← hwire] using hx8) (by simpa using hx22)
    (hx0.trans hx21.symm) hcl
  apply MultiPlacedLib.seq_codeLoaded (mid := nestedChildPl10.base + 596#64) hcl
  refine SepWP.weaken_pre ?_ (heapVecU8_seq_frame
    (F := memRegion (s0.sp + 40#64) 40 ∗ nestedChildSaved s0.sp entry ∗ memRegion out 32) hg ?_)
  · rw [← hwire]
    exact Entails.refl _
  · intro sm Q hpcm hrunm hm
    rcases hm with ⟨h22m, h0m, hstablem, data, hwf, hQ⟩
    simp only [List.length_nil, Nat.zero_add, List.nil_append, hcap] at hwf hQ
    have hspm := hstablem.1
    have hprocm : MallocngProcPreserved s0 sm := hstablem.2.2.2.2.2.2.2.2.2.2.2
    have hpos : tierCVecCapacity 8 0 values.length ≠ 0 := by
      have hl := hwf.2.2.2
      have hp := List.length_pos_iff.mpr hne
      simp only [List.length_map] at hl
      omega
    apply SepWP.done hpcm hrunm
    intro _
    have h23m : sm.readReg64 .x23 = entry.readReg64 .x23 := by unfold nestedChildLoopStable at hstablem; simp_all
    have h24m : sm.readReg64 .x24 = entry.readReg64 .x24 := by unfold nestedChildLoopStable at hstablem; simp_all
    have h25m : sm.readReg64 .x25 = entry.readReg64 .x25 := by unfold nestedChildLoopStable at hstablem; simp_all
    have h26m : sm.readReg64 .x26 = entry.readReg64 .x26 := by unfold nestedChildLoopStable at hstablem; simp_all
    have h27m : sm.readReg64 .x27 = entry.readReg64 .x27 := by unfold nestedChildLoopStable at hstablem; simp_all
    have h28m : sm.readReg64 .x28 = entry.readReg64 .x28 := by unfold nestedChildLoopStable at hstablem; simp_all
    have hvm : calleeSavedVRegs sm = calleeSavedVRegs entry := by unfold nestedChildLoopStable at hstablem; simp_all
    have hr := SepWP.lift_noSyscalls
      (prog := nestedChildPC10.rebase nestedChildPl10.base (fun _ => none))
      (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _)
      (pure_nestedChild_return entry sm out (p + BitVec.ofNat 64 bytes.length) data
        (tierCVecCapacity 8 0 values.length) values.length hpcm hrunm
        (by simpa only [State.spAligned, hspm] using hsp) (h0m.trans hx21)
        h23m h24m h25m h26m h27m h28m hvm)
    have hr' : SepWP _ _ _ _
        (sepPost (fun sf => ProofLib.NonSyscallPreserved sm sf ∧ sf.sp = sm.sp + 128#64 ∧
          CalleeSavedPreserved entry sf ∧ MallocngProcPreserved sm sf)
          (memRegion sm.sp 128 ∗ nestedChildOk out data (tierCVecCapacity 8 0 values.length) values.length)) :=
      SepWP.mono hr (fun _ _ _ _ hp => ⟨⟨hp.1, hp.2.1⟩, hp.2.2⟩)
    refine SepWP.weaken_pre ?_ (heapVecU8_seq_frame
      (F := pointsToBytesRO p (bytes.map UInt8.toBitVec) ∗
        memRegion (s0.sp - 64#64) 64 ∗ memRegion (s0.sp - 96#64) 32 ∗
        (MallocngInitBlock J γ).interp data (tierCVecCapacity 8 0 values.length, values.map UInt8.toBitVec) ∗
        MallocngPostEnv J γ (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement
          (tierCAllocatorPlacement nestedMpl))) tp brkStart (nestedChildRunBudget 0 [] values b) ivs s0 sm ∗
        stackFrameAt (s0.sp - 96#64) mallocngStackBytes)
      (SepWP.mono hr' (fun _ _ _ _ hp => hp)) ?_)
    · apply Entails.trans (sepConj_mono_left hQ)
      unfold nestedChildLoopMemory nestedChildGrowOld
      simp only [hpos, ↓reduceIte, List.length_map, List.length_nil, pointsToBytesRO_nil,
        emp_sepConj, List.map_nil, ← hwire]
      have hwf0 := hwf
      try dsimp only [MallocngInitBlock] at hwf0
      simp only [List.length_map] at hwf0
      rw [hspm, pure_sepConj_of_true hwf0]
      sep_entail
    · intro sf R hpcf hrunf hf
      rcases hf with ⟨⟨hvmf, hspf, hcsf, hprocf⟩, hR⟩
      refine SepWP.done hpcf hrunf ⟨by simpa only [hspm] using hspf, hcsf, ?_, data, hwf, ?_⟩
      · unfold MallocngProcPreserved at *
        simp_all
      · apply Entails.trans (sepConj_mono_left hR)
        have he := heapVecU8_postEnv_resume J γ
          (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl)))
          tp brkStart (nestedChildRunBudget 0 [] values b) ivs s0 sm sf hprocf hvmf.2.2.1 hvmf.2.1
        have hframe := sepConj_mono_right
          (P := memRegion sm.sp 128 ∗ nestedChildOk out data (tierCVecCapacity 8 0 values.length) values.length ∗
            pointsToBytesRO p (bytes.map UInt8.toBitVec) ∗
            memRegion (s0.sp - 64#64) 64 ∗ memRegion (s0.sp - 96#64) 32 ∗
            (MallocngInitBlock J γ).interp data
              (tierCVecCapacity 8 0 values.length, values.map UInt8.toBitVec) ∗
            stackFrameAt (s0.sp - 96#64) mallocngStackBytes) he
        exact Entails.trans (by try dsimp only [MallocngInitBlock]; sep_entail)
          (Entails.trans hframe (by rw [hspm]; try dsimp only [MallocngInitBlock]; sep_entail))

end CaseStudies.AlloyRlp.Proofs
