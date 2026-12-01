module

public import CaseStudies.AlloyRlp.Proofs.NestedChildFundedLoop

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- A successful arbitrary payload from the empty RawVec through all real
allocations and Rust ABI return. No wire-shape or allocation-success premise:
canonical bytes follow from the reviewed scalar-items model. Every real
allocation is funded from the reviewed global envelope. All caller-owned resources can remain framed. -/
theorem nestedChild_growing_return_funded [RlpTierCHeapPlaced]
    (h : HeapContext) (n limit : Nat) (sInit : State) (γ : GhostName)
    (entry s0 : State) (bytes values : List UInt8) (p out tp brkStart : BitVec 64)
    (b : MallocngBudget) (ivs : List (BitVec 64 × Nat))
    (ho : decodeUIntItems 1 bytes.length bytes = .ok (values.map UInt8.toNat))
    (hne : values ≠ []) (hcount : values.length ≤ limit) (hb : bytes.length < 2^64)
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
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem)
    (hfit : TierCNestedDecodeResourcesFit h n sInit) (hlimit : limit ≤ n)
    (hbaseCount : heapPeakCount { h with budget := b } ≤ tierCPeakCount h n)
    (hbaseCost : heapPeakCost { h with budget := b } limit ≤ tierCPeakCost h n)
    (hconserve : physPlusRw s0 = physPlusRw sInit)
    (hcover : HeapRwCover sInit.mem s0.mem ivs)
    (hmapped : ∀ a, (s0.mem.perm a).mapped = true → MallocngInIntervals (h.staticIvs ++ ivs) a) :
    let A := mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
    let capacity := tierCVecCapacity 8 0 values.length
    let budget := nestedChildRunBudget 0 [] values b
    SepWP (nestedChildPC10.rebase nestedChildPl10.base (fun _ => none)) (entry.readReg64 .lr) s0
      ((nestedChildLoopMemoryTight γ s0.sp p 1#64 0 [] bytes ∗
        MallocngEnv mallocngIface γ A tp brkStart b ivs s0) ∗
        memRegion (s0.sp + 40#64) 40 ∗ nestedChildSaved s0.sp entry ∗ memRegion out 32)
      (fun sf Q => sf.sp = s0.sp + 128#64 ∧ CalleeSavedPreserved entry sf ∧
        MallocngProcPreserved s0 sf ∧ physPlusRw sf = physPlusRw sInit ∧
        ∃ roots : List (BitVec 64 × Nat), HeapRwCover sInit.mem sf.mem roots ∧
          (∀ a, (sf.mem.perm a).mapped = true → MallocngInIntervals (h.staticIvs ++ roots) a) ∧
          MallocngNoOrphanMappings ivs roots s0.mem sf.mem ∧
        ∃ data : BitVec 64, (MallocngTightInitBlock γ 16).pureWf data
          (capacity, values.map UInt8.toBitVec) ∧
          (Q ⊢ nestedChildOk out data capacity values.length ∗ memRegion s0.sp 128 ∗
            pointsToBytesRO p (bytes.map UInt8.toBitVec) ∗
            memRegion (s0.sp - 64#64) 64 ∗ memRegion (s0.sp - 96#64) 32 ∗
            (MallocngTightInitBlock γ 16).interp data (capacity, values.map UInt8.toBitVec) ∗
            MallocngEnv mallocngIface γ A tp brkStart budget roots sf ∗
            stackFrameAt (s0.sp - 96#64) mallocngStackBytes))
      := by
  dsimp only
  have hwire := heap_u8_items_canonical bytes values ho
  have hcap : nestedChildRunCapacity 0 0 values.length = tierCVecCapacity 8 0 values.length := by
    simpa only [tierCVecCapacity, Nat.zero_add] using nestedChildRunCapacity_reviewed 0 values.length
  have hg := nestedChild_growing_loop_funded h n limit sInit γ b values s0 p 1#64 tp brkStart 0 [] b ivs
    hne (by simp) (by simp) (by simpa using hcount) (by simp) (by simpa only [← hwire] using hb)
    hpc hrun hsp (by simpa only [← hwire] using hx8) (by simpa using hx22)
    (hx0.trans hx21.symm) hcl hfit hlimit
    (by simp [HeapBudgetPost, heapPeakCount, heapPeakCost]; constructor <;> omega)
    (by simp) hbaseCount hbaseCost hconserve hcover hmapped
  apply MultiPlacedLib.seq_codeLoaded (mid := nestedChildPl10.base + 596#64) hcl
  refine SepWP.weaken_pre ?_ (heapVecU8_seq_frame
    (F := memRegion (s0.sp + 40#64) 40 ∗ nestedChildSaved s0.sp entry ∗ memRegion out 32) hg ?_)
  · rw [← hwire]
    exact Entails.refl _
  · intro sm Q hpcm hrunm hm
    rcases hm with ⟨h22m, h0m, hstablem, hconm, roots, hcovm, hmapm, hnom, data, hwf, hQ⟩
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
        (MallocngTightInitBlock γ 16).interp data (tierCVecCapacity 8 0 values.length, values.map UInt8.toBitVec) ∗
        MallocngEnv mallocngIface γ (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement
          (tierCAllocatorPlacement nestedMpl))) tp brkStart (nestedChildRunBudget 0 [] values b) roots sm ∗
        stackFrameAt (s0.sp - 96#64) mallocngStackBytes)
      (SepWP.mono hr' (fun _ _ _ _ hp => hp)) ?_)
    · apply Entails.trans (sepConj_mono_left hQ)
      unfold nestedChildLoopMemoryTight
      simp only [hpos, ↓reduceIte, List.length_map, List.length_nil, pointsToBytesRO_nil,
        emp_sepConj, List.map_nil, ← hwire]
      have hwf0 := hwf
      try dsimp only [MallocngTightInitBlock] at hwf0
      simp only [List.length_map] at hwf0
      rw [hspm]
      sep_entail
    · intro sf R hpcf hrunf hf
      rcases hf with ⟨⟨hvmf, hspf, hcsf, hprocf⟩, hR⟩
      refine SepWP.done hpcf hrunf ⟨by simpa only [hspm] using hspf, hcsf, ?_,
        (by unfold physPlusRw; rw [hvmf.2.2.2.2.1, rwBytes_congr (congrFun hvmf.2.1)]; exact hconm),
        roots, heapRwCover_of_perm _ _ _ roots hcovm (congrFun hvmf.2.1),
        (by simpa only [hvmf.2.1] using hmapm),
        tierCAllocator_noOrphan_trans hnom
          (VerifiedLibraries.Mallocng.Proofs.LibcFreeH.noOrphanMappings_refl_of_perm_eq hvmf.2.1),
        data, hwf, ?_⟩
      · unfold MallocngProcPreserved at *
        simp_all
      · apply Entails.trans (sepConj_mono_left hR)
        have he : MallocngEnv mallocngIface γ
            (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl)))
            tp brkStart (nestedChildRunBudget 0 [] values b) roots sm =
            MallocngEnv mallocngIface γ
            (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl)))
            tp brkStart (nestedChildRunBudget 0 [] values b) roots sf := by
          unfold MallocngEnv
          rw [hvmf.2.2.1, hprocf.2.2.1, hprocf.2.2.2.1]
        have hframe := sepConj_mono_right
          (P := memRegion sm.sp 128 ∗ nestedChildOk out data (tierCVecCapacity 8 0 values.length) values.length ∗
            pointsToBytesRO p (bytes.map UInt8.toBitVec) ∗
            memRegion (s0.sp - 64#64) 64 ∗ memRegion (s0.sp - 96#64) 32 ∗
            (MallocngTightInitBlock γ 16).interp data
              (tierCVecCapacity 8 0 values.length, values.map UInt8.toBitVec) ∗
            stackFrameAt (s0.sp - 96#64) mallocngStackBytes) (Entails.of_eq he)
        exact Entails.trans (by try dsimp only [MallocngTightInitBlock]; sep_entail)
          (Entails.trans hframe (by rw [hspm]; try dsimp only [MallocngTightInitBlock]; sep_entail))

end CaseStudies.AlloyRlp.Proofs
