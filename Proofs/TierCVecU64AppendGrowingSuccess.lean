module

public import CaseStudies.AlloyRlp.Proofs.TierCVecU64AppendGrowingReturn

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Every successful payload, from the actual scalar-loop entry through all
real growth calls, stores/backedges, Result tag and complete callee RET. -/
theorem tierCVecU64_append_growing_success_resources [RlpTierCHeapPlaced] {J : MallocngIface}
    (hAlloc : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl → AllocatorContract J (tierCAllocatorPlacement mpl)) (γ : GhostName)
    (h : HeapContext) (n : Nat) (sInit entry s0 : State)
    (fuel : Nat) (bytes : List UInt8) (values : List Nat)
    (ho : decodeUIntItems 8 fuel bytes = .ok values)
    (used : Nat) (bs : List (BitVec 8))
    (out vec p oldData tp brkStart : BitVec 64) (b : MallocngBudget) (ivs : List (BitVec 64 × Nat))
    (hfit : TierCFundingResourcesFit h (tierCU64DecodeFundingProfile n) sInit) (hne : bytes ≠ [])
    (hlen : bs.length = 8 * used) (htotal : used + bytes.length ≤ n) (hb : bytes.length < 2^64)
    (hwf : tierCVecCapacity 4 0 used ≠ 0 →
      (MallocngInitBlock J γ).pureWf oldData (8 * tierCVecCapacity 4 0 used, bs))
    (hpc : s0.pc = nestedPl0.base + 340#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx0 : s0.readReg64 .x0 = out)
    (hx2 : s0.readReg64 .x2 = vec) (hx21 : s0.readReg64 .x21 = vec)
    (hx8 : s0.readReg64 .x8 = BitVec.ofNat 64 bytes.length)
    (hx24 : s0.readReg64 .x24 = entry.readReg64 .x24)
    (hx25 : s0.readReg64 .x25 = entry.readReg64 .x25)
    (hx26 : s0.readReg64 .x26 = entry.readReg64 .x26)
    (hx27 : s0.readReg64 .x27 = entry.readReg64 .x27)
    (hx28 : s0.readReg64 .x28 = entry.readReg64 .x28)
    (hv : calleeSavedVRegs s0 = calleeSavedVRegs entry)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem) :
    let A := mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
    let capacity := tierCVecCapacity 4 0 used
    let newCapacity := tierCVecCapacity 4 0 (used + values.length)
    let stored := bs ++ tierCU64AppendValueBytes values
    let budget := tierCU64AppendRunBudget used bs values b
    SepWP (nestedPC0.rebase nestedPl0.base (fun _ => none)) (entry.readReg64 .lr) s0
      ((tierCU64AppendLocals s0.sp vec p oldData capacity used bytes.length ∗ inputBytes p bytes ∗
        memRegion (s0.sp - 64#64) 64 ∗ memRegion (s0.sp - 112#64) 48 ∗
        tierCU64GrowOld J γ oldData capacity bs ∗ MallocngEnv J γ A tp brkStart b ivs s0 ∗
        stackFrameAt (s0.sp - 112#64) mallocngStackBytes) ∗
        memRegion s0.sp 8 ∗ memRegion (s0.sp + 24#64) 24 ∗
        tierCU64AppendSaved s0.sp entry ∗ memRegion out 24)
      (fun sf Q => sf.sp = s0.sp + 112#64 ∧ CalleeSavedPreserved entry sf ∧
        MallocngProcPreserved s0 sf ∧ ∃ data : BitVec 64,
        (MallocngInitBlock J γ).pureWf data (8 * newCapacity, stored) ∧
        (Q ⊢ memRegion s0.sp 112 ∗ (out ↦₆₄ (-1#64)) ∗ memRegion (out + 8#64) 16 ∗
          inputBytes p bytes ∗
          (vec ↦₆₄ BitVec.ofNat 64 newCapacity) ∗ ((vec + 8#64) ↦₆₄ data) ∗
          ((vec + 16#64) ↦₆₄ BitVec.ofNat 64 (used + values.length)) ∗
          (MallocngInitBlock J γ).interp data (8 * newCapacity, stored) ∗
          memRegion (s0.sp - 64#64) 64 ∗ memRegion (s0.sp - 112#64) 48 ∗
          stackFrameAt (s0.sp - 112#64) mallocngStackBytes ∗
          MallocngPostEnv J γ A tp brkStart budget ivs s0 sf))
      (fun sf => ⌜TierCU64AppendResourceOom J γ tp brkStart used bs values b s0 sf⌝) := by
  dsimp only
  apply MultiPlacedLib.seq_codeLoaded (mid := nestedPl0.base + 708#64) hcl
  have hl := tierCVecU64_append_growing_loop_resources hAlloc γ h n sInit fuel bytes values ho
    s0 used bs vec p oldData tp brkStart b ivs hfit hne hlen htotal hb hwf
    hpc hrun hsp hx2 hx21 hx8 hcl
  refine heapVecU8_seq_frame hl ?_
  intro sm Q hpcm hrunm hm
  rcases hm with ⟨hstablem, data, hwfm, hQ⟩
  have hspm := hstablem.1
  rcases hstablem with ⟨_, h0m, h2m, h19m, h21m, h24m, h25m, h26m, h27m, h28m, hfpm, hvm, hprocm⟩
  apply SepWP.done hpcm hrunm
  intro hclm
  have ht := tierCVecU64_append_allocated_return J γ s0 entry sm out vec p data tp brkStart
    (tierCVecCapacity 4 0 (used + values.length)) (used + values.length)
    (bs ++ tierCU64AppendValueBytes values) bytes (tierCU64AppendRunBudget used bs values b) ivs
    hpcm hrunm (by simpa only [State.spAligned, hspm] using hsp)
    (h0m.trans hx0) (h24m.trans hx24) (h25m.trans hx25) (h26m.trans hx26)
    (h27m.trans hx27) (h28m.trans hx28) (hvm.trans hv)
  refine SepWP.mono (SepWP.weaken_pre ?_ ht) ?_ (by wp_close_oom_default)
  · apply Entails.trans (sepConj_mono_left hQ)
    rw [hspm]
    sep_entail
  · intro sf R hpcf hrunf hf
    rcases hf with ⟨hspf, hcsf, hprocf, hR⟩
    refine ⟨by simpa only [hspm] using hspf, hcsf, ?_, data, hwfm, ?_⟩
    · unfold MallocngProcPreserved at *
      simp_all
    · simpa only [hspm] using hR

/-- Previous internal outcome follows by forgetting the exact accepted-prefix resources. -/
theorem tierCVecU64_append_growing_success [RlpTierCHeapPlaced] {J : MallocngIface}
    (hAlloc : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl → AllocatorContract J (tierCAllocatorPlacement mpl)) (γ : GhostName)
    (h : HeapContext) (n : Nat) (sInit entry s0 : State)
    (fuel : Nat) (bytes : List UInt8) (values : List Nat)
    (ho : decodeUIntItems 8 fuel bytes = .ok values)
    (used : Nat) (bs : List (BitVec 8))
    (out vec p oldData tp brkStart : BitVec 64) (b : MallocngBudget) (ivs : List (BitVec 64 × Nat))
    (hfit : TierCFundingResourcesFit h (tierCU64DecodeFundingProfile n) sInit) (hne : bytes ≠ [])
    (hlen : bs.length = 8 * used) (htotal : used + bytes.length ≤ n) (hb : bytes.length < 2^64)
    (hwf : tierCVecCapacity 4 0 used ≠ 0 →
      (MallocngInitBlock J γ).pureWf oldData (8 * tierCVecCapacity 4 0 used, bs))
    (hpc : s0.pc = nestedPl0.base + 340#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx0 : s0.readReg64 .x0 = out)
    (hx2 : s0.readReg64 .x2 = vec) (hx21 : s0.readReg64 .x21 = vec)
    (hx8 : s0.readReg64 .x8 = BitVec.ofNat 64 bytes.length)
    (hx24 : s0.readReg64 .x24 = entry.readReg64 .x24)
    (hx25 : s0.readReg64 .x25 = entry.readReg64 .x25)
    (hx26 : s0.readReg64 .x26 = entry.readReg64 .x26)
    (hx27 : s0.readReg64 .x27 = entry.readReg64 .x27)
    (hx28 : s0.readReg64 .x28 = entry.readReg64 .x28)
    (hv : calleeSavedVRegs s0 = calleeSavedVRegs entry)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem) :
    let A := mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
    let capacity := tierCVecCapacity 4 0 used
    let newCapacity := tierCVecCapacity 4 0 (used + values.length)
    let stored := bs ++ tierCU64AppendValueBytes values
    let budget := tierCU64AppendRunBudget used bs values b
    SepWP (nestedPC0.rebase nestedPl0.base (fun _ => none)) (entry.readReg64 .lr) s0
      ((tierCU64AppendLocals s0.sp vec p oldData capacity used bytes.length ∗ inputBytes p bytes ∗
        memRegion (s0.sp - 64#64) 64 ∗ memRegion (s0.sp - 112#64) 48 ∗
        tierCU64GrowOld J γ oldData capacity bs ∗ MallocngEnv J γ A tp brkStart b ivs s0 ∗
        stackFrameAt (s0.sp - 112#64) mallocngStackBytes) ∗
        memRegion s0.sp 8 ∗ memRegion (s0.sp + 24#64) 24 ∗
        tierCU64AppendSaved s0.sp entry ∗ memRegion out 24)
      (fun sf Q => sf.sp = s0.sp + 112#64 ∧ CalleeSavedPreserved entry sf ∧
        MallocngProcPreserved s0 sf ∧ ∃ data : BitVec 64,
        (MallocngInitBlock J γ).pureWf data (8 * newCapacity, stored) ∧
        (Q ⊢ memRegion s0.sp 112 ∗ (out ↦₆₄ (-1#64)) ∗ memRegion (out + 8#64) 16 ∗
          inputBytes p bytes ∗
          (vec ↦₆₄ BitVec.ofNat 64 newCapacity) ∗ ((vec + 8#64) ↦₆₄ data) ∗
          ((vec + 16#64) ↦₆₄ BitVec.ofNat 64 (used + values.length)) ∗
          (MallocngInitBlock J γ).interp data (8 * newCapacity, stored) ∗
          memRegion (s0.sp - 64#64) 64 ∗ memRegion (s0.sp - 112#64) 48 ∗
          stackFrameAt (s0.sp - 112#64) mallocngStackBytes ∗
          MallocngPostEnv J γ A tp brkStart budget ivs s0 sf))
      (fun sf => ⌜TierCU64AppendLoopOom s0 sf⌝) := by
  dsimp only
  refine SepWP.mono (tierCVecU64_append_growing_success_resources hAlloc γ h n sInit entry s0 fuel bytes values ho used bs out vec p oldData tp brkStart b ivs hfit hne hlen htotal hb hwf hpc hrun hsp hx0 hx2 hx21 hx8 hx24 hx25 hx26 hx27 hx28 hv hcl)
    (fun _ _ _ _ hp => hp) ?_
  intro sf R hs hm
  simp only [satisfies_pure_sepConj] at hm ⊢
  exact ⟨tierCU64AppendResourceOom_forget hm.1, hm.2⟩

end CaseStudies.AlloyRlp.Proofs
