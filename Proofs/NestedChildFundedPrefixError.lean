module

public import CaseStudies.AlloyRlp.Proofs.NestedChildFundedPrefixPost
public import CaseStudies.AlloyRlp.Proofs.NestedChildLoopError
public import CaseStudies.AlloyRlp.Proofs.NestedChildBudget

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Starting from the empty RawVec, execute an arbitrary nonempty accepted
prefix, all real malloc/realloc calls, a malformed scalar, stock free and RET.
The final budget records the actual growth history and releases exactly the
reviewed capacity. Original input and the full scratch region are returned. -/
theorem nestedChild_prefix_error_return_funded [RlpTierCHeapPlaced]
    (hAlloc : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl → AllocatorContract mallocngIface (tierCAllocatorPlacement mpl))
    (h : HeapContext) (n limit : Nat) (sInit : State) (γ : GhostName)
    (entry s0 : State) (values : List UInt8) (first : UInt8) (tail : List UInt8) (p out tp brkStart : BitVec 64)
    (b : MallocngBudget) (ivs : List (BitVec 64 × Nat))
    (e : DecodeError) (he : decodeUInt 1 (first :: tail) = .error e)
    (hne : values ≠ []) (hcount : values.length ≤ limit) (hb : (heapU8WireList values ++ first :: tail).length < 2^64)
    (hfit : p.toNat + (heapU8WireList values ++ first :: tail).length ≤ 2^64)
    (hpc : s0.pc = nestedChildPl10.base + 400#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hfp : s0.readReg64 .fp = s0.sp + 80#64)
    (hx8 : s0.readReg64 .x8 = BitVec.ofNat 64 (heapU8WireList values ++ first :: tail).length)
    (hx22 : s0.readReg64 .x22 = 0#64) (hx19 : s0.readReg64 .x19 = 1#64)
    (hx0 : s0.readReg64 .x0 = out) (hx21 : s0.readReg64 .x21 = out)
    (hx23 : s0.readReg64 .x23 = entry.readReg64 .x23)
    (hx24 : s0.readReg64 .x24 = entry.readReg64 .x24)
    (hx25 : s0.readReg64 .x25 = entry.readReg64 .x25)
    (hx26 : s0.readReg64 .x26 = entry.readReg64 .x26)
    (hx27 : s0.readReg64 .x27 = entry.readReg64 .x27)
    (hx28 : s0.readReg64 .x28 = entry.readReg64 .x28)
    (hv : calleeSavedVRegs s0 = calleeSavedVRegs entry)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem)
    (hResources : TierCNestedDecodeResourcesFit h n sInit) (hlimit : limit ≤ n)
    (hbaseCount : heapPeakCount { h with budget := b } ≤ tierCPeakCount h n)
    (hbaseCost : heapPeakCost { h with budget := b } limit ≤ tierCPeakCost h n)
    (hconserve : physPlusRw s0 = physPlusRw sInit)
    (hcover : HeapRwCover sInit.mem s0.mem ivs)
    (hmapped : ∀ a, (s0.mem.perm a).mapped = true → MallocngInIntervals (h.staticIvs ++ ivs) a) :
    let A := mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
    let capacity := tierCVecCapacity 8 0 values.length
    let budget := mallocngFreeBudget false capacity (nestedChildRunBudget 0 [] values b)
    SepWP (nestedChildPC10.rebase nestedChildPl10.base (fun _ => none)) (entry.readReg64 .lr) s0
      ((nestedChildLoopMemoryTight γ s0.sp p 1#64 0 [] (heapU8WireList values ++ first :: tail) ∗
        MallocngEnv mallocngIface γ A tp brkStart b ivs s0) ∗
        memRegion (s0.sp + 40#64) 40 ∗ nestedChildSaved s0.sp entry ∗ memRegion out 32)
      (fun sf Q => sf.sp = s0.sp + 128#64 ∧ CalleeSavedPreserved entry sf ∧
        MallocngProcPreserved s0 sf ∧
        ∃ index : Nat, index < 10 ∧ heapU8ErrorCode index = e.code ∧
          (Q ⊢ inputBytes p (heapU8WireList values ++ first :: tail) ∗ memRegion s0.sp 128 ∗
            nestedChildErr out (BitVec.ofNat 64 index) ∗
            MallocngPostEnv mallocngIface γ A tp brkStart budget ivs s0 sf ∗ stackFrameAt s0.sp 1120))
      := by
  dsimp only
  have hcapEq : nestedChildRunCapacity 0 0 values.length = tierCVecCapacity 8 0 values.length := by
    simpa only [tierCVecCapacity, Nat.zero_add] using nestedChildRunCapacity_reviewed 0 values.length
  have hn := (nestedChild_tierC_numeric_refined h n sInit hResources).1
  have hg := nestedChild_growing_prefix_funded_post h n limit sInit γ b values (first :: tail)
    s0 p 1#64 tp brkStart 0 [] b ivs hne (by simp) (by simp) (by simpa using hcount)
    (by simp) hb hpc hrun hsp hx8 (by simpa using hx22) (hx0.trans hx21.symm) hcl hResources hlimit
    (by simp [HeapBudgetPost, heapPeakCount, heapPeakCost]; constructor <;> omega)
    (by simp) hbaseCount hbaseCost hconserve hcover hmapped
  dsimp only at hg
  simp only [List.length_cons, Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte] at hg
  apply MultiPlacedLib.seq_codeLoaded (mid := nestedChildPl10.base + 400#64) hcl
  refine heapVecU8_seq_frame hg ?_
  intro sm Q hpcm hrunm hm
  rcases hm with ⟨h8m, h22m, h0m, hstablem, data, hwf, hQ⟩
  simp only [List.length_nil, List.nil_append, hcapEq] at hwf hQ
  have hspm := hstablem.1
  have hprocm : MallocngProcPreserved s0 sm := hstablem.2.2.2.2.2.2.2.2.2.2.2
  have hpos : 0 < tierCVecCapacity 8 0 values.length := by
    have hl := hwf.2.2.2
    have hp := List.length_pos_iff.mpr hne
    simp only [List.length_map] at hl
    omega
  have hcap : tierCVecCapacity 8 0 values.length < 2^64 := by
    have hc := nestedChildRunCapacity_bounds 0 0 values.length (by omega) (by omega)
    rw [hcapEq] at hc
    omega
  apply SepWP.done hpcm hrunm
  intro hclm
  have hpre : Q ∗ (memRegion (s0.sp + 40#64) 40 ∗ nestedChildSaved s0.sp entry ∗ memRegion out 32) ⊢
      ∃∗ ivsm : List (BitVec 64 × Nat),
        ⌜MallocngNoOrphanMappings ivs ivsm s0.mem sm.mem⌝ ∗
        (((nestedChildLoopMemory mallocngIface γ sm.sp (p + BitVec.ofNat 64 (heapU8WireList values).length)
          data (tierCVecCapacity 8 0 values.length) (values.map UInt8.toBitVec) (first :: tail) ∗
          MallocngEnv mallocngIface γ
            (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl)))
            tp brkStart (nestedChildRunBudget 0 [] values b) ivsm sm) ∗
          memRegion (sm.sp + 40#64) 40 ∗ nestedChildSaved sm.sp entry ∗ memRegion out 32) ∗
          pointsToBytesRO p ((heapU8WireList values).map UInt8.toBitVec)) := by
    apply Entails.trans (sepConj_mono_left hQ)
    unfold MallocngPostEnv
    simp only [sepExists_sepConj_right, sepExists_sepConj_left]
    apply Entails.sepExists_mono
    intro ivsm
    rw [hspm]
    sep_entail
  apply SepWP.weaken_pre hpre
  apply SepWP.exists_elim
  intro ivsm
  apply SepWP.pure_elim
  intro hno
  have hbad : (first :: tail).length < 2^64 := by simp only [List.length_append] at hb; omega
  have haddr : (p + BitVec.ofNat 64 (heapU8WireList values).length).toNat +
      (first :: tail).length ≤ 2^64 := by
    have hlen : (heapU8WireList values).length < 2^64 := by
      simp only [List.length_append, List.length_cons] at hb
      omega
    have hsum : p.toNat + (heapU8WireList values).length < 2^64 := by
      simp only [List.length_append, List.length_cons] at hfit
      omega
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlen, Nat.mod_eq_of_lt hsum]
    simp only [List.length_append] at hfit
    omega
  have hfpm : sm.readReg64 .fp = sm.sp + 80#64 := by unfold nestedChildLoopStable at hstablem; simp_all
  have h19m : sm.readReg64 .x19 = 1#64 := by unfold nestedChildLoopStable at hstablem; simp_all
  have h21m : sm.readReg64 .x21 = out := by unfold nestedChildLoopStable at hstablem; simp_all
  have h23m : sm.readReg64 .x23 = entry.readReg64 .x23 := by unfold nestedChildLoopStable at hstablem; simp_all
  have h24m : sm.readReg64 .x24 = entry.readReg64 .x24 := by unfold nestedChildLoopStable at hstablem; simp_all
  have h25m : sm.readReg64 .x25 = entry.readReg64 .x25 := by unfold nestedChildLoopStable at hstablem; simp_all
  have h26m : sm.readReg64 .x26 = entry.readReg64 .x26 := by unfold nestedChildLoopStable at hstablem; simp_all
  have h27m : sm.readReg64 .x27 = entry.readReg64 .x27 := by unfold nestedChildLoopStable at hstablem; simp_all
  have h28m : sm.readReg64 .x28 = entry.readReg64 .x28 := by unfold nestedChildLoopStable at hstablem; simp_all
  have hvm : calleeSavedVRegs sm = calleeSavedVRegs entry := by unfold nestedChildLoopStable at hstablem; simp_all
  have hf := nestedChild_loop_error_return hAlloc γ entry sm first tail
    (p + BitVec.ofNat 64 (heapU8WireList values).length) data out tp brkStart
    (tierCVecCapacity 8 0 values.length) (values.map UInt8.toBitVec)
    (nestedChildRunBudget 0 [] values b) ivsm e he hpos hcap hwf hbad haddr hpcm hrunm
    (by simpa only [State.spAligned, hspm] using hsp) hfpm h8m h19m (h0m.trans hx21) h21m
    h23m h24m h25m h26m h27m h28m hvm hclm
  dsimp only at hf
  refine SepWP.mono (heapVecU8_frame
    (F := pointsToBytesRO p ((heapU8WireList values).map UInt8.toBitVec)) hf) ?_
  intro sf R hpcf hrunf hret
  rcases hret with ⟨R', ⟨hspf, hcsf, hprocf, haccount, index, hi, hcode, hR'⟩, hR⟩
  have hproc : MallocngProcPreserved s0 sf := by unfold MallocngProcPreserved at *; simp_all
  refine ⟨by simpa only [hspm] using hspf, hcsf, hproc, index, hi, hcode, ?_⟩
  apply Entails.trans hR
  apply Entails.trans (sepConj_mono_left hR')
  rw [hspm]
  have he := heapVecU8_postEnv_trans mallocngIface γ
    (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl)))
    tp brkStart (mallocngFreeBudget false (tierCVecCapacity 8 0 values.length)
      (nestedChildRunBudget 0 [] values b)) ivs ivsm s0 sm sf hno
  refine Entails.trans ?_ (Entails.trans
    (sepConj_mono_right (P := inputBytes p (heapU8WireList values ++ first :: tail) ∗
      memRegion s0.sp 128 ∗ nestedChildErr out (BitVec.ofNat 64 index) ∗ stackFrameAt s0.sp 1120) he) ?_)
  all_goals
    unfold inputBytes
    rw [List.map_append, pointsToBytesRO_append]
    simp only [List.length_map]
    sep_entail

end CaseStudies.AlloyRlp.Proofs
