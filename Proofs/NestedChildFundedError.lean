module

public import CaseStudies.AlloyRlp.Proofs.NestedChildFundedPrefixError
public import CaseStudies.AlloyRlp.Proofs.NestedChildFirstErrorEnv
public import CaseStudies.AlloyRlp.Proofs.NestedChildErrorModel

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Every malformed scalar payload, with no representation assumption, runs
from the empty RawVec through all accepted predecessors, real allocations,
error cleanup and RET. The returned witnesses identify the reviewed error
prefix and exact allocation/free history. Every growth is directly funded. -/
theorem nestedChild_growing_error_funded [RlpTierCHeapPlaced]
    (hAlloc : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl → AllocatorContract mallocngIface (tierCAllocatorPlacement mpl))
    (h : HeapContext) (n limit : Nat) (sInit : State) (γ : GhostName)
    (entry s0 : State) (bytes : List UInt8) (p out tp brkStart : BitVec 64)
    (b : MallocngBudget) (ivs : List (BitVec 64 × Nat))
    (e : DecodeError) (he : decodeUIntItems 1 bytes.length bytes = .error e)
    (hcount : bytes.length ≤ limit)
    (hb : bytes.length < 2^64)
    (hfit : p.toNat + bytes.length ≤ 2^64)
    (hpc : s0.pc = nestedChildPl10.base + 400#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hfp : s0.readReg64 .fp = s0.sp + 80#64)
    (hx8 : s0.readReg64 .x8 = BitVec.ofNat 64 bytes.length)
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
    SepWP (nestedChildPC10.rebase nestedChildPl10.base (fun _ => none)) (entry.readReg64 .lr) s0
      ((nestedChildLoopMemoryTight γ s0.sp p 1#64 0 [] bytes ∗
        MallocngEnv mallocngIface γ A tp brkStart b ivs s0) ∗
        memRegion (s0.sp + 40#64) 40 ∗ nestedChildSaved s0.sp entry ∗ memRegion out 32)
      (fun sf Q => sf.sp = s0.sp + 128#64 ∧ CalleeSavedPreserved entry sf ∧
        MallocngProcPreserved s0 sf ∧
        ∃ values bad : List UInt8, ∃ index : Nat,
          bytes = heapU8WireList values ++ bad ∧ bad ≠ [] ∧ decodeUInt 1 bad = .error e ∧
          index < 10 ∧ heapU8ErrorCode index = e.code ∧
          (Q ⊢ inputBytes p bytes ∗ memRegion s0.sp 128 ∗
            nestedChildErr out (BitVec.ofNat 64 index) ∗
            MallocngPostEnv mallocngIface γ A tp brkStart (nestedChildErrorBudget values b) ivs s0 sf ∗ stackFrameAt s0.sp 1120))
      := by
  dsimp only
  obtain ⟨values, bad, hbytes, hbad, herr, hlen⟩ := nestedChild_error_prefix bytes e he
  cases bad with
  | nil => exact False.elim (hbad rfl)
  | cons first tail =>
    by_cases hz : values = []
    · subst values
      simp only [heapU8WireList_nil, List.nil_append] at hbytes
      subst bytes
      have hp := nestedChild_first_error_env (J := mallocngIface) γ entry s0 first tail p out tp brkStart b ivs e herr
        hb hfit hpc hrun hsp hfp hx8 hx22 hx19 hx0 hx21 hx23 hx24 hx25 hx26 hx27 hx28 hv hcl
      refine SepWP.mono hp ?_
      intro sf Q hpcf hrunf hf
      rcases hf with ⟨hspf, hcsf, hprocf, index, hi, hcode, hQ⟩
      exact ⟨hspf, hcsf, hprocf, [], first :: tail, index,
        by simp [heapU8WireList_nil], by simp, herr, hi, hcode, by simpa [nestedChildErrorBudget] using hQ⟩
    · have hp := nestedChild_prefix_error_return_funded hAlloc h n limit sInit γ entry s0 values first tail
        p out tp brkStart b ivs e herr hz (by omega)
        (by simpa only [← hbytes] using hb) (by simpa only [← hbytes] using hfit)
        hpc hrun hsp hfp (by simpa only [← hbytes] using hx8)
        hx22 hx19 hx0 hx21 hx23 hx24 hx25 hx26 hx27 hx28 hv hcl hResources hlimit hbaseCount hbaseCost hconserve hcover hmapped
      refine SepWP.mono (SepWP.weaken_pre (by rw [hbytes]; exact Entails.refl _) hp) ?_
      intro sf Q hpcf hrunf hf
      rcases hf with ⟨hspf, hcsf, hprocf, index, hi, hcode, hQ⟩
      refine ⟨hspf, hcsf, hprocf, values, first :: tail, index, hbytes, by simp, herr, hi, hcode, ?_⟩
      simpa only [nestedChildErrorBudget, hz, ↓reduceIte, ← hbytes] using hQ

end CaseStudies.AlloyRlp.Proofs
