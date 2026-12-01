module

public import CaseStudies.AlloyRlp.Proofs.NestedChildDecodeErrorModel
public import CaseStudies.AlloyRlp.Proofs.NestedChildHeaderNoallocEnv
public import CaseStudies.AlloyRlp.Proofs.NestedChildHeaderError

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Every reviewed Vec<u8> child decoding error, for arbitrary input bytes,
executes the real Rust entry, header, all accepted scalars and real growth,
complete error cleanup and RET. The original input, all scratch and released
budget return; genuine reachable stock OOM is the only internal alternative.
The numeric bounds are supplied by the original reviewed outer resources. -/
theorem nestedChild_decode_error [RlpTierCHeapPlaced] (h : HeapContext)
    (hAlloc : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl → AllocatorContract h.iface (tierCAllocatorPlacement mpl))
    (n : Nat) (hn : n < 2^59) (hmax : heapMaxRequest n ≤ MallocngMaxAllocSize)
    (s0 : State) (bytes : List UInt8) (e : DecodeError) (he : decodeVecU8 bytes = .error e)
    (p out slice : BitVec 64) (hcount : bytes.length ≤ n)
    (hb : bytes.length < 2^64) (hfit : p.toNat + bytes.length ≤ 2^64)
    (hpc : s0.pc = nestedChildPl10.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx0 : s0.readReg64 .x0 = out)
    (hx1 : s0.readReg64 .x1 = slice)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem) :
    let A := mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
    SepWP (nestedChildPC10.rebase nestedChildPl10.base (fun _ => none)) (s0.readReg64 .lr) s0
      (inputBytes p bytes ∗ memRegion (s0.sp - 224#64) 224 ∗ memRegion out 32 ∗
        (slice ↦₆₄ p) ∗ ((slice + 8#64) ↦₆₄ BitVec.ofNat 64 bytes.length) ∗
        MallocngEnv h.iface h.γ A h.tp h.brkStart h.budget h.dynamicIvs s0 ∗
        stackFrameAt (s0.sp - 224#64) mallocngStackBytes)
      (fun sf Q => sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧ MallocngProcPreserved s0 sf ∧
        ∃ (budget : MallocngBudget) (index : Nat), HeapBudgetPost h bytes.length 0 budget ∧
          index < 10 ∧ heapU8ErrorCode index = e.code ∧
          (Q ⊢ inputBytes p bytes ∗ memRegion (s0.sp - 224#64) 224 ∗
            nestedChildErr out (BitVec.ofNat 64 index) ∗ memRegion slice 16 ∗
            MallocngPostEnv h.iface h.γ A h.tp h.brkStart budget h.dynamicIvs s0 sf ∗
            stackFrameAt (s0.sp - 224#64) mallocngStackBytes))
      (fun sf => ⌜NestedChildLoopOom n s0 sf⌝) := by
  dsimp only
  rcases nestedChild_decode_error_cases bytes e he with hh | ⟨header, off, hh, hl, hi⟩
  · have hp := nestedChild_header_noalloc_env h.iface h.γ s0 bytes e hh p out slice h.tp h.brkStart
      h.budget h.dynamicIvs hb hpc hrun hsp hx0 hx1
    refine SepWP.mono hp ?_
    intro sf Q hpcf hrunf hret
    rcases hret with ⟨hspf, hcsf, hprocf, index, hi, hcode, hQ⟩
    exact ⟨hspf, hcsf, hprocf, h.budget, index,
      by simp [HeapBudgetPost, heapPeakCount, heapPeakCost]; constructor <;> omega,
      hi, hcode, hQ⟩
  · have hnonempty : 0 < header.payloadLength := by
      by_cases hz : header.payloadLength = 0
      · simp [hz, decodeUIntItems] at hi
      · omega
    have hbound := heapU8ListHeaderShape_bounds
      (heapU8ListHeaderShape_of_decode bytes header off hh hl hnonempty)
    have hp := nestedChild_header_growing_error hAlloc h.γ n hn hmax s0 bytes header off
      p out slice h.tp h.brkStart h.budget h.dynamicIvs hh hl e (by omega) hi hb hfit
      hpc hrun hsp hx0 hx1 hcl
    refine SepWP.mono hp ?_
    intro sf Q hpcf hrunf hret
    rcases hret with ⟨hspf, hcsf, hprocf, values, bad, index, hpay, hbad, herr, hi, hcode, hQ⟩
    have hlen : values.length ≤ bytes.length := by
      have hw := (heapU8WireList_length values).1
      have ht := congrArg List.length hpay
      simp only [List.length_take, List.length_drop, List.length_append] at ht
      omega
    refine ⟨hspf, hcsf, hprocf, nestedChildErrorBudget values h.budget, index,
      nestedChildErrorBudget_post h bytes.length values hlen, hi, hcode, ?_⟩
    apply Entails.trans hQ
    have hs : (slice ↦₆₄ (p + BitVec.ofNat 64 (off + header.payloadLength))) ∗
        ((slice + 8#64) ↦₆₄ BitVec.ofNat 64 (bytes.length - off - header.payloadLength)) ⊢
        memRegion slice 16 := by
      rw [memRegion_split slice 8 8 (by decide)]
      exact sepConj_mono (pointsTo64_entails_memRegion _ _) (pointsTo64_entails_memRegion _ _)
    exact Entails.trans (by sep_entail)
      (Entails.trans (sepConj_mono_left (Q := inputBytes p bytes ∗ memRegion (s0.sp - 224#64) 224 ∗
        nestedChildErr out (BitVec.ofNat 64 index) ∗
        MallocngPostEnv h.iface h.γ
          (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl)))
          h.tp h.brkStart (nestedChildErrorBudget values h.budget) h.dynamicIvs s0 sf ∗
        stackFrameAt (s0.sp - 224#64) mallocngStackBytes) hs) (by sep_entail))

end CaseStudies.AlloyRlp.Proofs
