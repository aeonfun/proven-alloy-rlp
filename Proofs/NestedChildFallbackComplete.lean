module

public import CaseStudies.AlloyRlp.Proofs.NestedChildFallbackOwned
public import CaseStudies.AlloyRlp.Proofs.HeapVecU8AllocatorGrow

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false
attribute [local irreducible] u8SlowTag

/-- Complete real scalar slow call and error dispatch, including arbitrary
scratch payload transfers and sret restoration. Every byte of the current
child frame remains owned, for zero-capacity return or real allocated free. -/
theorem pure_nestedChild_fallback_complete [RlpTierCHeapPlaced] (s0 : State)
    (bytes : List UInt8) (p data : BitVec 64) (capacity length : Nat)
    (hf : U8Fallback bytes) (hb : bytes.length < 2^64) (hfit : p.toNat + bytes.length ≤ 2^64)
    (hpc : s0.pc = nestedChildPl10.base + 476#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hfp : s0.readReg64 .fp = s0.sp + 80#64)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem) :
    SepWP (nestedChildPurePC10.rebase nestedChildPl10.base (fun _ => none))
      (nestedChildPl10.base + 740#64) s0
      (heapU8LoopLocals s0.sp p data capacity length bytes.length ∗ inputBytes p bytes ∗
        memRegion (s0.sp + 40#64) 40)
      (sepPost (fun sf => sf.readReg64 .x19 = BitVec.ofNat 64 (u8SlowTag bytes) ∧
        sf.readReg64 .x0 = s0.readReg64 .x21 ∧ nestedChildCleanupStable s0 sf)
        ((s0.sp ↦₆₄ BitVec.ofNat 64 capacity) ∗ ((s0.sp + 8#64) ↦₆₄ data) ∗
          ((s0.sp + 16#64) ↦₆₄ BitVec.ofNat 64 length) ∗
          memRegion (s0.sp + 24#64) 56 ∗ inputBytes p bytes)) := by
  have hcall := pure_nestedChild_fallback_call s0 bytes p data capacity length hf hb hfit
    hpc hrun hsp hcl hfp
  apply MultiPlacedLib.seq_codeLoaded (mid := nestedChildPl10.base + 708#64) hcl
  refine SepWP.bind_sepPost hcall
    (F := memRegion (s0.sp + 40#64) 16 ∗ memRegion (s0.sp + 72#64) 8) ?_ ?_
  · rw [memRegion_split (s0.sp + 40#64) 16 24 (by decide),
      show s0.sp + 40#64 + 16#64 = s0.sp + 56#64 by bv_arith,
      memRegion_split (s0.sp + 56#64) 16 8 (by decide),
      show s0.sp + 56#64 + 16#64 = s0.sp + 72#64 by bv_arith]
    sep_entail
  · intro sm hpcm hrunm hm
    rcases hm with ⟨h8m, hstablem⟩
    have hspm := hstablem.1
    have hfpm := hstablem.2.1
    apply SepWP.done hpcm hrunm
    intro _
    have hcopy := pure_nestedChild_fallback_owned sm hpcm hrunm
      (by simpa only [State.spAligned, hspm] using hsp) (by rw [hfpm, hspm]; exact hfp)
    let frame := (s0.sp ↦₆₄ BitVec.ofNat 64 capacity) ∗ ((s0.sp + 8#64) ↦₆₄ data) ∗
      ((s0.sp + 16#64) ↦₆₄ BitVec.ofNat 64 length) ∗ memRegion (s0.sp + 24#64) 16 ∗
      inputBytes p bytes ∗ ((s0.sp + 56#64) ↦₆₄ BitVec.ofNat 64 (u8SlowTag bytes))
    refine SepWP.done_sepPost hcopy (F := frame) ?_ ?_ ?_
    · rw [hspm, memRegion_split (s0.sp + 64#64) 8 8 (by decide),
        show s0.sp + 64#64 + 8#64 = s0.sp + 72#64 by bv_arith]
      simp only [frame]
      sep_entail
    · intro sf _ _ hc
      rcases hc with ⟨h19f, h0f, hstablef⟩
      refine ⟨h19f.trans h8m, h0f.trans hstablem.2.2.1, ?_⟩
      unfold nestedChildCleanupStable MallocngProcPreserved at *
      simp_all
    · rw [hspm, memRegion_split (s0.sp + 24#64) 16 40 (by decide),
        show s0.sp + 24#64 + 16#64 = s0.sp + 40#64 by bv_arith,
        memRegion_split (s0.sp + 40#64) 16 24 (by decide),
        show s0.sp + 40#64 + 16#64 = s0.sp + 56#64 by bv_arith,
        memRegion_split (s0.sp + 56#64) 8 16 (by decide),
        show s0.sp + 56#64 + 8#64 = s0.sp + 64#64 by bv_arith]
      simp only [frame]
      sep_entail

end CaseStudies.AlloyRlp.Proofs
