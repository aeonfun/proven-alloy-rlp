module

public import CaseStudies.AlloyRlp.Proofs.NestedChildItemError
public import CaseStudies.AlloyRlp.Proofs.NestedChildEmptyError

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Every malformed first scalar, including the real outlined slow errors,
returns the exact Rust error ordinal with no allocation and no dangling free. -/
theorem pure_nestedChild_first_error [RlpTierCHeapPlaced] (entry s0 : State)
    (first : UInt8) (tail : List UInt8) (p out : BitVec 64)
    (e : DecodeError) (he : decodeUInt 1 (first :: tail) = .error e)
    (hb : (first :: tail).length < 2^64) (hfit : p.toNat + (first :: tail).length ≤ 2^64)
    (hpc : s0.pc = nestedChildPl10.base + 400#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hfp : s0.readReg64 .fp = s0.sp + 80#64)
    (hx8 : s0.readReg64 .x8 = BitVec.ofNat 64 (first :: tail).length)
    (hx19 : s0.readReg64 .x19 = 1#64) (hx0 : s0.readReg64 .x0 = out)
    (hx21 : s0.readReg64 .x21 = out)
    (hx23 : s0.readReg64 .x23 = entry.readReg64 .x23)
    (hx24 : s0.readReg64 .x24 = entry.readReg64 .x24)
    (hx25 : s0.readReg64 .x25 = entry.readReg64 .x25)
    (hx26 : s0.readReg64 .x26 = entry.readReg64 .x26)
    (hx27 : s0.readReg64 .x27 = entry.readReg64 .x27)
    (hx28 : s0.readReg64 .x28 = entry.readReg64 .x28)
    (hv : calleeSavedVRegs s0 = calleeSavedVRegs entry)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem) :
    SepWP (nestedChildPurePC10.rebase nestedChildPl10.base (fun _ => none)) (entry.readReg64 .lr) s0
      ((heapU8LoopLocals s0.sp p 1#64 0 0 (first :: tail).length ∗
        inputBytes p (first :: tail) ∗ memRegion (s0.sp + 40#64) 40) ∗
        nestedChildSaved s0.sp entry ∗ memRegion out 32)
      (sepPost (fun sf => sf.sp = s0.sp + 128#64 ∧ CalleeSavedPreserved entry sf ∧
        MallocngProcPreserved s0 sf)
        (∃∗ index : Nat, ⌜index < 10 ∧ heapU8ErrorCode index = e.code⌝ ∗
          inputBytes p (first :: tail) ∗ memRegion s0.sp 128 ∗ nestedChildErr out (BitVec.ofNat 64 index))) := by
  refine SepWP.bind_sepPost
    (pure_nestedChild_item_error s0 first tail p 1#64 0 0 e he hb hfit
      hpc hrun hsp hfp hx8 hx19 (hx0.trans hx21.symm) hcl)
    (F := nestedChildSaved s0.sp entry ∗ memRegion out 32) (by sep_frame) ?_
  intro sm hpcm hrunm hm
  rcases hm with ⟨⟨index, hi, hcode, h19m⟩, h0m, hstablem⟩
  rcases hstablem with ⟨hspm, hfpm, h21m, h22m, h23m, h24m, h25m, h26m, h27m, h28m, hvecm, hprocm⟩
  rw [memRegion_split (s0.sp + 24#64) 16 40 (by decide),
    show s0.sp + 24#64 + 16#64 = s0.sp + 40#64 by bv_arith,
    memRegion_split (s0.sp + 40#64) 15 25 (by decide),
    show s0.sp + 40#64 + 15#64 = s0.sp + 55#64 by bv_arith,
    memRegion_eq_exists_bytes (s0.sp + 40#64) 15 (by decide)]
  simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  apply SepWP.exists_elim
  intro scratch
  apply SepWP.weaken_pre (P' := ⌜scratch.length = 15⌝ ∗
    ((s0.sp ↦₆₄ 0#64) ∗ ((s0.sp + 8#64) ↦₆₄ 1#64) ∗
      ((s0.sp + 16#64) ↦₆₄ 0#64) ∗ memRegion (s0.sp + 24#64) 16 ∗
      pointsToBytes (s0.sp + 40#64) scratch ∗ memRegion (s0.sp + 55#64) 25 ∗
      inputBytes p (first :: tail) ∗ nestedChildSaved s0.sp entry ∗ memRegion out 32))
    (by sep_entail) ?_
  apply SepWP.pure_elim
  intro hs
  have hf := pure_nestedChild_empty_error_return entry sm out (BitVec.ofNat 64 index) scratch hs
    hpcm hrunm (by simpa only [State.spAligned, hspm] using hsp) (h0m.trans hx21) h19m
    (h23m.trans hx23) (h24m.trans hx24) (h25m.trans hx25) (h26m.trans hx26)
    (h27m.trans hx27) (h28m.trans hx28) (hvecm.trans hv)
  refine SepWP.done_sepPost hf (F := inputBytes p (first :: tail)) ?_ ?_ ?_
  · rw [hspm, memRegion_split (s0.sp + 8#64) 8 24 (by decide),
      show s0.sp + 8#64 + 8#64 = s0.sp + 16#64 by bv_arith,
      memRegion_split (s0.sp + 16#64) 8 16 (by decide),
      show s0.sp + 16#64 + 8#64 = s0.sp + 24#64 by bv_arith]
    sep_entail
  · intro sf _ _ hret
    rcases hret with ⟨hspf, hcsf, hprocf⟩
    refine ⟨by simpa only [hspm] using hspf, hcsf, ?_⟩
    unfold MallocngProcPreserved at *
    simp_all
  · refine Entails.trans ?_ (Entails.sepExists_intro index)
    rw [pure_sepConj_of_true (show index < 10 ∧ heapU8ErrorCode index = e.code from ⟨hi, hcode⟩), hspm]
    sep_entail

end CaseStudies.AlloyRlp.Proofs
