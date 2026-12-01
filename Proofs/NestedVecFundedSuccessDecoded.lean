module

public import CaseStudies.AlloyRlp.Proofs.NestedVecSuccessLoad
public import CaseStudies.AlloyRlp.Proofs.NestedVecLoopModel
public import CaseStudies.AlloyRlp.Proofs.NestedVecFundedDecodedLayout

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- The complete success tail on the actual loop invariant. All160frame
bytes return, and initialized C rows, spare outer storage and every grown
child allocation remain transferable to the reviewed output contract. -/
theorem nestedVec_success_decoded_return_tight [RlpTierCHeapPlaced] (γ : GhostName)
    (entry s0 : State) (children : List (List UInt8 × TierCAllocation)) (out p data : BitVec 64)
    (capacity total suffix : Nat) (hcap : capacity < 2^63)
    (hb : 24 * children.length < 2^64) (hcount : suffix ≤ total)
    (hpc : s0.pc = nestedPl13.base + 528#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx19 : s0.readReg64 .x19 = out)
    (hx21 : s0.readReg64 .x21 = BitVec.ofNat 64 total)
    (hx22 : s0.readReg64 .x22 = BitVec.ofNat 64 suffix)
    (hx24 : s0.readReg64 .x24 = BitVec.ofNat 64 children.length)
    (hx27 : s0.readReg64 .x27 = entry.readReg64 .x27)
    (hx28 : s0.readReg64 .x28 = entry.readReg64 .x28)
    (hv : calleeSavedVRegs s0 = calleeSavedVRegs entry) :
    SepWP (nestedPC13.rebase nestedPl13.base (fun _ => none)) (entry.readReg64 .lr) s0
      (nestedVecLoopLocals s0.sp p data capacity children.length 0 ∗
        memRegion (s0.sp + 48#64) 32 ∗ memRegion s0.sp 8 ∗
        nestedDecodedChildren mallocngIface γ data children ∗ nestedDecodedOuterTight γ data capacity children.length ∗
        memRegion out 40 ∗ nestedVecSaved s0.sp entry)
      (sepPost (fun sf => ProofLib.NonSyscallPreserved s0 sf ∧
        sf.readReg64 .x0 = 0#64 ∧ sf.sp = s0.sp + 160#64 ∧
        CalleeSavedPreserved entry sf ∧ MallocngProcPreserved s0 sf)
        (pointsToBytes out ((heapRecord data.toNat capacity
          ⟨tierCNestedRecords (children.map Prod.fst) (children.map Prod.snd),
            children.length, total - suffix, 0⟩).map UInt8.toBitVec) ∗
          pointsToBytes data ((tierCNestedRecords (children.map Prod.fst) (children.map Prod.snd)).map UInt8.toBitVec) ∗
          nestedDecodedOuterTight γ data capacity children.length ∗ nestedDecodedTokens mallocngIface γ children ∗
          memRegion s0.sp 160)) := by
  have ht := nestedVec_success_load_return entry s0 (children.map Prod.fst) (children.map Prod.snd)
    out data capacity total suffix (by simp) hcap (by simpa using hb) hcount hpc hrun hsp
    hx19 hx21 hx22 (by simpa using hx24) hx27 hx28 hv
  simp only [List.length_map] at ht
  refine SepWP.mono (SepWP.weaken_pre ?_ (SepWP.frame_sepPost ht
    (F := ((s0.sp + 24#64) ↦₆₄ BitVec.ofNat 64 children.length) ∗
      ((s0.sp + 32#64) ↦₆₄ p) ∗ ((s0.sp + 40#64) ↦₆₄ 0#64) ∗
      memRegion (s0.sp + 48#64) 32 ∗ memRegion s0.sp 8 ∗
      nestedDecodedOuterTight γ data capacity children.length ∗ nestedDecodedTokens mallocngIface γ children))) ?_
    (by wp_close_oom_default)
  · unfold nestedVecLoopLocals
    rw [nestedDecodedChildren_rows]
    unfold nestedDecodedTokens
    sep_entail
  · intro sf Q hpcf hrunf hf
    rcases hf with ⟨hmeta, hQ⟩
    refine ⟨hmeta, Entails.trans hQ ?_⟩
    rw [memRegion_split s0.sp 8 152 (by decide),
      memRegion_split (s0.sp + 8#64) 8 144 (by decide),
      memRegion_split (s0.sp + 8#64 + 8#64) 8 136 (by decide),
      memRegion_split (s0.sp + 8#64 + 8#64 + 8#64) 8 128 (by decide),
      memRegion_split (s0.sp + 8#64 + 8#64 + 8#64 + 8#64) 8 120 (by decide),
      memRegion_split (s0.sp + 8#64 + 8#64 + 8#64 + 8#64 + 8#64) 8 112 (by decide),
      memRegion_split (s0.sp + 8#64 + 8#64 + 8#64 + 8#64 + 8#64 + 8#64) 32 80 (by decide)]
    simp only [show ∀ sp : BitVec 64, sp + 8#64 + 8#64 = sp + 16#64 by intro; bv_arith,
      show ∀ sp : BitVec 64, sp + 16#64 + 8#64 = sp + 24#64 by intro; bv_arith,
      show ∀ sp : BitVec 64, sp + 24#64 + 8#64 = sp + 32#64 by intro; bv_arith,
      show ∀ sp : BitVec 64, sp + 32#64 + 8#64 = sp + 40#64 by intro; bv_arith,
      show ∀ sp : BitVec 64, sp + 40#64 + 8#64 = sp + 48#64 by intro; bv_arith,
      show ∀ sp : BitVec 64, sp + 48#64 + 32#64 = sp + 80#64 by intro; bv_arith]
    sep_entail

end CaseStudies.AlloyRlp.Proofs
