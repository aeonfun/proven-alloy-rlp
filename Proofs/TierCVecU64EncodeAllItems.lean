module

public import CaseStudies.AlloyRlp.Proofs.TierCVecU64EncodeWideItem
public import CaseStudies.AlloyRlp.Proofs.ListEncodeModel

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

theorem wordEncodeItemStable_trans {s0 sm sf : State}
    (hm : wordEncodeItemStable s0 sm) (hf : wordEncodeItemStable sm sf) :
    wordEncodeItemStable s0 sf := by
  unfold wordEncodeItemStable MallocngProcPreserved at *
  simp_all

/-- Actual canonical item encoding for arbitrary u64, including zero, short
integers and every long width with real stock memcpy. The only fit premise
is the internal invariant supplied by the encoder's exact output allocation. -/
theorem tierCVecU64_encode_item [RlpTierCHeapPlaced] (s0 : State)
    (v : BitVec 64) (p endPtr data : BitVec 64) (capacity used : Nat) (last : Bool)
    (hcap : capacity < 2^64) (hfit : used + u64Length v.toNat ≤ capacity)
    (hlast : (p + 8#64 == endPtr) = last)
    (hpc : s0.pc = nestedPl14.base + 624#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hfp : s0.readReg64 .fp = s0.sp + 48#64)
    (hx22 : s0.readReg64 .x22 = BitVec.ofNat 64 used)
    (hx23 : s0.readReg64 .x23 = endPtr) (hx25 : s0.readReg64 .x25 = 128#64)
    (hx26 : s0.readReg64 .x26 = 8#64) (hx27 : s0.readReg64 .x27 = s0.sp + 40#64)
    (hx28 : s0.readReg64 .x28 = p)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem) :
    SepWP (nestedPC14.rebase nestedPl14.base (fun _ => none))
      (nestedPl14.base + (if last then 360#64 else 624#64)) s0
      ((p ↦₆₄ v) ∗ ((s0.sp + 16#64) ↦₆₄ BitVec.ofNat 64 capacity) ∗
        ((s0.sp + 24#64) ↦₆₄ data) ∗ ((s0.sp + 32#64) ↦₆₄ BitVec.ofNat 64 used) ∗
        memRegion (s0.sp + 40#64) 8 ∗ memRegion (data + BitVec.ofNat 64 used) (u64Length v.toNat))
      (sepPost (fun sf => ProofLib.NonSyscallPreserved s0 sf ∧
        sf.readReg64 .x28 = p + 8#64 ∧
        sf.readReg64 .x22 = BitVec.ofNat 64 (used + u64Length v.toNat) ∧ wordEncodeItemStable s0 sf)
        ((p ↦₆₄ v) ∗ ((s0.sp + 16#64) ↦₆₄ BitVec.ofNat 64 capacity) ∗
          ((s0.sp + 24#64) ↦₆₄ data) ∗
          ((s0.sp + 32#64) ↦₆₄ BitVec.ofNat 64 (used + u64Length v.toNat)) ∗
          memRegion (s0.sp + 40#64) 8 ∗
          pointsToBytes (data + BitVec.ofNat 64 used) ((encodeU64 v.toNat).map UInt8.toBitVec))) := by
  by_cases hs : v.toNat < 128
  · rw [u64Length_short _ hs] at hfit ⊢
    have hp := SepWP.lift_noSyscalls
      (prog := nestedPC14.rebase nestedPl14.base (fun _ => none))
      (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _)
      (pure_tierCVecU64_encode_item_short s0 v p endPtr data capacity used last hs hcap hfit
        hlast hpc hrun hsp hx22 hx23 hx25 hx28)
    have hp' : SepWP _ _ _ _
        (sepPost (fun sf => ProofLib.NonSyscallPreserved s0 sf ∧
          sf.readReg64 .x28 = p + 8#64 ∧ sf.readReg64 .x22 = BitVec.ofNat 64 (used + 1) ∧
          wordEncodeItemStable s0 sf)
          ((p ↦₆₄ v) ∗ ((s0.sp + 16#64) ↦₆₄ BitVec.ofNat 64 capacity) ∗
            ((s0.sp + 24#64) ↦₆₄ data) ∗ ((s0.sp + 32#64) ↦₆₄ BitVec.ofNat 64 (used + 1)) ∗
            pointsToBytes (data + BitVec.ofNat 64 used) ((encodeU64 v.toNat).map UInt8.toBitVec))) :=
      SepWP.mono hp (fun _ _ _ _ ht => ⟨⟨ht.1, ht.2.1⟩, ht.2.2⟩)
    exact SepWP.done_sepPost hp' (F := memRegion (s0.sp + 40#64) 8)
      (by sep_entail) (fun _ _ _ hp => hp) (by sep_entail)
  · exact tierCVecU64_encode_item_wide s0 v p endPtr data capacity used last (by omega) hcap hfit
      hlast hpc hrun hsp hfp hx22 hx23 hx26 hx27 hx28 hcl

end CaseStudies.AlloyRlp.Proofs
