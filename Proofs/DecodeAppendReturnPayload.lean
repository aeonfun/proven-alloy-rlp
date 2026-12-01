module

public import CaseStudies.AlloyRlp.Proofs.DecodeAppendCoreNoAlloc
public import CaseStudies.AlloyRlp.Proofs.DecodeAppendGrowPure

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Both payload exits through the actual epilogues, with an existential
reviewed return tag and a common scratch/output ownership shape. -/
theorem appendCore_return_payload_pure [RlpTierCHeapPlaced] (entry s0 : State)
    (out : BitVec 64) (r : AppendResult)
    (hpc : s0.pc = tchPl0.base + (if r.error = 0 then 708#64 else 756#64))
    (hrun : s0.status = .Running) (hsp : s0.spAligned = true) (hx0 : s0.readReg64 .x0 = out)
    (hresult : if r.error = 0 then s0.readReg64 .x8 = 0#64 else
      ∃ tag, tag < 8 ∧ s0.readReg64 .x19 = BitVec.ofNat 64 tag ∧ appendWrapperErrorCode tag = r.error)
    (hcs : ∀ reg ∈ ([.x24, .x25, .x26, .x27, .x28] : List Reg),
      s0.readReg64 reg = entry.readReg64 reg)
    (hv : calleeSavedVRegs s0 = calleeSavedVRegs entry) :
    SepWP (tchPurePC0.rebase tchPl0.base (fun _ => none)) (entry.readReg64 .lr) s0
      (memRegion s0.sp 48 ∗ appendCoreSaved s0.sp entry ∗ memRegion out 24)
      (sepPost (fun sf => sf.sp = s0.sp + 112#64 ∧ CalleeSavedPreserved entry sf ∧
        MallocngProcPreserved s0 sf)
        (∃∗ tag : Nat, ⌜AppendReturnTag r tag⌝ ∗
          memRegion s0.sp 112 ∗ (out ↦₆₄ BitVec.ofNat 64 tag) ∗ memRegion (out + 8#64) 16)) := by
  by_cases he : r.error = 0
  · simp only [he, ↓reduceIte] at hpc
    refine SepWP.done_sepPost (appendCore_return_success_pure entry s0 out hpc hrun hsp hx0 hcs hv)
      (F := emp) (by rw [sepConj_emp]; exact Entails.refl _) ?_ ?_
    · intro sf _ _ hf; exact hf
    · rw [sepConj_emp]
      apply Entails.sepExists_right (2^64 - 1)
      apply Entails.pure_right (by simp [AppendReturnTag, he])
      exact Entails.refl _
  · simp only [he, ↓reduceIte] at hpc hresult
    rcases hresult with ⟨tag, htag, h19, hcode⟩
    refine SepWP.done_sepPost (appendCore_return_error_pure entry s0 out tag
      (s0.readReg64 .x20).toNat (s0.readReg64 .x8).toNat hpc hrun hsp hx0 h19
      (by simp) (by simp) hcs hv)
      (F := emp) (by rw [sepConj_emp]; exact Entails.refl _) ?_ ?_
    · intro sf _ _ hf; exact hf
    · rw [sepConj_emp]
      apply Entails.sepExists_right tag
      apply Entails.pure_right (by simpa only [AppendReturnTag, he, ↓reduceIte] using And.intro htag hcode)
      rw [memRegion_split (out + 8#64) 8 8 (by decide), memRegion_eight (out + 8#64),
        memRegion_eight (out + 8#64 + 8#64)]
      simp only [sepExists_sepConj_left, sepExists_sepConj_right]
      apply Entails.sepExists_right (s0.readReg64 .x8)
      apply Entails.sepExists_right (s0.readReg64 .x20)
      simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq]
      sep_entail

end CaseStudies.AlloyRlp.Proofs
