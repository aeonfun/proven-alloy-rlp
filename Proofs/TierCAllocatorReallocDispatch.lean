module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorReallocPrefix
public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorReallocClass

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.TierCRealloc
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 2000000
set_option Elab.async false

/-- Original six-instruction decision between in-slot resizing and the large
path, retaining the exact state resources and all metadata-read facts. The
choice is proved from the mathematical available capacity and request. -/
theorem realloc_dispatch [RlpTierCHeapPlaced]
    (s0 : State) (g : GroupDesc) (idx : Nat) (p : BitVec 64) (oldSz newSz : Nat)
    (hnew : newSz < 2^64)
    (hpc : s0.pc = tierCReallocPl31.base + 0x1b8#64) (hrun : s0.status = .Running)
    (hRegs : ReallocReadRegs g idx p oldSz (BitVec.ofNat 64 newSz) s0) :
    let capacity := (g.slotEnd idx).toNat - p.toNat
    SepWP (tierCReallocPC31.rebase tierCReallocPl31.base (fun _ => none))
      (tierCReallocPl31.base + (if newSz ≤ min capacity 131051 then 0x1d0#64 else 0x324#64))
      s0 emp
      (sepPost (fun sf => ReallocReadPres s0 sf ∧
        ReallocReadRegs g idx p oldSz (BitVec.ofNat 64 newSz) sf) emp) := by
  intro capacity
  have hc : capacity < 2^64 := by dsimp only [capacity]; have := (g.slotEnd idx).isLt; omega
  have hmin : min capacity 131051 < 2^64 := by omega
  have hcsel : (if (BitVec.ofNat 64 capacity).ule 131051#64 then
      BitVec.ofNat 64 capacity else 131051#64) = BitVec.ofNat 64 (min capacity 131051) := by
    by_cases h : capacity ≤ 131051
    · have he : (BitVec.ofNat 64 capacity).ule 131051#64 = true := by
        change decide (capacity % 2^64 ≤ 131051) = true
        simpa only [Nat.mod_eq_of_lt hc, decide_eq_true_eq] using h
      simp only [he, ↓reduceIte, Nat.min_eq_left h]
    · have he : (BitVec.ofNat 64 capacity).ule 131051#64 = false := by
        change decide (capacity % 2^64 ≤ 131051) = false
        simpa only [Nat.mod_eq_of_lt hc, decide_eq_false_iff_not] using h
      simp only [he, Bool.false_eq_true, ↓reduceIte, Nat.min_eq_right (by omega : 131051 ≤ capacity)]
  rcases hRegs with ⟨h0, h1, h3, h4, h5, h6, h7, h19, h20, h21, h22, h23, h24⟩
  change s0.readReg64 .x3 = BitVec.ofNat 64 capacity at h3
  by_cases hfit : newSz ≤ min capacity 131051
  · have hguard : (BitVec.ofNat 64 (min capacity 131051)).ult (BitVec.ofNat 64 newSz) = false := by
      simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hmin, Nat.mod_eq_of_lt hnew, decide_eq_false_iff_not]
      omega
    simp only [hfit, ↓reduceIte]
    unfold ReallocReadPres ReallocReadRegs ReallocUntouchedCS MallocngProcPreserved
    wp_steps
    wp_done
  · have hguard : (BitVec.ofNat 64 (min capacity 131051)).ult (BitVec.ofNat 64 newSz) = true := by
      simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hmin, Nat.mod_eq_of_lt hnew, decide_eq_true_eq]
      omega
    simp only [hfit, ↓reduceIte]
    unfold ReallocReadPres ReallocReadRegs ReallocUntouchedCS MallocngProcPreserved
    wp_steps
    wp_done

end CaseStudies.AlloyRlp.Proofs.TierCRealloc
