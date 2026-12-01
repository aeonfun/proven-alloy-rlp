/-
Copyright 2026 Google LLC
All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0").
Derived from VerifiedLibraries/Mallocng/Proofs/PlacedNontrivialFreeStage1.lean.
-/
module
public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorNontrivialReturn

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.TierCFree
open Arm64 Arm64.Obj ProofLib
open VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs
arm64_proof_prelude
set_option maxHeartbeats 2000000
set_option Elab.async false

theorem metaBytes_eq_cells (g : GroupDesc) :
    (g.metaPtr ↦ₛ g.metaBytes) =
      ((g.metaPtr ↦₆₄ g.prev) ∗ ((g.metaPtr + 8#64) ↦₆₄ g.next) ∗
       ((g.metaPtr + 16#64) ↦₆₄ g.mem) ∗ ((g.metaPtr + 24#64) ↦₃₂ g.availMask) ∗
       ((g.metaPtr + 28#64) ↦₃₂ g.freedMask) ∗ ((g.metaPtr + 32#64) ↦₆₄ g.packedWord)) := by
  unfold GroupDesc.metaBytes
  simp only [List.append_assoc, pointsToBytes_append, unpack64_length, unpack32_length,
    ← pointsTo64_eq_pointsToBytes, ← pointsTo32_eq_pointsToBytes]
  have h16 : (g.metaPtr + BitVec.ofNat 64 8) + BitVec.ofNat 64 8 = g.metaPtr + 16#64 := by bv_arith
  have h24 : (g.metaPtr + 16#64) + BitVec.ofNat 64 8 = g.metaPtr + 24#64 := by bv_arith
  have h28 : (g.metaPtr + 24#64) + BitVec.ofNat 64 4 = g.metaPtr + 28#64 := by bv_arith
  have h32 : (g.metaPtr + 28#64) + BitVec.ofNat 64 4 = g.metaPtr + 32#64 := by bv_arith
  rw [show BitVec.ofNat 64 8 = 8#64 from rfl, h16, h24, h28, h32]

/-- Actual kept-group commit, arbitrary exclusive failures, original saved-frame
restores and RET. All resources outside the updated metadata are retained. -/
theorem nontrivial_commit [RlpTierCHeapPlaced]
    (fuel : Nat) (hFuel : fuel ≤ 6) (g : GroupDesc) (self32 : BitVec 32)
    (s0 s : State) (Rest : SepProp)
    (hpc : s.pc = tierCNfPl23.base + 0x474#64) (hrun : s.status = .Running)
    (h19 : s.readReg64 .x19 = g.metaPtr) (h1 : s.readReg32 .x1 = self32)
    (hal : MemWidth.isAligned .W32 (g.metaPtr + 28#64) = true)
    (hsp : s.sp = s0.sp - 32#64) (hal0 : s0.spAligned = true)
    (hproc : MallocngProcPreserved s0 s) (hbrk : s.brk = s0.brk)
    (hperm : s.mem.perm = s0.mem.perm) (hcs : Cs21Preserved s0 s) :
    SepWP (tierCNfPC23.rebase tierCNfPl23.base (fun _ => none)) (s0.readReg64 .lr) s
      ((g.metaPtr ↦ₛ g.metaBytes) ∗ stackFrameAt (s0.sp - 32#64) (32 * fuel) ∗
        nfStackSaved s0.sp s0 ∗ Rest)
      (sepPost (fun sf => sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧
        sf.physMemAvail = s.physMemAvail ∧ sf.mem.perm = s0.mem.perm ∧
        sf.brk = s0.brk ∧ MallocngProcPreserved s0 sf ∧
        sf.readReg64 .x0 = 0#64 ∧ sf.readReg64 .x1 = 0#64)
        (stackFrameAt s0.sp (32 * (fuel + 1)) ∗
          (g.metaPtr ↦ₛ { g with freedMask := g.freedMask ||| self32 }.metaBytes) ∗ Rest)) := by
  wp_step
  rw [metaBytes_eq_cells g]
  let CellRest := (g.metaPtr ↦₆₄ g.prev) ∗ ((g.metaPtr + 8#64) ↦₆₄ g.next) ∗
    ((g.metaPtr + 16#64) ↦₆₄ g.mem) ∗ ((g.metaPtr + 24#64) ↦₃₂ g.availMask) ∗
    ((g.metaPtr + 32#64) ↦₆₄ g.packedWord) ∗
    stackFrameAt (s0.sp - 32#64) (32 * fuel) ∗ nfStackSaved s0.sp s0 ∗ Rest
  apply SepWP.weaken_pre (P' := ((g.metaPtr + 28#64) ↦₃₂ g.freedMask) ∗ CellRest) (by dsimp only [CellRest]; sep_entail)
  refine SepWP.seq (sepWP_nf_or32_loop_478 (oldVal := g.freedMask) rfl hal (_ + 1) _ (Nat.lt_succ_self _)
    (by simp [arm64_norm]) (by simp [arm64_norm, hrun])
    (by simp [arm64_norm, h19]) (by simpa [arm64_norm] using h1) hproc
    (by simpa only [Cs21Preserved, arm64_norm] using hcs)) ?_
  rintro sm Qm hpcm hrunm ⟨hspm, hbrkm, hpermm, hprocm, hcsm, h0m, h1m, hQm, hphysm⟩
  apply SepWP.weaken_pre hQm
  have hMeta := metaBytes_eq_cells { g with freedMask := g.freedMask ||| self32 }
  dsimp only at hMeta
  refine SepWP.weaken_pre ?_ (SepWP.mono (nontrivial_epilogue rfl hFuel hpcm hrunm
    (hspm.trans (by simpa [arm64_norm] using hsp)) hal0 hprocm
    (hbrkm.trans (by simpa [arm64_norm] using hbrk))
    (hpermm.trans (by simpa [arm64_norm] using hperm)) hcsm
    ((g.metaPtr ↦ₛ { g with freedMask := g.freedMask ||| self32 }.metaBytes) ∗ Rest)) ?_)
  · dsimp only [CellRest]
    rw [hMeta]
    sep_entail
  · rintro sf Q _ _ ⟨⟨hspf, hcsf, hphysf, hpermf, hbrkf, hprocf, h0f, h1f⟩, hQ⟩
    exact ⟨⟨hspf, hcsf, hphysf.trans (by simpa [arm64_norm] using hphysm),
      hpermf, hbrkf, hprocf, h0f.trans h0m, h1f.trans h1m⟩, hQ⟩

end CaseStudies.AlloyRlp.Proofs.TierCFree
