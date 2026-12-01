module
public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorReallocMremapCall
public import VerifiedLibraries.Mallocng.Proofs.PlacedReallocStage3

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.TierCRealloc
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs
arm64_proof_prelude
set_option maxHeartbeats 2000000
set_option Elab.async false

/-- The original non-fallback dispatch into the individual-mmap body. -/
theorem realloc_large_mremap_enter [RlpTierCHeapPlaced]
    (s0 : State) (g : GroupDesc) (idx : Nat) (p : BitVec 64) (oldSz newSz : Nat)
    (hsc : g.sc = 63) (hlo : 131051 < newSz) (hhi : newSz < 2^64)
    (hpc : s0.pc = tierCReallocPl31.base + 804#64) (hrun : s0.status = .Running)
    (hRegs : ReallocReadRegs g idx p oldSz (BitVec.ofNat 64 newSz) s0)
    (h2 : s0.readReg64 .x2 = 131051#64) :
    SepWP (tierCReallocPC31.rebase tierCReallocPl31.base (fun _ => none))
      (tierCReallocPl31.base + 816#64) s0 emp
      (sepPost (fun sf => ReallocReadPres s0 sf ∧
        ReallocReadRegs g idx p oldSz (BitVec.ofNat 64 newSz) sf) emp) := by
  have hCmp : (BitVec.ofNat 64 newSz).ule 131051#64 = false := by
    simp only [BitVec.ule, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hhi, decide_eq_false_iff_not]
    omega
  rcases hRegs with ⟨h0, h1, h3, h4, h5, h6, h7, h19, h20, h21, h22, h23, h24⟩
  have h6' : s0.readReg32 .x6 = 63#32 := by simp only [State.readReg32, h6, hsc]; rfl
  unfold ReallocReadPres ReallocReadRegs ReallocUntouchedCS MallocngProcPreserved
  wp_steps 3
  wp_done

theorem realloc_packed_sc63 (g : GroupDesc) (hlast : g.lastIdx ≤ 31)
    (hsc : g.sc = 63) (hmap : g.maplen < 2^52) :
    (((g.packedWord.extractLsb' 0 16).zeroExtend 64 &&& 17317308141504#64).truncate 32) = 0xfc0#32 := by
  have he : ∀ x : BitVec 16,
      (x.zeroExtend 64 &&& 17317308141504#64).truncate 32 = x.zeroExtend 32 &&& 0xfc0#32 := by
    intro x; bv_robdd
  rw [he]
  exact packedWord_sc63_mask g hlast hsc hmap

/-- Actual individual-mmap validation, offset/needed-page computation and
equal-size skip or argument setup for the real mremap BL. These original
instructions preserve every physical/memory/process resource. -/
theorem realloc_mremap_setup [RlpTierCHeapPlaced]
    (s0 : State) (g : GroupDesc) (p : BitVec 64) (oldSz newSz : Nat)
    (hsc : g.sc = 63) (hlast : g.lastIdx ≤ 31)
    (hmap : g.maplen * 4096 ≤ 2^48)
    (hp : (g.slotStart 0).toNat ≤ p.toNat)
    (hsum : newSz + (p.toNat - (g.slotStart 0).toNat) + 4115 < 2^64)
    (hpc : s0.pc = tierCReallocPl31.base + 816#64) (hrun : s0.status = .Running)
    (hRegs : ReallocReadRegs g 0 p oldSz (BitVec.ofNat 64 newSz) s0) :
    let extra := p.toNat - (g.slotStart 0).toNat
    let needed := ((newSz + extra + 4115) / 4096) * 4096
    SepWP (tierCReallocPC31.rebase tierCReallocPl31.base (fun _ => none))
      (tierCReallocPl31.base + (if g.maplen * 4096 = needed then 860#64 else 988#64)) s0 emp
      (sepPost (fun sf => sf.sp = s0.sp ∧ sf.spAligned = s0.spAligned ∧
        sf.mem = s0.mem ∧ sf.physMemAvail = s0.physMemAvail ∧ sf.brk = s0.brk ∧
        MallocngProcPreserved s0 sf ∧ ReallocUntouchedCS s0 sf ∧
        sf.readReg64 .x0 = g.mem ∧ sf.readReg64 .x1 = BitVec.ofNat 64 (g.maplen * 4096) ∧
        sf.readReg64 .x19 = p ∧ sf.readReg64 .x20 = BitVec.ofNat 64 extra ∧
        sf.readReg64 .x21 = BitVec.ofNat 64 newSz ∧ sf.readReg64 .x22 = g.metaPtr ∧
        sf.readReg64 .x23 = p + BitVec.ofNat 64 oldSz ∧ sf.readReg64 .x24 = 0#64 ∧
        sf.readReg64 .x25 = BitVec.ofNat 64 (newSz + extra + 4115) ∧
        sf.readReg64 .x26 = BitVec.ofNat 64 needed ∧
        (g.maplen * 4096 ≠ needed → sf.readReg64 .x2 = BitVec.ofNat 64 needed ∧
          sf.readReg32 .x3 = 1#32)) emp) := by
  intro extra needed
  have hExtra : p - g.slotStart 0 = BitVec.ofNat 64 extra := by dsimp only [extra]; bv_omega
  have hPacked := realloc_packed_sc63 g hlast hsc (by omega)
  have hMapMask := packedWord_maplen_mask g hlast (by omega) hmap
  have hAdd : BitVec.ofNat 64 newSz + 4115#64 + BitVec.ofNat 64 extra =
      BitVec.ofNat 64 (newSz + extra + 4115) := by bv_omega
  have hNeedMask : BitVec.ofNat 64 (newSz + extra + 4115) &&& -4096#64 =
      BitVec.ofNat 64 needed := and_neg4096_eq_pageMul hsum
  have hNeedLt : needed < 2^64 := by dsimp only [needed]; omega
  rcases hRegs with ⟨h0, h1, h3, h4, h5, h6, h7, h19, h20, h21, h22, h23, h24⟩
  wp_steps 3
  by_cases he : g.maplen * 4096 = needed
  · have hCmp : (BitVec.ofNat 64 (g.maplen * 4096) == BitVec.ofNat 64 needed) = true := by simp [he]
    simp only [he, ↓reduceIte]
    unfold MallocngProcPreserved ReallocUntouchedCS
    wp_steps 8
    wp_done
  · have hCmp : (BitVec.ofNat 64 (g.maplen * 4096) == BitVec.ofNat 64 needed) = false := by
      apply beq_false_of_ne
      intro heq
      apply he
      have ht := congrArg BitVec.toNat heq
      simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : g.maplen * 4096 < 2^64),
        Nat.mod_eq_of_lt hNeedLt] using ht
    simp only [he, ↓reduceIte]
    unfold MallocngProcPreserved ReallocUntouchedCS
    wp_steps 10
    wp_done

end CaseStudies.AlloyRlp.Proofs.TierCRealloc
