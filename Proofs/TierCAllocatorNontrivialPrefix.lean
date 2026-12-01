/-
Copyright 2026 Google LLC
All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0").
Derived from VerifiedLibraries/Mallocng/Proofs/PlacedNontrivialFreeProof.lean.
-/
module
public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorNontrivialCommit

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.TierCFree
open Arm64 Arm64.Obj ProofLib
open VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs
arm64_proof_prelude
set_option maxHeartbeats 2000000
set_option Elab.async false

private theorem prologue_packedWord_props (g : GroupDesc) (hLast : g.lastIdx ≤ 31) (hSc : g.sc < 64) :
    ((g.packedWord.truncate 8).zeroExtend 32) &&& 0x1f#32 = BitVec.ofNat 32 g.lastIdx ∧
    ((g.packedWord.truncate 8).zeroExtend 64) &&& 0x1f#64 = BitVec.ofNat 64 g.lastIdx ∧
    (((g.packedWord.truncate 16).zeroExtend 64) >>> 6) &&& 0x3f#64 = BitVec.ofNat 64 g.sc := by
  unfold GroupDesc.packedWord
  have h1 :
      ∀ a b c : BitVec 64,
        (((((a &&& 0x1f#64) ||| (1#64 <<< 5) ||| ((b &&& 0x3f#64) <<< 6) ||| (c <<< 12)).truncate 8).zeroExtend 32) &&&
          0x1f#32) = (a &&& 0x1f#64).truncate 32 := by
    intro a b c; bv_robdd
  have h2 :
      ∀ a b c : BitVec 64,
        (((((a &&& 0x1f#64) ||| (1#64 <<< 5) ||| ((b &&& 0x3f#64) <<< 6) ||| (c <<< 12)).truncate 8).zeroExtend 64) &&&
          0x1f#64) = a &&& 0x1f#64 := by
    intro a b c; bv_robdd
  have h3 :
      ∀ a b c : BitVec 64,
        ((((((a &&& 0x1f#64) ||| (1#64 <<< 5) ||| ((b &&& 0x3f#64) <<< 6) ||| (c <<< 12)).truncate 16).zeroExtend 64) >>> 6) &&&
          0x3f#64) = b &&& 0x3f#64 := by
    intro a b c; bv_robdd
  rw [h1, h2, h3]
  have hL : (BitVec.ofNat 64 g.lastIdx).ult 32#64 = true := by
    rw [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat]; change g.lastIdx % 2 ^ 64 < 32; omega
  have hS : (BitVec.ofNat 64 g.sc).ult 64#64 = true := by
    rw [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat]; change g.sc % 2 ^ 64 < 64; omega
  rw [show BitVec.ofNat 32 g.lastIdx = (BitVec.ofNat 64 g.lastIdx).truncate 32 by bv_omega]
  exact ⟨by revert hL; bv_robdd, by revert hL; bv_robdd, by revert hS; bv_robdd⟩

private theorem lsl32_fin :
    ∀ k : Fin 32,
      (BitVec.ofNat 64 k.val).truncate 32 = BitVec.ofNat 32 k.val ∧
      (1#32 <<< ((BitVec.ofNat 32 k.val).toNat % 32)) = 1#32 <<< k.val ∧
      (1#32 <<< ((BitVec.ofNat 32 k.val % 32#32).toNat)) = 1#32 <<< k.val ∧
      (1#32 <<< ((BitVec.ofNat 32 k.val &&& 31#32).toNat)) = 1#32 <<< k.val ∧
      (2#32 <<< ((BitVec.ofNat 32 k.val).toNat % 32)) = 2#32 <<< k.val ∧
      (2#32 <<< ((BitVec.ofNat 32 k.val % 32#32).toNat)) = 2#32 <<< k.val ∧
      (2#32 <<< ((BitVec.ofNat 32 k.val &&& 31#32).toNat)) = 2#32 <<< k.val := by
  decide

theorem step_ldr8_64_fast {prog : Program} {target_pc : BitVec 64}
    {s : State} {P : SepProp} {post : State → SepProp → Prop} {oom : State → SepProp}
    (pc pc' : BitVec 64) {rt : Reg} {addr : AddrMode}
    (ea : BitVec 64) (v : BitVec 64)
    (hpc : s.pc = pc) (hrun : s.status = .Running)
    (hfetch : prog.fetch pc = some (.ldr .W32 .B8 false rt addr))
    (hsp : checkAddrSPAligned s addr = true)
    (haddr : evalAddrMode s addr = (ea, none))
    (hload : SepLoad64 ea P v)
    (hpc' : pc + 4#64 = pc')
    (hnext : SepWP prog target_pc ((s.writeReg .W32 rt ((v.truncate 8).zeroExtend 64)).setPC pc') P post oom) :
    SepWP prog target_pc s P post oom :=
  SepWP.step_ldr8_64 hpc hrun hfetch hsp haddr hload
    (by dsimp only [applyWriteback]; exact congrArg ((s.writeReg .W32 rt ((v.truncate 8).zeroExtend 64)).setPC ·) hpc')
    hnext

theorem step_ldr16_fast {prog : Program} {target_pc : BitVec 64}
    {s : State} {P : SepProp} {post : State → SepProp → Prop} {oom : State → SepProp}
    (pc pc' : BitVec 64) {rt : Reg} {addr : AddrMode}
    (ea : BitVec 64) (v : BitVec 16)
    (hpc : s.pc = pc) (hrun : s.status = .Running)
    (hfetch : prog.fetch pc = some (.ldr .W32 .H16 false rt addr))
    (hsp : checkAddrSPAligned s addr = true)
    (haddr : evalAddrMode s addr = (ea, none))
    (hload : SepLoad16 ea P v)
    (hpc' : pc + 4#64 = pc')
    (hnext : SepWP prog target_pc ((s.writeReg .W32 rt (v.zeroExtend 64)).setPC pc') P post oom) :
    SepWP prog target_pc s P post oom :=
  SepWP.step_ldr16 hpc hrun hfetch hsp haddr hload
    (by dsimp only [applyWriteback]; exact congrArg ((s.writeReg .W32 rt (v.zeroExtend 64)).setPC ·) hpc')
    hnext

theorem pointsTo64_focus16 (a v : BitVec 64) :
    ∃ Rest16 : SepProp, (a ↦₆₄ v) = ((a ↦₁₆ v.truncate 16) ∗ Rest16) := by
  refine ⟨((a + 2#64) ↦₁₆ v.extractLsb' 16 16) ∗
    ((a + 4#64) ↦₁₆ v.extractLsb' 32 16) ∗
    ((a + 6#64) ↦₁₆ v.extractLsb' 48 16), ?_⟩
  rw [pointsTo64_split16]
  have h0 : v.extractLsb' 0 16 = v.truncate 16 := by bv_robdd
  rw [h0]

/-- Actual nontrivial_free prologue, packed metadata reads and not-all-free
branch. The metadata is borrowed and the original 32-byte saved frame retained. -/
theorem nontrivial_prefix [RlpTierCHeapPlaced]
    (fuel : Nat) (hFuel : fuel ≤ 6) (s0 : State) (g : GroupDesc) (idx : Nat)
    (hLast : g.lastIdx ≤ 31) (hSc : g.sc < 64) (hIdx : idx ≤ 31)
    (hNotAll : (g.availMask ||| g.freedMask) + (1#32 <<< idx) ≠ (2#32 <<< g.lastIdx) - 1#32)
    (hpc : s0.pc = tierCNfPl23.base) (hrun : s0.status = .Running)
    (hal : s0.spAligned = true)
    (h0 : s0.readReg64 .x0 = g.metaPtr) (h1 : s0.readReg64 .x1 = BitVec.ofNat 64 idx) :
    SepWP (tierCNfPC23.rebase tierCNfPl23.base (fun _ => none)) (tierCNfPl23.base + 0x50#64) s0
      ((g.metaPtr ↦ₛ g.metaBytes) ∗ stackFrameAt s0.sp (32 * (fuel + 1)))
      (sepPost (fun sf => sf.sp = s0.sp - 32#64 ∧ sf.spAligned = true ∧
        sf.physMemAvail = s0.physMemAvail ∧ sf.mem.perm = s0.mem.perm ∧
        sf.brk = s0.brk ∧ MallocngProcPreserved s0 sf ∧ Cs21Preserved s0 sf ∧
        sf.readReg64 .x19 = g.metaPtr ∧ sf.readReg32 .x1 = 1#32 <<< idx ∧
        sf.readReg32 .x3 = g.freedMask ||| g.availMask ∧
        sf.readReg64 .x0 = BitVec.ofNat 64 g.sc)
        ((g.metaPtr ↦ₛ g.metaBytes) ∗ stackFrameAt (s0.sp - 32#64) (32 * fuel) ∗
          nfStackSaved s0.sp s0)) := by
  obtain ⟨hLow32, hLow64, hSc64⟩ := prologue_packedWord_props g hLast hSc
  have hIdxShift := lsl32_fin ⟨idx, by omega⟩
  have hLastShift := lsl32_fin ⟨g.lastIdx, by omega⟩
  dsimp only at hIdxShift hLastShift
  rw [stackFrameAt_succ_split s0.sp fuel hFuel]
  cells_unfold
  repeat' (apply SepWP.exists_elim; intro)
  simp only [Reg.x0, Reg.x1] at h0 h1
  wp_stp64_perm m1 hm1
  wp_steps 2
  wp_stp64_perm m2 hm2
  wp_steps 3
  rw [metaBytes_eq_cells g]
  apply step_ldr8_64_fast (tierCNfPl23.base + 0x1c#64) (tierCNfPl23.base + 0x20#64)
    (g.metaPtr + 32#64) g.packedWord
  · simp [arm64_norm]
  · simp [arm64_norm, hrun]
  · wp_close_fetch_cl
  · rfl
  · simp [evalAddrMode, arm64_norm]
  · wp_sep_access_fast
  · bv_omega
  wp_steps 3
  obtain ⟨R16, hS16⟩ := pointsTo64_focus16 (g.metaPtr + 32#64) g.packedWord
  rw [hS16]
  apply step_ldr16_fast (tierCNfPl23.base + 0x2c#64) (tierCNfPl23.base + 0x30#64)
    (g.metaPtr + 32#64) (g.packedWord.truncate 16)
  · simp [arm64_norm]
  · simp [arm64_norm, hrun]
  · wp_close_fetch_cl
  · rfl
  · simp [evalAddrMode, arm64_norm]
  · wp_sep_access_fast
  · bv_omega
  rw [← hS16, ← metaBytes_eq_cells g]
  wp_steps 8
  wp_if heq
  · exfalso
    apply hNotAll
    have hLastMod : g.lastIdx % 32 = g.lastIdx := Nat.mod_eq_of_lt (by omega)
    simp [arm64_norm, hLow64, hLastMod, hLastShift.1] at heq
    rw [BitVec.add_comm, BitVec.or_comm]
    exact heq
  · apply SepWP.done (by simp [arm64_norm]) (by simp [arm64_norm, hrun])
    refine ⟨⟨by simp [arm64_norm], ?_, rfl, hm2.trans hm1, rfl,
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
      (by simp [Cs21Preserved, arm64_norm, calleeSavedVRegs]),
      by simp [arm64_norm], by simp [arm64_norm], by simp [arm64_norm],
      by simp [arm64_norm, hSc64]⟩, ?_⟩
    · simpa [State.spAligned, arm64_norm] using spAligned_sub32 hal
    · unfold nfStackSaved
      sep_entail

end CaseStudies.AlloyRlp.Proofs.TierCFree
