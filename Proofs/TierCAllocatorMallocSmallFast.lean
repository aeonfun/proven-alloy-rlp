module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorMallocSmallPrepare
import VerifiedLibraries.Mallocng.Proofs.PlacedMallocImplStage2

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib ProofLib.ProgramReflection ProofLib.GenPlacedFetches
open VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
set_option Elab.async false

abbrev tierCFastMpl [RlpTierCHeapPlaced] := nestedMpl

gen_block_fetches tierCFast 27 alloyRlpTierCHeapMultiLib RlpTierCHeapPlaced 278 rebase rho sub [336 → 412]
gen_placed_odd_sites tierCFastPC27 tierCFastLib27 tierCFastTree27
  tierCFast27_code_eq tierCFast27_tree_size
  via_placement tierCFastPl27 tierCFastPlaceable27 [372 → 372]

@[simp, arm64_norm, wp_norm] theorem tierCFast_debruijn [RlpTierCHeapPlaced] :
    tierCFastPl27.ρ "debruijn32.4681 [musl_heap]" = tierCEnframeStoreAddrs.debruijnFree := by
  have hl : lookupBlockSym "debruijn32.4681 [musl_heap]" alloyRlpTierCHeapMultiLib.blocks = none := by decide
  simp only [tierCFastPl27, MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, hl]
  rfl

@[simp, arm64_norm, wp_norm] theorem tierCFast_context [RlpTierCHeapPlaced] :
    tierCFastPl27.ρ "__malloc_context" = tierCEnframeStoreAddrs.ctx := by
  have hl : lookupBlockSym "__malloc_context" alloyRlpTierCHeapMultiLib.blocks = none := by decide
  simp only [tierCFastPl27, MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, hl]
  rfl

@[simp, arm64_norm, wp_norm] theorem tierCFast_lock [RlpTierCHeapPlaced] :
    tierCFastPl27.ρ "__malloc_lock" = tierCEnframeStoreAddrs.lock := by
  have hl : lookupBlockSym "__malloc_lock" alloyRlpTierCHeapMultiLib.blocks = none := by decide
  simp only [tierCFastPl27, MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, hl]
  rfl

@[simp, arm64_norm] theorem tierCFastPC27_rebase_fetch_0x17c [RlpTierCHeapPlaced]
    (b : BitVec 64) (X : String → Option (State → State)) :
    (tierCFastPC27.rebase b X).fetch (b + 380#64) =
      some (.addSubImm .W64 .ADD .x25 .x25
        ((lo12Of tierCEnframeStoreAddrs.ctx).truncate 12) false) := by
  exact fetch_rebase_addLo12_of_placeable (w := 0x91000339#32) (r :=
    { off := 380, kind := .addLo12, sym := "__malloc_context" }) tierCFastPlaceable27
    (by rfl_kernel) rfl (Or.inr (by rfl_kernel))
    (hookAtOff?_rebase_of_placeable (b := b) (X := X)
      tierCFast27_code_eq tierCFast27_tree_size tierCFastPlaceable27 (by decide))
    (by rfl_kernel) rfl
    (by simpa only [tierCFast_context] using
      (blk_target_ext_zero (lib := tierCFastLib27) (pl := tierCFastPl27)
        (r := { off := 380, kind := .addLo12, sym := "__malloc_context" })
        (sym := "__malloc_context") rfl (by rfl_kernel) rfl)) rfl rfl

@[simp, arm64_norm] theorem tierCFastPC27_rebase_fetch_0x19c [RlpTierCHeapPlaced]
    (b : BitVec 64) (X : String → Option (State → State)) :
    (tierCFastPC27.rebase b X).fetch (b + 412#64) =
      some (.addSubImm .W64 .ADD .x0 .x24
        ((lo12Of tierCEnframeStoreAddrs.lock).truncate 12) false) := by
  exact fetch_rebase_addLo12_of_placeable (w := 0x91000300#32) (r :=
    { off := 412, kind := .addLo12, sym := "__malloc_lock" }) tierCFastPlaceable27
    (by rfl_kernel) rfl (Or.inr (by rfl_kernel))
    (hookAtOff?_rebase_of_placeable (b := b) (X := X)
      tierCFast27_code_eq tierCFast27_tree_size tierCFastPlaceable27 (by decide))
    (by rfl_kernel) rfl
    (by simpa only [tierCFast_lock] using
      (blk_target_ext_zero (lib := tierCFastLib27) (pl := tierCFastPl27)
        (r := { off := 412, kind := .addLo12, sym := "__malloc_lock" })
        (sym := "__malloc_lock") rfl (by rfl_kernel) rfl)) rfl rfl

private theorem tryAvail_bv_props {av : BitVec 32} (hAvNe : av ≠ 0#32) :
    let iso := (-av) &&& av
    let hashIdx := ((iso * 0x076be629#32) >>> 27).toNat
    hashIdx < 32 ∧
    BitVec.zeroExtend 64
      ((0#32 + (0#32 - (0#32 - av &&& av) &&& (0#32 - av &&& av)) * 0x076be629#32) >>> 27) =
      BitVec.ofNat 64 hashIdx ∧
    BitVec.truncate 32 (BitVec.zeroExtend 64 av - BitVec.zeroExtend 64 (0#32 - av &&& av)) =
      av - iso ∧
    (∀ b : BitVec 8, (BitVec.ofNat 64 b.toNat) &&& 255#64 = BitVec.ofNat 64 b.toNat) := by
  dsimp only
  obtain ⟨_, _, hHashLt, _, hNegIso, _, _, _⟩ := ctz32DeBruijn_spec hAvNe
  have hSub0 : ∀ x : BitVec 32, 0#32 - x = -x := BitVec.zero_sub
  have hZ : BitVec.zeroExtend 64
      ((0#32 + (0#32 - (0#32 - av &&& av) &&& (0#32 - av &&& av)) * 0x076be629#32) >>> 27) =
      BitVec.ofNat 64 ((((-av) &&& av) * 0x076be629#32) >>> 27).toNat := by
    rw [hSub0 av, hSub0 ((-av) &&& av), BitVec.zero_add, hNegIso]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  have hTrSub : BitVec.truncate 32 (BitVec.zeroExtend 64 av - BitVec.zeroExtend 64 (0#32 - av &&& av)) =
      av - ((-av) &&& av) := by
    rw [hSub0 av]
    bv_bits
  have hB : ∀ b : BitVec 8, (BitVec.ofNat 64 b.toNat) &&& 255#64 = BitVec.ofNat 64 b.toNat := by
    intro b
    apply BitVec.eq_of_toNat_eq
    have hb := b.isLt
    simp only [BitVec.toNat_and, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega)]
    change b.toNat &&& (2 ^ 8 - 1) = b.toNat
    rw [Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_eq_of_lt hb
  exact ⟨hHashLt, hZ, hTrSub, hB⟩

theorem tierCAllocatorVm_malloc_fast_pop [RlpTierCHeapPlaced] 
    {metaPtr : BitVec 64} (hMetaNe : metaPtr ≠ 0#64)
    {metaBs ctxBs debBs : List (BitVec 8)}
    (hmLen : metaBs.length = 40) (hCtxLen : ctxBs.length = 928) (hDebLen : debBs.length = 32)
    {av mmc : BitVec 32} (hAvNe : av ≠ 0#32)
    (hPkAv : pack32 (metaBs.getD 24 0#8) (metaBs.getD 25 0#8) (metaBs.getD 26 0#8) (metaBs.getD 27 0#8) = av)
    (hPkMmc : pack32 (ctxBs.getD 12 0#8) (ctxBs.getD 13 0#8) (ctxBs.getD 14 0#8) (ctxBs.getD 15 0#8) = mmc)
    {F : SepProp} {s0 s : State}
    (hpc : s.pc = tierCFastPl27.base + 336#64) (hrun : s.status = .Running)
    (hProc : MallocngProcPreserved s0 s) (hcsHi : MallocImplUntouchedCS s0 s)
    (hx22 : s.readReg64 (.gpr 22#5) = metaPtr)
    (hx24 : s.readReg64 (.gpr 24#5) = pageOf tierCEnframeStoreAddrs.lock)
    (hx25 : s.readReg64 (.gpr 25#5) = pageOf tierCEnframeStoreAddrs.ctx) :
    SepWP (tierCFastPC27.rebase tierCFastPl27.base (fun _ => none)) (tierCFastPl27.base + 416#64) s
      ((metaPtr ↦ₛ metaBs) ∗ (tierCEnframeStoreAddrs.ctx ↦ₛ ctxBs) ∗
        (tierCEnframeStoreAddrs.debruijnFree ↦ᵣ debBs) ∗ F)
      (fun sf Q => sf.sp = s.sp ∧ sf.brk = s.brk ∧ sf.mem.perm = s.mem.perm ∧
        sf.physMemAvail = s.physMemAvail ∧
        MallocngProcPreserved s0 sf ∧ MallocImplUntouchedCS s0 sf ∧
        sf.readReg64 .x0 = tierCEnframeStoreAddrs.lock ∧
        sf.readReg64 .x19 = BitVec.zeroExtend 64 mmc ∧
        sf.readReg64 .x20 = s.readReg64 .x20 ∧
        sf.readReg64 .x21 = BitVec.ofNat 64 (debBs.getD (((((-av) &&& av) * 0x076be629#32) >>> 27).toNat) 0#8).toNat ∧
        sf.readReg64 .x22 = metaPtr ∧
        sf.readReg64 .x23 = BitVec.ofNat 64 (debBs.getD (((((-av) &&& av) * 0x076be629#32) >>> 27).toNat) 0#8).toNat ∧
        (Q ⊢ (metaPtr ↦ₛ ByteSlice.write32 metaBs 24 (av - ((-av) &&& av))) ∗
          (tierCEnframeStoreAddrs.ctx ↦ₛ ctxBs) ∗ (tierCEnframeStoreAddrs.debruijnFree ↦ᵣ debBs) ∗ F)) := by
  skip
  wp_step
  wp_if hCbz
  · exfalso
    simp [hMetaNe] at hCbz
  · wp_step
    try rw [hPkAv]
    wp_steps 3
    wp_if hAvZero
    · exfalso
      exact (ctz32DeBruijn_spec hAvNe).1 hAvZero
    ·
      obtain ⟨hHashLt, _, _, hAnd255⟩ := tryAvail_bv_props hAvNe
      obtain ⟨_, _, _, _, hNegIso, _, _, _⟩ := ctz32DeBruijn_spec hAvNe
      have hHashZ : BitVec.zeroExtend 64 ((((-av) &&& av) * 0x076be629#32) >>> 27) =
          BitVec.ofNat 64 ((((-av) &&& av) * 0x076be629#32) >>> 27).toNat := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      generalize hHashEq : ((((-av) &&& av) * 0x076be629#32) >>> 27).toNat = hashIdx at hHashLt hHashZ
      have hZHash : BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 hashIdx)) =
          BitVec.ofNat 64 hashIdx := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
        have h32 : hashIdx < 2 ^ 32 := Nat.lt_trans hHashLt (by decide : 32 < 2 ^ 32)
        have h64 : hashIdx < 2 ^ 64 := Nat.lt_trans hHashLt (by decide : 32 < 2 ^ 64)
        rw [Nat.mod_eq_of_lt h64, Nat.mod_eq_of_lt h32, Nat.mod_eq_of_lt h64]
      refine SepWP.seq (mid := tierCFastPl27.base + 392#64)
        (Mid := fun s_m Pm =>
          (s_m.sp = s.sp ∧ s_m.brk = s.brk ∧ s_m.physMemAvail = s.physMemAvail ∧ s_m.mem = s.mem ∧
           MallocngProcPreserved s0 s_m ∧ MallocImplUntouchedCS s0 s_m ∧
           s_m.readReg32 (.gpr 0#5) = ((-av) &&& av) * 0x076be629#32 ∧
           s_m.readReg32 (.gpr 1#5) = av - ((-av) &&& av) ∧
           s_m.readReg64 (.gpr 3#5) = tierCEnframeStoreAddrs.debruijnFree ∧
           s_m.readReg64 (.gpr 20#5) = s.readReg64 (.gpr 20#5) ∧
           s_m.readReg64 (.gpr 22#5) = metaPtr ∧
           s_m.readReg64 (.gpr 24#5) = pageOf tierCEnframeStoreAddrs.lock ∧
           s_m.readReg64 (.gpr 25#5) = tierCEnframeStoreAddrs.ctx) ∧
          (Pm ⊢ (metaPtr ↦ₛ metaBs) ∗ (tierCEnframeStoreAddrs.ctx ↦ₛ ctxBs) ∗ (tierCEnframeStoreAddrs.debruijnFree ↦ᵣ debBs) ∗ F)) ?_ ?_
      · skip
        wp_steps
        apply SepWP.done
        · simp
        · simp [hrun]
        · refine ⟨⟨by simp, rfl, rfl, rfl,
            by repeat (first | apply procPres_setPC | apply procPres_advancePC | apply procPres_setPState | apply procPres_writeReg64 | apply procPres_writeReg32); exact hProc,
            untouchedCS_step hcsHi (by first | rfl | simp [arm64_norm]) (by first | rfl | simp [arm64_norm])
              (by first | rfl | simp [arm64_norm]) (by first | rfl | simp [calleeSavedVRegs, arm64_norm]),
            by simp only [arm64_norm, BitVec.zero_sub, BitVec.zero_add, hNegIso],
            by simp only [arm64_norm, BitVec.zero_sub],
            by simp [arm64_norm],
            by first | rfl | simp [arm64_norm],
            by first | exact hx22 | simpa [arm64_norm] using hx22,
            by first | exact hx24 | simpa [arm64_norm] using hx24,
            by first | simp [arm64_norm] | simp [arm64_norm, hx25]⟩, Entails.refl _⟩
      · rintro s_m Pm hpc_m hrun_m ⟨⟨hsp_m, hbrk_m, hphys_m, hmem_m, hProc_m, hcs_m, hx0_m, hx1_m, hx3_m, hx20_m, hx22_m, hx24_m, hx25_m⟩, hPm⟩
        skip
        apply SepWP.weaken_pre hPm
        apply step_str32_perm_kf
        · exact hpc_m
        · exact hrun_m
        · simp only [arm64_norm]; rfl
        · rfl
        · simp only [evalAddrMode, hx22_m]; rfl
        · exact hx1_m
        · wp_sep_access
        · wp_norm_lhs
        intro m_w hm_w _hkf
        have hPerm1 : m_w.perm = s.mem.perm := hm_w.trans (congrArg Memory.perm hmem_m)
        refine SepWP.step_ldr32
          rfl
          (by simp [hrun_m])
          (by simp only [arm64_norm]; rfl)
          rfl
          (ea := tierCEnframeStoreAddrs.ctx + 12#64) (wb := none)
          (by change (s_m.readReg64 (.gpr 25#5) + 12#64, none) = (tierCEnframeStoreAddrs.ctx + 12#64, none); rw [hx25_m])
          (SepLoad32.right ((SepLoad32.of_pointsToBytes (off := 12) rfl (by rw [hCtxLen]; decide) rfl).congr_val hPkMmc))
          (by wp_norm_lhs) ?_
        wp_step
        refine SepWP.seq (mid := tierCFastPl27.base + 404#64)
          (Mid := fun s1 P1 =>
            (s1.sp = s.sp ∧ s1.brk = s.brk ∧ s1.physMemAvail = s.physMemAvail ∧ s1.mem = m_w ∧
             MallocngProcPreserved s0 s1 ∧ MallocImplUntouchedCS s0 s1 ∧
             s1.readReg64 (.gpr 0#5) = BitVec.ofNat 64 hashIdx ∧
             s1.readReg64 (.gpr 3#5) = tierCEnframeStoreAddrs.debruijnFree ∧
             s1.readReg64 (.gpr 19#5) = BitVec.zeroExtend 64 mmc ∧
             s1.readReg64 (.gpr 20#5) = s.readReg64 (.gpr 20#5) ∧
             s1.readReg64 (.gpr 22#5) = metaPtr ∧
             s1.readReg64 (.gpr 24#5) = pageOf tierCEnframeStoreAddrs.lock) ∧
            (P1 ⊢ (tierCEnframeStoreAddrs.debruijnFree ↦ᵣ debBs) ∗
              ((metaPtr ↦ₛ ByteSlice.write32 metaBs 24 (av - ((-av) &&& av))) ∗
               (tierCEnframeStoreAddrs.ctx ↦ₛ ctxBs) ∗ F))) ?_ ?_
        · apply SepWP.done
          · skip; simp
          · simp [hrun_m]
          · refine ⟨⟨by simp [hsp_m], hbrk_m, hphys_m, rfl,
              by repeat (first | apply procPres_setMem | apply procPres_setPC | apply procPres_advancePC | apply procPres_setPState | apply procPres_writeReg64 | apply procPres_writeReg32); exact hProc_m,
              untouchedCS_step hcs_m (by first | rfl | simp [arm64_norm]) (by first | rfl | simp [arm64_norm])
                (by first | rfl | simp [arm64_norm]) (by first | rfl | simp [calleeSavedVRegs, arm64_norm]),
              by dsimp only [State.readReg32] at hx0_m; simp only [arm64_norm, hx0_m]; exact hHashZ,
              by simpa [arm64_norm] using hx3_m,
              by simp only [arm64_norm],
              by simpa [arm64_norm] using hx20_m,
              by simpa [arm64_norm] using hx22_m,
              by simpa [arm64_norm] using hx24_m⟩, ?_⟩
            refine Entails.of_eq ?_
            generalize (metaPtr ↦ₛ ByteSlice.write32 metaBs 24 (av - ((-av) &&& av))) = pM,
              (tierCEnframeStoreAddrs.ctx ↦ₛ ctxBs) = pCtx,
              (tierCEnframeStoreAddrs.debruijnFree ↦ᵣ debBs) = pDeb
            ac_rfl
        · rintro s1 P1 hpc1 hrun1 ⟨⟨hsp1, hbrk1, hphys1, hmem1, hProc1, hcs1, hx0_1, hx3_1, hx19_1, hx20_1, hx22_1, hx24_1⟩, hP1⟩
          apply SepWP.weaken_pre hP1
          have hAndIdx : (BitVec.ofNat 64 (debBs.getD hashIdx 0#8).toNat) &&& 255#64 =
              BitVec.ofNat 64 (debBs.getD hashIdx 0#8).toNat := hAnd255 (debBs.getD hashIdx 0#8)
          generalize hIdxEq : (debBs.getD hashIdx 0#8).toNat = idx at hAndIdx
          refine SepWP.step_ldr8
            (s' := (s1.writeReg64 (.gpr 23#5) (BitVec.ofNat 64 idx)).setPC (tierCFastPl27.base + 408#64))
            hpc1 hrun1 (by skip; simp only [arm64_norm]; rfl) rfl
            (ea := tierCEnframeStoreAddrs.debruijnFree + BitVec.ofNat 64 hashIdx) (wb := none)
            (by simp only [evalAddrMode, extendVal, hx3_1, hx0_1]; rw [hZHash, BitVec.shiftLeft_zero])
            (SepLoad8.of_pointsToBytesRO rfl (Nat.succ_le_of_lt (hDebLen.symm ▸ hHashLt)) rfl)
            (by skip; rw [applyWriteback, writeReg_W32_zext8, hIdxEq, BitVec.add_assoc]; rfl) ?_
          skip
          wp_steps 2
          have hRest :
              ((tierCEnframeStoreAddrs.debruijnFree ↦ᵣ debBs) ∗
               ((metaPtr ↦ₛ ByteSlice.write32 metaBs 24 (av - ((-av) &&& av))) ∗
                (tierCEnframeStoreAddrs.ctx ↦ₛ ctxBs) ∗ F)) =
              ((metaPtr ↦ₛ ByteSlice.write32 metaBs 24 (av - ((-av) &&& av))) ∗
               (tierCEnframeStoreAddrs.ctx ↦ₛ ctxBs) ∗ (tierCEnframeStoreAddrs.debruijnFree ↦ᵣ debBs) ∗ F) := by
            generalize (metaPtr ↦ₛ ByteSlice.write32 metaBs 24 (av - ((-av) &&& av))) = pM,
              (tierCEnframeStoreAddrs.ctx ↦ₛ ctxBs) = pCtx,
              (tierCEnframeStoreAddrs.debruijnFree ↦ᵣ debBs) = pDeb
            ac_rfl
          rw [hRest]
          apply SepWP.done
          · rfl
          · simp [hrun1]
          · refine ⟨by simp [hsp1], hbrk1, ?_, hphys1,
              (by repeat (first | apply procPres_setPC | apply procPres_advancePC | apply procPres_setPState | apply procPres_writeReg64 | apply procPres_writeReg32); exact hProc1),
              untouchedCS_step hcs1 (by simp) (by simp) (by simp) (by simp [calleeSavedVRegs]),
              by simp only [arm64_norm], by simpa using hx19_1, by simpa using hx20_1,
              by simp only [arm64_norm], by simpa using hx22_1,
              by simp only [arm64_norm], Entails.refl _⟩
            exact (congrArg Memory.perm hmem1).trans hPerm1

end CaseStudies.AlloyRlp.Proofs
