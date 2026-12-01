module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawMallocLargeDecoderCall
public import VerifiedLibraries.Mallocng.Proofs.PlacedMallocImplStage2

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs
open ProofLib.ProgramReflection ProofLib.GenPlacedFetches

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
set_option Elab.async false

@[simp, arm64_norm] theorem raw_malloc_add_380_fetch [RlpRawPlaced]
    (b : BitVec 64) (X : String → Option (State → State)) :
    (rawPC27.rebase b X).fetch (b + 380#64) =
      some (.addSubImm .W64 .ADD (.gpr 25#5) (.gpr 25#5)
        ((lo12Of (rawPl27.ρ "__malloc_context")).truncate 12) false) := by
  exact fetch_rebase_addLo12_of_placeable
    (r := {off := 380, kind := .addLo12, sym := "__malloc_context"})
    (w := 0x91000339#32) rawPlaceable27 (by rfl_kernel) rfl
    (Or.inr (by rfl_kernel))
    (hookAtOff?_rebase_of_placeable (b := b) (X := X)
      raw27_code_eq raw27_tree_size rawPlaceable27 (by decide))
    (by rfl_kernel) rfl
    (blk_target_ext_zero (lib := rawLib27) (pl := rawPl27)
      (sym := "__malloc_context") rfl (by rfl_kernel) rfl) rfl rfl

@[simp, arm64_norm, wp_norm] theorem raw_malloc_debruijn_addr [RlpRawPlaced] :
    rawPl27.ρ "debruijn32.4681 [musl_heap]" = (rawAllocatorAddrs rawMpl).debruijnFree := by
  rw [raw_allocator_addrs]
  have hl : lookupBlockSym "debruijn32.4681 [musl_heap]" alloyRlpTierCHeapMultiLib.blocks = none := by decide
  simp [rawPl27, MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, hl,
    heapMallocngAddrs, mallocngAddrsOfPlacement]

attribute [local simp, arm64_norm, wp_norm] raw_malloc_context_addr raw_malloc_lock_addr

/-! The actual small-path availability test and free-slot claim. Both
zero-mask dispatch and nonzero-mask de Bruijn selection are proved, with
explicit continuations for the remaining real allocator blocks. Physical
budget/frame pointer survive the instructions independently of entry saves. -/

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

theorem raw_malloc_try_avail_nonnull [RlpRawPlaced]
    {framePtr : BitVec 64} {phys : Nat} {target : BitVec 64} {metaPtr : BitVec 64} (hMetaNe : metaPtr ≠ 0#64)
    {metaBs ctxBs debBs : List (BitVec 8)}
    (hmLen : metaBs.length = 40) (hCtxLen : ctxBs.length = 928) (hDebLen : debBs.length = 32)
    {av mmc : BitVec 32}
    (hPkAv : pack32 (metaBs.getD 24 0#8) (metaBs.getD 25 0#8) (metaBs.getD 26 0#8) (metaBs.getD 27 0#8) = av)
    (hPkMmc : pack32 (ctxBs.getD 12 0#8) (ctxBs.getD 13 0#8) (ctxBs.getD 14 0#8) (ctxBs.getD 15 0#8) = mmc)
    {F : SepProp} {s0 s : State}
    {post : State → SepProp → Prop} {oom : State → SepProp}
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl s.mem)
    (hpc : s.pc = rawPl27.base + 336#64) (hrun : s.status = .Running)
    (hProc : MallocngProcPreserved s0 s) (hcsHi : RawMallocEnframePreserved s0 s framePtr phys)
    (hx22 : s.readReg64 (.gpr 22#5) = metaPtr)
    (hx24 : s.readReg64 (.gpr 24#5) = pageOf (rawAllocatorAddrs rawMpl).lock)
    (hx25 : s.readReg64 (.gpr 25#5) = pageOf (rawAllocatorAddrs rawMpl).ctx)
    (hSlow : av = 0#32 → ∀ s' : State, s'.pc = rawPl27.base + 756#64 → s'.status = .Running →
      s'.sp = s.sp → s'.brk = s.brk → s'.mem = s.mem →
      MallocngProcPreserved s0 s' → RawMallocEnframePreserved s0 s' framePtr phys →
      s'.readReg64 (.gpr 19#5) = s.readReg64 (.gpr 19#5) →
      s'.readReg64 (.gpr 20#5) = s.readReg64 (.gpr 20#5) →
      s'.readReg64 (.gpr 24#5) = pageOf (rawAllocatorAddrs rawMpl).lock →
      s'.readReg64 (.gpr 25#5) = pageOf (rawAllocatorAddrs rawMpl).ctx →
      SepWP (rawPC27.rebase rawPl27.base (fun _ => none)) target s'
        ((metaPtr ↦ₛ metaBs) ∗ ((rawAllocatorAddrs rawMpl).ctx ↦ₛ ctxBs) ∗ ((rawAllocatorAddrs rawMpl).debruijnFree ↦ᵣ debBs) ∗ F) post oom)
    (hFast : ∀ (_hAvNe : av ≠ 0#32) (s_u : State),
      alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl s_u.mem →
      s_u.pc = rawPl27.base + 416#64 → s_u.status = .Running →
      s_u.sp = s.sp → s_u.brk = s.brk → s_u.mem.perm = s.mem.perm →
      MallocngProcPreserved s0 s_u → RawMallocEnframePreserved s0 s_u framePtr phys →
      s_u.readReg64 (.gpr 0#5) = (rawAllocatorAddrs rawMpl).lock →
      s_u.readReg64 (.gpr 19#5) = BitVec.zeroExtend 64 mmc →
      s_u.readReg64 (.gpr 20#5) = s.readReg64 (.gpr 20#5) →
      s_u.readReg64 (.gpr 21#5) = BitVec.ofNat 64 (debBs.getD (((((-av) &&& av) * 0x076be629#32) >>> 27).toNat) 0#8).toNat →
      s_u.readReg64 (.gpr 22#5) = metaPtr →
      s_u.readReg64 (.gpr 23#5) = BitVec.ofNat 64 (debBs.getD (((((-av) &&& av) * 0x076be629#32) >>> 27).toNat) 0#8).toNat →
      SepWP (rawPC27.rebase rawPl27.base (fun _ => none)) target s_u
        ((metaPtr ↦ₛ ByteSlice.write32 metaBs 24 (av - ((-av) &&& av))) ∗
         ((rawAllocatorAddrs rawMpl).ctx ↦ₛ ctxBs) ∗ ((rawAllocatorAddrs rawMpl).debruijnFree ↦ᵣ debBs) ∗ F) post oom) :
    SepWP (rawPC27.rebase rawPl27.base (fun _ => none)) target s
      ((metaPtr ↦ₛ metaBs) ∗ ((rawAllocatorAddrs rawMpl).ctx ↦ₛ ctxBs) ∗ ((rawAllocatorAddrs rawMpl).debruijnFree ↦ᵣ debBs) ∗ F) post oom := by
  have hf380 := raw_malloc_add_380_fetch rawPl27.base (fun _ => none)
  have hf412 := raw_malloc_add_412_fetch rawPl27.base (fun _ => none)
  wp_step
  wp_if hCbz
  · exfalso
    simp [hMetaNe] at hCbz
  · wp_step
    try rw [hPkAv]
    wp_steps 3
    wp_if hAvZero
    · have hz : av = 0#32 := by
        by_cases hn : av = 0#32
        · exact hn
        · exact False.elim ((ctz32DeBruijn_spec hn).1 (by simpa only [BitVec.zero_sub] using hAvZero))
      exact hSlow hz _ rfl (by simp [hrun]) (by simp) rfl rfl
        (by repeat (first | apply procPres_setPC | apply procPres_advancePC | apply procPres_setPState | apply procPres_writeReg64 | apply procPres_writeReg32); exact hProc)
        (raw_malloc_enframe_preserved_step hcsHi (by first | rfl | simp [arm64_norm]) (by first | rfl | simp [arm64_norm])
          (by first | rfl | simp [arm64_norm]) (by first | rfl | simp [calleeSavedVRegs, arm64_norm]) (by first | rfl | simp [arm64_norm]) (by first | rfl | simp [arm64_norm]))
        (by first | rfl | simp [arm64_norm]) (by first | rfl | simp [arm64_norm])
        (by first | exact hx24 | simpa [arm64_norm] using hx24)
        (by first | exact hx25 | simpa [arm64_norm] using hx25)
    · have hAvNe : av ≠ 0#32 := by rintro rfl; simp at hAvZero
      obtain ⟨hHashLt, _, _, hAnd255⟩ := tryAvail_bv_props hAvNe
      obtain ⟨_, _, _, _, hNegIso, _, _, _⟩ := ctz32DeBruijn_spec hAvNe
      have hHashZ : BitVec.zeroExtend 64 ((((-av) &&& av) * 0x076be629#32) >>> 27) =
          BitVec.ofNat 64 ((((-av) &&& av) * 0x076be629#32) >>> 27).toNat := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      generalize hHashEq : ((((-av) &&& av) * 0x076be629#32) >>> 27).toNat = hashIdx at hHashLt hHashZ hFast
      have hZHash : BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 hashIdx)) =
          BitVec.ofNat 64 hashIdx := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
        have h32 : hashIdx < 2 ^ 32 := Nat.lt_trans hHashLt (by decide : 32 < 2 ^ 32)
        have h64 : hashIdx < 2 ^ 64 := Nat.lt_trans hHashLt (by decide : 32 < 2 ^ 64)
        rw [Nat.mod_eq_of_lt h64, Nat.mod_eq_of_lt h32, Nat.mod_eq_of_lt h64]
      refine SepWP.seq (mid := rawPl27.base + 392#64)
        (Mid := fun s_m Pm =>
          (s_m.sp = s.sp ∧ s_m.brk = s.brk ∧ s_m.mem = s.mem ∧
           MallocngProcPreserved s0 s_m ∧ RawMallocEnframePreserved s0 s_m framePtr phys ∧
           s_m.readReg32 (.gpr 0#5) = ((-av) &&& av) * 0x076be629#32 ∧
           s_m.readReg32 (.gpr 1#5) = av - ((-av) &&& av) ∧
           s_m.readReg64 (.gpr 3#5) = (rawAllocatorAddrs rawMpl).debruijnFree ∧
           s_m.readReg64 (.gpr 20#5) = s.readReg64 (.gpr 20#5) ∧
           s_m.readReg64 (.gpr 22#5) = metaPtr ∧
           s_m.readReg64 (.gpr 24#5) = pageOf (rawAllocatorAddrs rawMpl).lock ∧
           s_m.readReg64 (.gpr 25#5) = (rawAllocatorAddrs rawMpl).ctx) ∧
          (Pm ⊢ (metaPtr ↦ₛ metaBs) ∗ ((rawAllocatorAddrs rawMpl).ctx ↦ₛ ctxBs) ∗ ((rawAllocatorAddrs rawMpl).debruijnFree ↦ᵣ debBs) ∗ F)) ?_ ?_
      ·
        wp_steps
        apply SepWP.done
        · simp
        · simp [hrun]
        · refine ⟨⟨by simp, rfl, rfl,
            by repeat (first | apply procPres_setPC | apply procPres_advancePC | apply procPres_setPState | apply procPres_writeReg64 | apply procPres_writeReg32); exact hProc,
            raw_malloc_enframe_preserved_step hcsHi (by first | rfl | simp [arm64_norm]) (by first | rfl | simp [arm64_norm])
              (by first | rfl | simp [arm64_norm]) (by first | rfl | simp [calleeSavedVRegs, arm64_norm]) (by first | rfl | simp [arm64_norm]) (by first | rfl | simp [arm64_norm]),
            by simp only [arm64_norm, BitVec.zero_sub, BitVec.zero_add, hNegIso],
            by simp only [arm64_norm, BitVec.zero_sub],
            by simp [arm64_norm],
            by first | rfl | simp [arm64_norm],
            by first | exact hx22 | simpa [arm64_norm] using hx22,
            by first | exact hx24 | simpa [arm64_norm] using hx24,
            by first | simp [arm64_norm] | simp [arm64_norm, hx25]⟩, Entails.refl _⟩
      · rintro s_m Pm hpc_m hrun_m ⟨⟨hsp_m, hbrk_m, hmem_m, hProc_m, hcs_m, hx0_m, hx1_m, hx3_m, hx20_m, hx22_m, hx24_m, hx25_m⟩, hPm⟩
        apply SepWP.weaken_pre hPm
        have hcl_sm : alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl s_m.mem := hmem_m ▸ hcl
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
        have hcl_mw := hcl_sm.of_keepsFrozen _hkf; clear _hkf
        have hPerm1 : m_w.perm = s.mem.perm := hm_w.trans (congrArg Memory.perm hmem_m)
        refine SepWP.step_ldr32
          rfl
          (by simp [hrun_m])
          (by simp only [arm64_norm]; rfl)
          rfl
          (ea := (rawAllocatorAddrs rawMpl).ctx + 12#64) (wb := none)
          (by change (s_m.readReg64 (.gpr 25#5) + 12#64, none) = ((rawAllocatorAddrs rawMpl).ctx + 12#64, none); rw [hx25_m])
          (SepLoad32.right ((SepLoad32.of_pointsToBytes (off := 12) rfl (by rw [hCtxLen]; decide) rfl).congr_val hPkMmc))
          (by wp_norm_lhs) ?_
        wp_step
        refine SepWP.seq (mid := rawPl27.base + 404#64)
          (Mid := fun s1 P1 =>
            (s1.sp = s.sp ∧ s1.brk = s.brk ∧ s1.mem = m_w ∧
             MallocngProcPreserved s0 s1 ∧ RawMallocEnframePreserved s0 s1 framePtr phys ∧
             s1.readReg64 (.gpr 0#5) = BitVec.ofNat 64 hashIdx ∧
             s1.readReg64 (.gpr 3#5) = (rawAllocatorAddrs rawMpl).debruijnFree ∧
             s1.readReg64 (.gpr 19#5) = BitVec.zeroExtend 64 mmc ∧
             s1.readReg64 (.gpr 20#5) = s.readReg64 (.gpr 20#5) ∧
             s1.readReg64 (.gpr 22#5) = metaPtr ∧
             s1.readReg64 (.gpr 24#5) = pageOf (rawAllocatorAddrs rawMpl).lock) ∧
            (P1 ⊢ ((rawAllocatorAddrs rawMpl).debruijnFree ↦ᵣ debBs) ∗
              ((metaPtr ↦ₛ ByteSlice.write32 metaBs 24 (av - ((-av) &&& av))) ∗
               ((rawAllocatorAddrs rawMpl).ctx ↦ₛ ctxBs) ∗ F))) ?_ ?_
        · apply SepWP.done
          · simp
          · simp [hrun_m]
          · refine ⟨⟨by simp [hsp_m], hbrk_m, rfl,
              by repeat (first | apply procPres_setMem | apply procPres_setPC | apply procPres_advancePC | apply procPres_setPState | apply procPres_writeReg64 | apply procPres_writeReg32); exact hProc_m,
              raw_malloc_enframe_preserved_step hcs_m (by first | rfl | simp [arm64_norm]) (by first | rfl | simp [arm64_norm])
                (by first | rfl | simp [arm64_norm]) (by first | rfl | simp [calleeSavedVRegs, arm64_norm]) (by first | rfl | simp [arm64_norm]) (by first | rfl | simp [arm64_norm]),
              by dsimp only [State.readReg32] at hx0_m; simp only [arm64_norm, hx0_m]; exact hHashZ,
              by simpa [arm64_norm] using hx3_m,
              by simp only [arm64_norm],
              by simpa [arm64_norm] using hx20_m,
              by simpa [arm64_norm] using hx22_m,
              by simpa [arm64_norm] using hx24_m⟩, ?_⟩
            refine Entails.of_eq ?_
            generalize (metaPtr ↦ₛ ByteSlice.write32 metaBs 24 (av - ((-av) &&& av))) = pM,
              ((rawAllocatorAddrs rawMpl).ctx ↦ₛ ctxBs) = pCtx,
              ((rawAllocatorAddrs rawMpl).debruijnFree ↦ᵣ debBs) = pDeb
            ac_rfl
        · rintro s1 P1 hpc1 hrun1 ⟨⟨hsp1, hbrk1, hmem1, hProc1, hcs1, hx0_1, hx3_1, hx19_1, hx20_1, hx22_1, hx24_1⟩, hP1⟩
          apply SepWP.weaken_pre hP1
          have hAndIdx : (BitVec.ofNat 64 (debBs.getD hashIdx 0#8).toNat) &&& 255#64 =
              BitVec.ofNat 64 (debBs.getD hashIdx 0#8).toNat := hAnd255 (debBs.getD hashIdx 0#8)
          generalize hIdxEq : (debBs.getD hashIdx 0#8).toNat = idx at hAndIdx hFast
          refine SepWP.step_ldr8
            (s' := (s1.writeReg64 (.gpr 23#5) (BitVec.ofNat 64 idx)).setPC (rawPl27.base + 408#64))
            hpc1 hrun1 (by simp only [arm64_norm]; rfl) rfl
            (ea := (rawAllocatorAddrs rawMpl).debruijnFree + BitVec.ofNat 64 hashIdx) (wb := none)
            (by simp only [evalAddrMode, extendVal, hx3_1, hx0_1]; rw [hZHash, BitVec.shiftLeft_zero])
            (SepLoad8.of_pointsToBytesRO rfl (Nat.succ_le_of_lt (hDebLen.symm ▸ hHashLt)) rfl)
            (by rw [applyWriteback, writeReg_W32_zext8, hIdxEq, BitVec.add_assoc]; rfl) ?_
          wp_steps 2
          have hRest :
              (((rawAllocatorAddrs rawMpl).debruijnFree ↦ᵣ debBs) ∗
               ((metaPtr ↦ₛ ByteSlice.write32 metaBs 24 (av - ((-av) &&& av))) ∗
                ((rawAllocatorAddrs rawMpl).ctx ↦ₛ ctxBs) ∗ F)) =
              ((metaPtr ↦ₛ ByteSlice.write32 metaBs 24 (av - ((-av) &&& av))) ∗
               ((rawAllocatorAddrs rawMpl).ctx ↦ₛ ctxBs) ∗ ((rawAllocatorAddrs rawMpl).debruijnFree ↦ᵣ debBs) ∗ F) := by
            generalize (metaPtr ↦ₛ ByteSlice.write32 metaBs 24 (av - ((-av) &&& av))) = pM,
              ((rawAllocatorAddrs rawMpl).ctx ↦ₛ ctxBs) = pCtx,
              ((rawAllocatorAddrs rawMpl).debruijnFree ↦ᵣ debBs) = pDeb
            ac_rfl
          rw [hRest]
          exact hFast hAvNe _ (by simpa [hmem1] using hcl_mw)
            (by rfl) (by simp [hrun1])
            (by simp [hsp1]) hbrk1 (by simpa [hmem1] using hPerm1)
            (by repeat (first | apply procPres_setPC | apply procPres_advancePC | apply procPres_setPState | apply procPres_writeReg64 | apply procPres_writeReg32); exact hProc1)
            (raw_malloc_enframe_preserved_step hcs1 (by first | rfl | simp [arm64_norm]) (by first | rfl | simp [arm64_norm])
              (by first | rfl | simp [arm64_norm]) (by first | rfl | simp [calleeSavedVRegs, arm64_norm]) (by first | rfl | simp [arm64_norm]) (by first | rfl | simp [arm64_norm]))
            (by simp only [arm64_norm])
            (by simpa [arm64_norm] using hx19_1)
            (by simpa [arm64_norm] using hx20_1)
            (by simp only [arm64_norm])
            (by simpa [arm64_norm] using hx22_1)
            (by simp only [arm64_norm])


end CaseStudies.AlloyRlp.Proofs.Raw
