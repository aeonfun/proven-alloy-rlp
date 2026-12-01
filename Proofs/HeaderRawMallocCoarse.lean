module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawMallocSizeClass
import all VerifiedLibraries.Mallocng.Proofs.PlacedMallocImplStage2

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
set_option Elab.async false

open ProofLib.ProgramReflection ProofLib.GenPlacedFetches

gen_placed_odd_sites rawPC27 rawLib27 rawTree27 raw27_code_eq raw27_tree_size
  via_placement rawPl27 rawPlaceable27 [224 → 224]

@[simp, arm64_norm] theorem raw_malloc_add_228_fetch [RlpRawPlaced]
    (b : BitVec 64) (X : String → Option (State → State)) :
    (rawPC27.rebase b X).fetch (b + 228#64) =
      some (.addSubImm .W64 .ADD (.gpr 1#5) (.gpr 25#5)
        ((lo12Of (rawPl27.ρ "__malloc_context")).truncate 12) false) := by
  exact fetch_rebase_addLo12_of_placeable
    (r := {off := 228, kind := .addLo12, sym := "__malloc_context"})
    (w := 0x91000321#32) rawPlaceable27 (by rfl_kernel) rfl
    (Or.inr (by rfl_kernel))
    (hookAtOff?_rebase_of_placeable (b := b) (X := X)
      raw27_code_eq raw27_tree_size rawPlaceable27 (by decide))
    (by rfl_kernel) rfl
    (blk_target_ext_zero (lib := rawLib27) (pl := rawPl27)
      (sym := "__malloc_context") rfl (by rfl_kernel) rfl) rfl rfl

attribute [local simp, arm64_norm, wp_norm] raw_malloc_context_addr raw_malloc_lock_addr

/-! Actual coarse size-class dispatch in retained block27, retaining
physical budget, frame pointer, complete heap and caller resources on every
branch. Both slow continuations remain explicit internal proof obligations. -/

theorem raw_malloc_coarse_step [RlpRawPlaced] {framePtr : BitVec 64} {phys : Nat}
    {brkStart target_pc : BitVec 64} {liveCost peakCost req sc0 : Nat}
    {st0 : MallocngSt} {s0 s : State} {F : SepProp}
    {post : State → SepProp → Prop} {oom : State → SepProp}
    (hwf0 : MallocngWF (rawAllocatorAddrs rawMpl).base brkStart s.brk liveCost peakCost st0)
    (hsc0_lt : sc0 < 48)
    (hpc : s.pc = rawPl27.base + miOff_after_lock) (hrun : s.status = .Running)
    (hsp : s.sp = s0.sp - 80#64)
    (hProc : MallocngProcPreserved s0 s) (hcsHi : RawMallocEnframePreserved s0 s framePtr phys)
    (hx19 : s.readReg64 (.gpr 19#5) = BitVec.ofNat 64 sc0)
    (hx20 : s.readReg64 (.gpr 20#5) = BitVec.ofNat 64 req)
    (hx21 : s.readReg64 (.gpr 21#5) = BitVec.ofNat 64 sc0)
    (hx24 : s.readReg64 (.gpr 24#5) = pageOf (rawAllocatorAddrs rawMpl).lock)
    (hTryAvail : ∀ (sc : Nat) (s_t : State) (P_t : SepProp),
      (sc = sc0 ∨ (4 ≤ sc0 ∧ sc0 ≤ 31 ∧ sc0 ≠ 6 ∧ sc0 % 2 = 0 ∧ sc = sc0 + 1)) →
      ∀ (_hScLt : sc < 48) (hAct : sc < st0.ctx.active.length),
      s_t.pc = rawPl27.base + miOff_try_avail →
      s_t.status = .Running →
      s_t.sp = s0.sp - 80#64 →
      s_t.brk = s.brk →
      s_t.mem = s.mem →
      MallocngProcPreserved s0 s_t →
      RawMallocEnframePreserved s0 s_t framePtr phys →
      s_t.readReg64 (.gpr 19#5) = BitVec.ofNat 64 sc →
      s_t.readReg64 (.gpr 20#5) = BitVec.ofNat 64 req →
      s_t.readReg64 (.gpr 22#5) = st0.ctx.active[sc]'hAct →
      s_t.readReg64 (.gpr 24#5) = pageOf (rawAllocatorAddrs rawMpl).lock →
      s_t.readReg64 (.gpr 25#5) = pageOf (rawAllocatorAddrs rawMpl).ctx →
      (P_t ⊢ ((rawAllocatorAddrs rawMpl).ctx ↦ₛ st0.ctx.toBytes) ∗
        ByteMap st0.masterDom (OwnedRwByte st0) st0.byteVal ∗ F) →
      SepWP (rawPC27.rebase rawPl27.base (fun _ => none)) target_pc s_t P_t post oom)
    (hSlow : ∀ (sc : Nat) (s_p : State) (P_p : SepProp),
      (sc = sc0 ∨ (4 ≤ sc0 ∧ sc0 ≤ 31 ∧ sc0 ≠ 6 ∧ sc0 % 2 = 0 ∧ sc = sc0 + 1)) →
      sc < 48 →
      s_p.pc = rawPl27.base + miOff_alloc_prep →
      s_p.status = .Running →
      s_p.sp = s0.sp - 80#64 →
      s_p.brk = s.brk →
      s_p.mem = s.mem →
      MallocngProcPreserved s0 s_p →
      RawMallocEnframePreserved s0 s_p framePtr phys →
      s_p.readReg64 (.gpr 19#5) = BitVec.ofNat 64 sc →
      s_p.readReg64 (.gpr 20#5) = BitVec.ofNat 64 req →
      s_p.readReg64 (.gpr 24#5) = pageOf (rawAllocatorAddrs rawMpl).lock →
      s_p.readReg64 (.gpr 25#5) = pageOf (rawAllocatorAddrs rawMpl).ctx →
      (P_p ⊢ ((rawAllocatorAddrs rawMpl).ctx ↦ₛ st0.ctx.toBytes) ∗
        ByteMap st0.masterDom (OwnedRwByte st0) st0.byteVal ∗ F) →
      SepWP (rawPC27.rebase rawPl27.base (fun _ => none)) target_pc s_p P_p post oom) :
    SepWP (rawPC27.rebase rawPl27.base (fun _ => none)) target_pc s
      (((rawAllocatorAddrs rawMpl).ctx ↦ₛ st0.ctx.toBytes) ∗
       ByteMap st0.masterDom (OwnedRwByte st0) st0.byteVal ∗ F)
      post oom := by
  have hf228 := raw_malloc_add_228_fetch rawPl27.base (fun _ => none)
  obtain ⟨hActLen, hUseLen, hUnmLen, hBncLen, hPadLen, hActLLen⟩ := hwf0.ctx_lens
  have hNoRes0 : st0.reservedMetas = [] := by
    have hInf := hwf0.inflight_wf
    cases hR : st0.reservedMetas with
    | nil => rfl
    | cons _ _ => rw [hR] at hInf; simp at hInf
  have hPadLen7 : st0.ctx.seqPad.length = 7 := by rw [hPadLen]; rfl
  have hCtxOps := ctxBytes_ops st0.ctx hActLen hUseLen hUnmLen hBncLen hPadLen7
  have hCtxLen : st0.ctx.toBytes.length = 928 := by
    have hFL : ∀ xs : List (BitVec 64), (xs.flatMap unpack64).length = 8 * xs.length := fun xs => by
      induction xs with | nil => rfl | cons _ _ ih => simp [ih]; omega
    simp [CtxFields.toBytes, hFL, hActLen, hUseLen, hUnmLen, hBncLen, hPadLen7]
  have hAct0Lt : sc0 < st0.ctx.active.length := by omega
  have hGetAct0 := hCtxOps.2.2.1 sc0 hsc0_lt
  have hGetUse0 := hCtxOps.2.2.2.1 sc0 hsc0_lt
  obtain ⟨hAdd10, hShl10, hNotLe, hNotEq, hNotOdd64, hNotOdd32, hNotOddAnd,
    hAdd58, hShl58, hEvenOps⟩ := coarse_sc0_bv hsc0_lt
  have hTrSc0 : BitVec.truncate 32 (BitVec.ofNat 64 sc0) = BitVec.ofNat 32 sc0 := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
  generalize hCtxGen : st0.ctx.toBytes = ctxBs at hCtxLen hGetAct0 hGetUse0 hCtxOps ⊢
  refine SepWP.seq (mid := rawPl27.base + miOff_coarse_ldr1)
    (Mid := fun s1 P1 =>
      (s1.sp = s0.sp - 80#64 ∧ s1.brk = s.brk ∧ s1.mem = s.mem ∧
       MallocngProcPreserved s0 s1 ∧ RawMallocEnframePreserved s0 s1 framePtr phys ∧
       s1.readReg64 (.gpr 0#5) = BitVec.ofNat 64 (sc0 + 10) ∧
       s1.readReg64 (.gpr 1#5) = (rawAllocatorAddrs rawMpl).ctx ∧
       s1.readReg64 (.gpr 19#5) = BitVec.ofNat 64 sc0 ∧
       s1.readReg64 (.gpr 20#5) = BitVec.ofNat 64 req ∧
       s1.readReg64 (.gpr 21#5) = BitVec.ofNat 64 sc0 ∧
       s1.readReg64 (.gpr 24#5) = pageOf (rawAllocatorAddrs rawMpl).lock ∧
       s1.readReg64 (.gpr 25#5) = pageOf (rawAllocatorAddrs rawMpl).ctx) ∧
      (P1 ⊢ ((rawAllocatorAddrs rawMpl).ctx ↦ₛ ctxBs) ∗ ByteMap st0.masterDom (OwnedRwByte st0) st0.byteVal ∗ F)) ?_ ?_
  · dsimp only [miOff_after_lock, miOff_coarse_ldr1] at hpc ⊢
    wp_steps
    apply SepWP.done
    · simp
    · simp [hrun]
    · refine ⟨⟨by simp [hsp], rfl, rfl,
        by repeat (first | apply procPres_setPC | apply procPres_advancePC | apply procPres_setPState | apply procPres_writeReg64 | apply procPres_writeReg32); exact hProc,
        raw_malloc_enframe_preserved_step hcsHi (by simp) (by simp) (by simp) (by simp [calleeSavedVRegs]) (by simp) (by simp),
        by simp,
        by simp [arm64_norm],
        by simpa using hx19, by simpa using hx20, by simpa using hx21,
        by simpa using hx24, by simp [arm64_norm]⟩, Entails.refl _⟩
  · rintro s1 P1 hpc1 hrun1 ⟨⟨hsp1, hbrk1, hperm1, hProc1, hcs1, hx0_1, hx1_1, hx19_1, hx20_1, hx21_1, hx24_1, hx25_1⟩, hP1⟩
    apply SepWP.weaken_pre hP1
    refine SepWP.step_ldr64
      (s' := (s1.writeReg64 (.gpr 22#5) (st0.ctx.active[sc0]'hAct0Lt)).setPC (rawPl27.base + miOff_coarse_cmp0))
      hpc1 hrun1 (by dsimp only [miOff_coarse_ldr1]; simp only [arm64_norm]; rfl) rfl
      (ea := (rawAllocatorAddrs rawMpl).ctx + BitVec.ofNat 64 (80 + 8 * sc0)) (wb := none)
      (by simp [evalAddrMode, extendVal, hx1_1, hx0_1, hShl10])
      (SepLoad64.of_pointsToBytes rfl (by omega) rfl)
      (by rw [applyWriteback, hGetAct0, BitVec.add_assoc]; rfl) ?_
    dsimp only [miOff_coarse_cmp0, miOff_coarse_ldr2]
    wp_steps
    wp_if hBrLe
    ·

      exact hTryAvail sc0 _ _ (Or.inl rfl) hsc0_lt hAct0Lt
        (by rfl) (by simp [hrun1]) (by simp [hsp1]) hbrk1 hperm1
        (by repeat (first | apply procPres_setPC | apply procPres_advancePC | apply procPres_setPState | apply procPres_writeReg64 | apply procPres_writeReg32); exact hProc1)
        (raw_malloc_enframe_preserved_step hcs1 (by simp) (by simp) (by simp) (by simp [calleeSavedVRegs]) (by simp) (by simp))
        (by simpa using hx19_1) (by simpa using hx20_1) (by simp)
        (by simpa using hx24_1) (by simpa using hx25_1)
        (by rw [← hCtxGen]; exact Entails.refl _)
    ·
      have hGe4 : 4 ≤ sc0 := by
        dsimp [ConditionHolds] at hBrLe
        split at hBrLe
        · exact hNotLe true (by simp [hBrLe])
        · simp at hBrLe
      wp_steps
      wp_if hBrEq
      ·

        exact hSlow sc0 _ _ (Or.inl rfl) hsc0_lt
          (by rfl) (by simp [hrun1]) (by simp [hsp1]) hbrk1 hperm1
          (by repeat (first | apply procPres_setPC | apply procPres_advancePC | apply procPres_setPState | apply procPres_writeReg64 | apply procPres_writeReg32); exact hProc1)
          (raw_malloc_enframe_preserved_step hcs1 (by simp) (by simp) (by simp) (by simp [calleeSavedVRegs]) (by simp) (by simp))
          (by simpa using hx19_1) (by simpa using hx20_1)
          (by simpa using hx24_1) (by simpa using hx25_1)
          (by rw [← hCtxGen]; exact Entails.refl _)
      ·
        obtain ⟨hLe31, hNe6⟩ := hNotEq (by simpa [hx19_1, hTrSc0] using hBrEq)
        wp_steps
        wp_if hBrOdd
        ·

          exact hSlow sc0 _ _ (Or.inl rfl) hsc0_lt
            (by rfl) (by simp [hrun1]) (by simp [hsp1]) hbrk1 hperm1
            (by repeat (first | apply procPres_setPC | apply procPres_advancePC | apply procPres_setPState | apply procPres_writeReg64 | apply procPres_writeReg32); exact hProc1)
            (raw_malloc_enframe_preserved_step hcs1 (by simp) (by simp) (by simp) (by simp [calleeSavedVRegs]) (by simp) (by simp))
            (by simpa using hx19_1) (by simpa using hx20_1)
            (by simpa using hx24_1) (by simpa using hx25_1)
            (by rw [← hCtxGen]; exact Entails.refl _)
        ·
          have hEven : sc0 % 2 = 0 := by
            first
            | exact hNotOdd64 (by simpa [hx19_1, hTrSc0] using hBrOdd)
            | exact hNotOdd32 (by simpa [hx19_1, hTrSc0] using hBrOdd)
            | exact hNotOddAnd (by simpa [hx19_1, hTrSc0] using hBrOdd)
          obtain ⟨hOrr32, hOrr64, hZSc1, hAdd10_1, hShl10_1, hAdd58_1, hShl58_1⟩ := hEvenOps hEven
          have hSc1Lt : sc0 + 1 < 48 := by omega
          have hAct1Lt : sc0 + 1 < st0.ctx.active.length := by omega
          have hActL1Lt : sc0 + 1 < st0.activeLists.length := by omega
          have hGetAct1 := hCtxOps.2.2.1 (sc0 + 1) hSc1Lt
          have hGetUse1 := hCtxOps.2.2.2.1 (sc0 + 1) hSc1Lt
          have hSxMSc1 := sxtw_sbfm_ofNat hSc1Lt
          obtain ⟨hSxSc1, _, _, _⟩ := sc_sxtw_bv (sc0 + 1) hSc1Lt
          refine SepWP.seq (mid := rawPl27.base + miOff_coarse_ldr2)
            (Mid := fun s2 P2 =>
              (s2.sp = s0.sp - 80#64 ∧ s2.brk = s.brk ∧ s2.mem = s.mem ∧
               MallocngProcPreserved s0 s2 ∧ RawMallocEnframePreserved s0 s2 framePtr phys ∧
               s2.readReg64 (.gpr 1#5) = (rawAllocatorAddrs rawMpl).ctx ∧
               s2.readReg64 (.gpr 19#5) = BitVec.ofNat 64 sc0 ∧
               s2.readReg64 (.gpr 20#5) = BitVec.ofNat 64 req ∧
               s2.readReg64 (.gpr 21#5) = BitVec.ofNat 64 (sc0 + 58) ∧
               s2.readReg64 (.gpr 24#5) = pageOf (rawAllocatorAddrs rawMpl).lock ∧
               s2.readReg64 (.gpr 25#5) = pageOf (rawAllocatorAddrs rawMpl).ctx) ∧
              (P2 ⊢ ((rawAllocatorAddrs rawMpl).ctx ↦ₛ ctxBs) ∗ ByteMap st0.masterDom (OwnedRwByte st0) st0.byteVal ∗ F)) ?_ ?_
          · wp_steps
            apply SepWP.done
            · simp
            · simp [hrun1]
            · refine ⟨⟨by simp [hsp1], hbrk1, hperm1,
                by repeat (first | apply procPres_setPC | apply procPres_advancePC | apply procPres_setPState | apply procPres_writeReg64 | apply procPres_writeReg32); exact hProc1,
                raw_malloc_enframe_preserved_step hcs1 (by simp) (by simp) (by simp) (by simp [calleeSavedVRegs]) (by simp) (by simp),
                by simpa using hx1_1, by simpa using hx19_1, by simpa using hx20_1,
                by simp,
                by simpa using hx24_1, by simpa using hx25_1⟩, Entails.refl _⟩
          · rintro s2 P2 hpc2 hrun2 ⟨⟨hsp2, hbrk2, hperm2, hProc2, hcs2, hx1_2, hx19_2, hx20_2, hx21_2, hx24_2, hx25_2⟩, hP2⟩
            apply SepWP.weaken_pre hP2
            refine SepWP.step_ldr64
              (s' := (s2.writeReg64 (.gpr 0#5) (st0.ctx.usageByClass[sc0]'(by omega))).setPC (rawPl27.base + miOff_coarse_cbnz))
              hpc2 hrun2 (by dsimp only [miOff_coarse_ldr2]; simp only [arm64_norm]; rfl) rfl
              (ea := (rawAllocatorAddrs rawMpl).ctx + BitVec.ofNat 64 (464 + 8 * sc0)) (wb := none)
              (by simp [evalAddrMode, extendVal, hx1_2, hx21_2, hShl58])
              (SepLoad64.of_pointsToBytes rfl (by omega) rfl)
              (by rw [applyWriteback, hGetUse0, BitVec.add_assoc]; rfl) ?_
            dsimp only [miOff_coarse_cbnz, miOff_coarse_ldr3]
            wp_steps
            wp_if hBrUse0
            ·

              exact hSlow sc0 _ _ (Or.inl rfl) hsc0_lt
                (by rfl) (by simp [hrun2]) (by simp [hsp2]) hbrk2 hperm2
                (by repeat (first | apply procPres_setPC | apply procPres_advancePC | apply procPres_setPState | apply procPres_writeReg64 | apply procPres_writeReg32); exact hProc2)
                (raw_malloc_enframe_preserved_step hcs2 (by simp) (by simp) (by simp) (by simp [calleeSavedVRegs]) (by simp) (by simp))
                (by simpa using hx19_2) (by simpa using hx20_2)
                (by simpa using hx24_2) (by simpa using hx25_2)
                (by rw [← hCtxGen]; exact Entails.refl _)
            ·
              refine SepWP.seq (mid := rawPl27.base + miOff_coarse_ldr3)
                (Mid := fun s3 P3 =>
                  (s3.sp = s0.sp - 80#64 ∧ s3.brk = s.brk ∧ s3.mem = s.mem ∧
                   MallocngProcPreserved s0 s3 ∧ RawMallocEnframePreserved s0 s3 framePtr phys ∧
                   s3.readReg64 (.gpr 0#5) = BitVec.ofNat 64 (sc0 + 1 + 58) ∧
                   s3.readReg64 (.gpr 1#5) = (rawAllocatorAddrs rawMpl).ctx ∧
                   s3.readReg64 (.gpr 2#5) = BitVec.ofNat 64 (sc0 + 1) ∧
                   s3.readReg64 (.gpr 3#5) = BitVec.ofNat 64 (sc0 + 1 + 10) ∧
                   s3.readReg64 (.gpr 19#5) = BitVec.ofNat 64 sc0 ∧
                   s3.readReg64 (.gpr 20#5) = BitVec.ofNat 64 req ∧
                   s3.readReg64 (.gpr 24#5) = pageOf (rawAllocatorAddrs rawMpl).lock ∧
                   s3.readReg64 (.gpr 25#5) = pageOf (rawAllocatorAddrs rawMpl).ctx) ∧
                  (P3 ⊢ ((rawAllocatorAddrs rawMpl).ctx ↦ₛ ctxBs) ∗ ByteMap st0.masterDom (OwnedRwByte st0) st0.byteVal ∗ F)) ?_ ?_
              · wp_steps
                apply SepWP.done
                · simp
                · simp [hrun2]
                · refine ⟨⟨by simp [hsp2], hbrk2, hperm2,
                    by repeat (first | apply procPres_setPC | apply procPres_advancePC | apply procPres_setPState | apply procPres_writeReg64 | apply procPres_writeReg32); exact hProc2,
                    raw_malloc_enframe_preserved_step hcs2 (by simp) (by simp) (by simp) (by simp [calleeSavedVRegs]) (by simp) (by simp),
                    by simpa [hx19_2, hTrSc0, hOrr32, hOrr64, hZSc1, hSxSc1, hSxMSc1] using hAdd58_1,
                    by simpa using hx1_2,
                    by simpa [hx19_2, hTrSc0, hOrr32, hOrr64] using hZSc1,
                    by simpa [hx19_2, hTrSc0, hOrr32, hOrr64, hZSc1, hSxSc1, hSxMSc1] using hAdd10_1,
                    by simpa using hx19_2, by simpa using hx20_2,
                    by simpa using hx24_2, by simpa using hx25_2⟩, Entails.refl _⟩
              · rintro s3 P3 hpc3 hrun3 ⟨⟨hsp3, hbrk3, hperm3, hProc3, hcs3, hx0_3, hx1_3, hx2_3, hx3_3, hx19_3, hx20_3, hx24_3, hx25_3⟩, hP3⟩
                apply SepWP.weaken_pre hP3
                refine SepWP.step_ldr64
                  (s' := (s3.writeReg64 (.gpr 22#5) (st0.ctx.active[sc0 + 1]'hAct1Lt)).setPC (rawPl27.base + miOff_coarse_ldr4))
                  hpc3 hrun3 (by dsimp only [miOff_coarse_ldr3]; simp only [arm64_norm]; rfl) rfl
                  (ea := (rawAllocatorAddrs rawMpl).ctx + BitVec.ofNat 64 (80 + 8 * (sc0 + 1))) (wb := none)
                  (by simp [evalAddrMode, extendVal, hx1_3, hx3_3, hShl10_1])
                  (SepLoad64.of_pointsToBytes rfl (by omega) rfl)
                  (by rw [applyWriteback, hGetAct1, BitVec.add_assoc]; rfl) ?_
                refine SepWP.step_ldr64 (pc := rawPl27.base + miOff_coarse_ldr4)
                  (s' := ((s3.writeReg64 (.gpr 22#5) (st0.ctx.active[sc0 + 1]'hAct1Lt)).writeReg64
                    (.gpr 0#5) (st0.ctx.usageByClass[sc0 + 1]'(by omega))).setPC (rawPl27.base + miOff_coarse_cbz22))
                  rfl (by simp [hrun3]) (by dsimp only [miOff_coarse_ldr4]; simp only [arm64_norm]; rfl) rfl
                  (ea := (rawAllocatorAddrs rawMpl).ctx + BitVec.ofNat 64 (464 + 8 * (sc0 + 1))) (wb := none)
                  (by simp [evalAddrMode, extendVal, hx1_3, hx0_3, hShl58_1])
                  (SepLoad64.of_pointsToBytes rfl (by omega) rfl)
                  (by cases s3; rw [applyWriteback, hGetUse1, BitVec.add_assoc]; rfl) ?_
                refine SepWP.seq (mid := rawPl27.base + miOff_coarse_cmp12)
                  (Mid := fun s4 P4 =>
                    (s4.sp = s0.sp - 80#64 ∧ s4.brk = s.brk ∧ s4.mem = s.mem ∧
                     MallocngProcPreserved s0 s4 ∧ RawMallocEnframePreserved s0 s4 framePtr phys ∧
                     s4.readReg64 (.gpr 2#5) = BitVec.ofNat 64 (sc0 + 1) ∧
                     s4.readReg64 (.gpr 19#5) = BitVec.ofNat 64 sc0 ∧
                     s4.readReg64 (.gpr 20#5) = BitVec.ofNat 64 req ∧
                     s4.readReg64 (.gpr 22#5) = st0.ctx.active[sc0 + 1]'hAct1Lt ∧
                     s4.readReg64 (.gpr 24#5) = pageOf (rawAllocatorAddrs rawMpl).lock ∧
                     s4.readReg64 (.gpr 25#5) = pageOf (rawAllocatorAddrs rawMpl).ctx) ∧
                    (P4 ⊢ ((rawAllocatorAddrs rawMpl).ctx ↦ₛ ctxBs) ∗ ByteMap st0.masterDom (OwnedRwByte st0) st0.byteVal ∗ F)) ?_ ?_
                · dsimp only [miOff_coarse_cbz22, miOff_coarse_cmp12]
                  wp_steps
                  wp_if hCbzAct1
                  · wp_steps
                    apply SepWP.done
                    · simp
                    · simp [hrun3]
                    · refine ⟨⟨by simp [hsp3], hbrk3, hperm3,
                        by repeat (first | apply procPres_setPC | apply procPres_advancePC | apply procPres_setPState | apply procPres_writeReg64 | apply procPres_writeReg32); exact hProc3,
                        raw_malloc_enframe_preserved_step hcs3 (by simp) (by simp) (by simp) (by simp [calleeSavedVRegs]) (by simp) (by simp),
                        by simpa using hx2_3, by simpa using hx19_3, by simpa using hx20_3,
                        by simp [hCbzAct1],
                        by simpa using hx24_3, by simpa using hx25_3⟩, Entails.refl _⟩
                  · have hAct1Ne : st0.ctx.active[sc0 + 1]'hAct1Lt ≠ 0#64 := by
                      intro hEq0; simp [hEq0] at hCbzAct1
                    have hwf_s : MallocngWF (rawAllocatorAddrs rawMpl).base brkStart s.brk liveCost peakCost st0 := hwf0
                    obtain ⟨g1, hg1, hMetaEq1, _, _⟩ :=
                      active_head_group_of_nonzero hwf_s hAct1Lt hActL1Lt hAct1Ne
                    have hExt1 := meta_extract hwf_s hNoRes0 hg1
                    have hm1Len : g1.metaBytes.length = 40 := by simp [GroupDesc.metaBytes]
                    generalize hm1Gen : g1.metaBytes = m1Bs at hExt1 hm1Len
                    have hRearr1 : (((rawAllocatorAddrs rawMpl).ctx ↦ₛ ctxBs) ∗ ByteMap st0.masterDom (OwnedRwByte st0) st0.byteVal ∗ F) =
                        ((st0.ctx.active[sc0 + 1]'hAct1Lt ↦ₛ m1Bs) ∗
                         (((rawAllocatorAddrs rawMpl).ctx ↦ₛ ctxBs) ∗
                          ByteMap st0.masterDom (fun a => OwnedRwByte st0 a ∧ ¬ InRegion g1.metaPtr 40 a) st0.byteVal ∗ F)) := by
                      rw [hExt1, hMetaEq1]; ac_rfl
                    rw [hRearr1]
                    wp_steps
                    wp_if hAv1
                    · apply SepWP.done
                      · simp
                      · simp [hrun3]
                      · refine ⟨⟨by simp [hsp3], hbrk3, hperm3,
                          by repeat (first | apply procPres_setPC | apply procPres_advancePC | apply procPres_setPState | apply procPres_writeReg64 | apply procPres_writeReg32); exact hProc3,
                          raw_malloc_enframe_preserved_step hcs3 (by simp) (by simp) (by simp) (by simp [calleeSavedVRegs]) (by simp) (by simp),
                          by simpa using hx2_3, by simpa using hx19_3, by simpa using hx20_3,
                          by simp, by simpa using hx24_3, by simpa using hx25_3⟩, ?_⟩
                        rw [← hRearr1]; exact Entails.refl _
                    · wp_steps
                      wp_if hFr1
                      · apply SepWP.done
                        · simp
                        · simp [hrun3]
                        · refine ⟨⟨by simp [hsp3], hbrk3, hperm3,
                            by repeat (first | apply procPres_setPC | apply procPres_advancePC | apply procPres_setPState | apply procPres_writeReg64 | apply procPres_writeReg32); exact hProc3,
                            raw_malloc_enframe_preserved_step hcs3 (by simp) (by simp) (by simp) (by simp [calleeSavedVRegs]) (by simp) (by simp),
                            by simpa using hx2_3, by simpa using hx19_3, by simpa using hx20_3,
                            by simp, by simpa using hx24_3, by simpa using hx25_3⟩, ?_⟩
                          rw [← hRearr1]; exact Entails.refl _
                      · wp_steps
                        apply SepWP.done
                        · simp
                        · simp [hrun3]
                        · refine ⟨⟨by simp [hsp3], hbrk3, hperm3,
                            by repeat (first | apply procPres_setPC | apply procPres_advancePC | apply procPres_setPState | apply procPres_writeReg64 | apply procPres_writeReg32); exact hProc3,
                            raw_malloc_enframe_preserved_step hcs3 (by simp) (by simp) (by simp) (by simp [calleeSavedVRegs]) (by simp) (by simp),
                            by simpa using hx2_3, by simpa using hx19_3, by simpa using hx20_3,
                            by simp, by simpa using hx24_3, by simpa using hx25_3⟩, ?_⟩
                          rw [← hRearr1]; exact Entails.refl _
                · rintro s4 P4 hpc4 hrun4 ⟨⟨hsp4, hbrk4, hperm4, hProc4, hcs4, hx2_4, hx19_4, hx20_4, hx22_4, hx24_4, hx25_4⟩, hP4⟩
                  apply SepWP.weaken_pre hP4
                  dsimp only [miOff_coarse_cmp12] at hpc4
                  wp_steps
                  wp_if hBrHi
                  ·

                    exact hSlow sc0 _ _ (Or.inl rfl) hsc0_lt
                      (by rfl) (by simp [hrun4]) (by simp [hsp4]) hbrk4 hperm4
                      (by repeat (first | apply procPres_setPC | apply procPres_advancePC | apply procPres_setPState | apply procPres_writeReg64 | apply procPres_writeReg32); exact hProc4)
                      (raw_malloc_enframe_preserved_step hcs4 (by simp) (by simp) (by simp) (by simp [calleeSavedVRegs]) (by simp) (by simp))
                      (by simpa using hx19_4) (by simpa using hx20_4)
                      (by simpa using hx24_4) (by simpa using hx25_4)
                      (by rw [← hCtxGen]; exact Entails.refl _)
                  ·
                    refine SepWP.seq (mid := rawPl27.base + miOff_try_avail)
                      (Mid := fun s5 P5 =>
                        (s5.sp = s0.sp - 80#64 ∧ s5.brk = s.brk ∧ s5.mem = s.mem ∧
                         MallocngProcPreserved s0 s5 ∧ RawMallocEnframePreserved s0 s5 framePtr phys ∧
                         s5.readReg64 (.gpr 19#5) = BitVec.ofNat 64 (sc0 + 1) ∧
                         s5.readReg64 (.gpr 20#5) = BitVec.ofNat 64 req ∧
                         s5.readReg64 (.gpr 22#5) = st0.ctx.active[sc0 + 1]'hAct1Lt ∧
                         s5.readReg64 (.gpr 24#5) = pageOf (rawAllocatorAddrs rawMpl).lock ∧
                         s5.readReg64 (.gpr 25#5) = pageOf (rawAllocatorAddrs rawMpl).ctx) ∧
                        (P5 ⊢ ((rawAllocatorAddrs rawMpl).ctx ↦ₛ st0.ctx.toBytes) ∗
                          ByteMap st0.masterDom (OwnedRwByte st0) st0.byteVal ∗ F)) ?_ ?_
                    · dsimp only [miOff_try_avail]
                      wp_steps
                      apply SepWP.done
                      · simp
                      · simp [hrun4]
                      · refine ⟨⟨by simp [hsp4], hbrk4, hperm4,
                          by repeat (first | apply procPres_setPC | apply procPres_advancePC | apply procPres_setPState | apply procPres_writeReg64 | apply procPres_writeReg32); exact hProc4,
                          raw_malloc_enframe_preserved_step hcs4 (by simp) (by simp) (by simp) (by simp [calleeSavedVRegs]) (by simp) (by simp),
                          by apply BitVec.eq_of_toNat_eq; simp; omega,
                          by simpa using hx20_4, by simpa using hx22_4,
                          by simpa using hx24_4, by simpa using hx25_4⟩, ?_⟩
                        rw [← hCtxGen]; exact Entails.refl _
                    · rintro s5 P5 hpc5 hrun5 ⟨⟨hsp5, hbrk5, hperm5, hProc5, hcs5, hx19_5, hx20_5, hx22_5, hx24_5, hx25_5⟩, hP5⟩

                      exact hTryAvail (sc0 + 1) s5 P5 (Or.inr ⟨hGe4, hLe31, hNe6, hEven, rfl⟩) hSc1Lt hAct1Lt
                        hpc5 hrun5 hsp5 hbrk5 hperm5 hProc5 hcs5
                        hx19_5 hx20_5 hx22_5 hx24_5 hx25_5 hP5


end CaseStudies.AlloyRlp.Proofs.Raw
