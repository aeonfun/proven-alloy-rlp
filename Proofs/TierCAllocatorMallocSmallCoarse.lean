module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorMallocSmallClass
import VerifiedLibraries.Mallocng.Proofs.PlacedMallocImplStage2

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib ProofLib.ProgramReflection ProofLib.GenPlacedFetches
open VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
set_option Elab.async false

abbrev tierCCoarseMpl [RlpTierCHeapPlaced] := nestedMpl

gen_block_fetches tierCCoarse 27 alloyRlpTierCHeapMultiLib RlpTierCHeapPlaced 278 rebase rho sub [220 → 336]

@[simp, arm64_norm, wp_norm] theorem tierCCoarse_context [RlpTierCHeapPlaced] :
    tierCCoarsePl27.ρ "__malloc_context" = tierCEnframeStoreAddrs.ctx := by
  have hl : lookupBlockSym "__malloc_context" alloyRlpTierCHeapMultiLib.blocks = none := by decide
  simp only [tierCCoarsePl27, MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, hl]
  rfl

gen_placed_odd_sites tierCCoarsePC27 tierCCoarseLib27 tierCCoarseTree27
  tierCCoarse27_code_eq tierCCoarse27_tree_size
  via_placement tierCCoarsePl27 tierCCoarsePlaceable27 [224 → 224]

@[simp, arm64_norm] theorem tierCCoarsePC27_rebase_fetch_0xe4 [RlpTierCHeapPlaced]
    (b : BitVec 64) (X : String → Option (State → State)) :
    (tierCCoarsePC27.rebase b X).fetch (b + 228#64) =
      some (.addSubImm .W64 .ADD .x1 .x25
        ((lo12Of tierCEnframeStoreAddrs.ctx).truncate 12) false) := by
  exact fetch_rebase_addLo12_of_placeable (w := 0x91000321#32) (r :=
    { off := 228, kind := .addLo12, sym := "__malloc_context" }) tierCCoarsePlaceable27
    (by rfl_kernel) rfl (Or.inr (by rfl_kernel))
    (hookAtOff?_rebase_of_placeable (b := b) (X := X)
      tierCCoarse27_code_eq tierCCoarse27_tree_size tierCCoarsePlaceable27 (by decide))
    (by rfl_kernel) rfl
    (by simpa only [tierCCoarse_context] using
      (blk_target_ext_zero (lib := tierCCoarseLib27) (pl := tierCCoarsePl27)
        (r := { off := 228, kind := .addLo12, sym := "__malloc_context" })
        (sym := "__malloc_context") rfl (by rfl_kernel) rfl)) rfl rfl

private theorem sc_sxtw_bv (sc : Nat) (hsc : sc < 48) :
    BitVec.signExtend 64 (BitVec.ofNat 32 sc) = BitVec.ofNat 64 sc ∧
    BitVec.signExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 sc)) = BitVec.ofNat 64 sc ∧
    (BitVec.signExtend 64 (BitVec.ofNat 32 sc) <<< 1) = BitVec.ofNat 64 (2 * sc) ∧
    (BitVec.signExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 sc)) <<< 1) = BitVec.ofNat 64 (2 * sc) := by
  have hAll : (List.range 48).all (fun k =>
    decide (BitVec.signExtend 64 (BitVec.ofNat 32 k) = BitVec.ofNat 64 k ∧
      BitVec.signExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 k)) = BitVec.ofNat 64 k ∧
      (BitVec.signExtend 64 (BitVec.ofNat 32 k) <<< 1) = BitVec.ofNat 64 (2 * k) ∧
      (BitVec.signExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 k)) <<< 1) = BitVec.ofNat 64 (2 * k))) = true := by
    decide
  exact of_decide_eq_true (List.all_eq_true.mp hAll sc (List.mem_range.mpr hsc))

private theorem coarse_sc0_bv {sc0 : Nat} (hsc0 : sc0 < 48) :
    BitVec.ofNat 64 sc0 + 10#64 = BitVec.ofNat 64 (sc0 + 10) ∧
    (BitVec.ofNat 64 (sc0 + 10)) <<< 3 = BitVec.ofNat 64 (80 + 8 * sc0) ∧
    (∀ bEq : Bool,
      ¬ ((if bEq = true then (BitVec.ofNat 32 sc0).sle 3#32 else true) = true) → 4 ≤ sc0) ∧
    (¬ ((if (BitVec.ofNat 32 sc0).sle 31#32 = true then
          (BitVec.ofNat 32 sc0 == 6#32) else true) = true) →
      sc0 ≤ 31 ∧ sc0 ≠ 6) ∧
    (¬ ((BitVec.ofNat 64 sc0).getLsbD 0 = true) → sc0 % 2 = 0) ∧
    (¬ ((BitVec.ofNat 32 sc0).getLsbD 0 = true) → sc0 % 2 = 0) ∧
    (¬ (((BitVec.ofNat 64 sc0 &&& 1#64) != 0#64) = true) → sc0 % 2 = 0) ∧
    BitVec.ofNat 64 sc0 + 58#64 = BitVec.ofNat 64 (sc0 + 58) ∧
    (BitVec.ofNat 64 (sc0 + 58)) <<< 3 = BitVec.ofNat 64 (464 + 8 * sc0) ∧
    (sc0 % 2 = 0 →
      (BitVec.ofNat 32 sc0 ||| 1#32) = BitVec.ofNat 32 (sc0 + 1) ∧
      (BitVec.ofNat 64 sc0 ||| 1#64) = BitVec.ofNat 64 (sc0 + 1) ∧
      BitVec.zeroExtend 64 (BitVec.ofNat 32 (sc0 + 1)) = BitVec.ofNat 64 (sc0 + 1) ∧
      BitVec.ofNat 64 (sc0 + 1) + 10#64 = BitVec.ofNat 64 (sc0 + 1 + 10) ∧
      (BitVec.ofNat 64 (sc0 + 1 + 10)) <<< 3 = BitVec.ofNat 64 (80 + 8 * (sc0 + 1)) ∧
      BitVec.ofNat 64 (sc0 + 1) + 58#64 = BitVec.ofNat 64 (sc0 + 1 + 58) ∧
      (BitVec.ofNat 64 (sc0 + 1 + 58)) <<< 3 = BitVec.ofNat 64 (464 + 8 * (sc0 + 1))) := by
  have hAll : (List.range 48).all (fun k =>
    decide (
      BitVec.ofNat 64 k + 10#64 = BitVec.ofNat 64 (k + 10) ∧
      (BitVec.ofNat 64 (k + 10)) <<< 3 = BitVec.ofNat 64 (80 + 8 * k) ∧
      (¬ ((if true = true then (BitVec.ofNat 32 k).sle 3#32 else true) = true) → 4 ≤ k) ∧
      (¬ ((if false = true then (BitVec.ofNat 32 k).sle 3#32 else true) = true) → 4 ≤ k) ∧
      (¬ ((if (BitVec.ofNat 32 k).sle 31#32 = true then
            (BitVec.ofNat 32 k == 6#32) else true) = true) →
        k ≤ 31 ∧ k ≠ 6) ∧
      (¬ ((BitVec.ofNat 64 k).getLsbD 0 = true) → k % 2 = 0) ∧
      (¬ ((BitVec.ofNat 32 k).getLsbD 0 = true) → k % 2 = 0) ∧
      (¬ (((BitVec.ofNat 64 k &&& 1#64) != 0#64) = true) → k % 2 = 0) ∧
      BitVec.ofNat 64 k + 58#64 = BitVec.ofNat 64 (k + 58) ∧
      (BitVec.ofNat 64 (k + 58)) <<< 3 = BitVec.ofNat 64 (464 + 8 * k) ∧
      (k % 2 = 0 →
        (BitVec.ofNat 32 k ||| 1#32) = BitVec.ofNat 32 (k + 1) ∧
        (BitVec.ofNat 64 k ||| 1#64) = BitVec.ofNat 64 (k + 1) ∧
        BitVec.zeroExtend 64 (BitVec.ofNat 32 (k + 1)) = BitVec.ofNat 64 (k + 1) ∧
        BitVec.ofNat 64 (k + 1) + 10#64 = BitVec.ofNat 64 (k + 1 + 10) ∧
        (BitVec.ofNat 64 (k + 1 + 10)) <<< 3 = BitVec.ofNat 64 (80 + 8 * (k + 1)) ∧
        BitVec.ofNat 64 (k + 1) + 58#64 = BitVec.ofNat 64 (k + 1 + 58) ∧
        (BitVec.ofNat 64 (k + 1 + 58)) <<< 3 = BitVec.ofNat 64 (464 + 8 * (k + 1))))) = true := by
    decide
  have hk := of_decide_eq_true (List.all_eq_true.mp hAll sc0 (List.mem_range.mpr hsc0))
  obtain ⟨h1, h2, h3t, h3f, h4, h5a, h5b, h5c, h6, h7, h8⟩ := hk
  refine ⟨h1, h2, fun bEq => ?_, h4, h5a, h5b, h5c, h6, h7, h8⟩
  cases bEq
  · exact h3f
  · exact h3t

set_option maxHeartbeats 400000 in
theorem tierCAllocatorVm_malloc_coarse [RlpTierCHeapPlaced]
    {brkStart target_pc : BitVec 64} {liveCost peakCost req sc0 : Nat}
    {st0 : MallocngSt} {s0 s : State} {F : SepProp}
    {post : State → SepProp → Prop} {oom : State → SepProp}
    (hwf0 : MallocngWF tierCEnframeStoreAddrs.base brkStart s.brk liveCost peakCost st0)
    (hsc0_lt : sc0 < 48)
    (hpc : s.pc = tierCCoarsePl27.base + 220#64) (hrun : s.status = .Running)
    (hsp : s.sp = s0.sp - 80#64)
    (hProc : MallocngProcPreserved s0 s) (hcsHi : MallocImplUntouchedCS s0 s)
    (hx19 : s.readReg64 (.gpr 19#5) = BitVec.ofNat 64 sc0)
    (hx20 : s.readReg64 (.gpr 20#5) = BitVec.ofNat 64 req)
    (hx21 : s.readReg64 (.gpr 21#5) = BitVec.ofNat 64 sc0)
    (hx24 : s.readReg64 (.gpr 24#5) = pageOf tierCEnframeStoreAddrs.lock)
    (hTryAvail : ∀ (sc : Nat) (s_t : State) (P_t : SepProp),
      (sc = sc0 ∨ (4 ≤ sc0 ∧ sc0 ≤ 31 ∧ sc0 ≠ 6 ∧ sc0 % 2 = 0 ∧ sc = sc0 + 1)) →
      ∀ (_hScLt : sc < 48) (hAct : sc < st0.ctx.active.length),
      s_t.pc = tierCCoarsePl27.base + 336#64 →
      s_t.status = .Running →
      s_t.sp = s0.sp - 80#64 →
      s_t.brk = s.brk →
      s_t.mem = s.mem →
      s_t.physMemAvail = s.physMemAvail →
      MallocngProcPreserved s0 s_t →
      MallocImplUntouchedCS s0 s_t →
      s_t.readReg64 (.gpr 19#5) = BitVec.ofNat 64 sc →
      s_t.readReg64 (.gpr 20#5) = BitVec.ofNat 64 req →
      s_t.readReg64 (.gpr 22#5) = st0.ctx.active[sc]'hAct →
      s_t.readReg64 (.gpr 24#5) = pageOf tierCEnframeStoreAddrs.lock →
      s_t.readReg64 (.gpr 25#5) = pageOf tierCEnframeStoreAddrs.ctx →
      (P_t ⊢ (tierCEnframeStoreAddrs.ctx ↦ₛ st0.ctx.toBytes) ∗
        ByteMap st0.masterDom (OwnedRwByte st0) st0.byteVal ∗ F) →
      SepWP (tierCCoarsePC27.rebase tierCCoarsePl27.base (fun _ => none)) target_pc s_t P_t post oom)
    (hSlow : ∀ (sc : Nat) (s_p : State) (P_p : SepProp),
      (sc = sc0 ∨ (4 ≤ sc0 ∧ sc0 ≤ 31 ∧ sc0 ≠ 6 ∧ sc0 % 2 = 0 ∧ sc = sc0 + 1)) →
      sc < 48 →
      s_p.pc = tierCCoarsePl27.base + 756#64 →
      s_p.status = .Running →
      s_p.sp = s0.sp - 80#64 →
      s_p.brk = s.brk →
      s_p.mem = s.mem →
      s_p.physMemAvail = s.physMemAvail →
      MallocngProcPreserved s0 s_p →
      MallocImplUntouchedCS s0 s_p →
      s_p.readReg64 (.gpr 19#5) = BitVec.ofNat 64 sc →
      s_p.readReg64 (.gpr 20#5) = BitVec.ofNat 64 req →
      s_p.readReg64 (.gpr 24#5) = pageOf tierCEnframeStoreAddrs.lock →
      s_p.readReg64 (.gpr 25#5) = pageOf tierCEnframeStoreAddrs.ctx →
      (P_p ⊢ (tierCEnframeStoreAddrs.ctx ↦ₛ st0.ctx.toBytes) ∗
        ByteMap st0.masterDom (OwnedRwByte st0) st0.byteVal ∗ F) →
      SepWP (tierCCoarsePC27.rebase tierCCoarsePl27.base (fun _ => none)) target_pc s_p P_p post oom) :
    SepWP (tierCCoarsePC27.rebase tierCCoarsePl27.base (fun _ => none)) target_pc s
      ((tierCEnframeStoreAddrs.ctx ↦ₛ st0.ctx.toBytes) ∗
       ByteMap st0.masterDom (OwnedRwByte st0) st0.byteVal ∗ F)
      post oom := by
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
  refine SepWP.seq (mid := tierCCoarsePl27.base + 232#64)
    (Mid := fun s1 P1 =>
      (s1.sp = s0.sp - 80#64 ∧ s1.brk = s.brk ∧ s1.mem = s.mem ∧ s1.physMemAvail = s.physMemAvail ∧
       MallocngProcPreserved s0 s1 ∧ MallocImplUntouchedCS s0 s1 ∧
       s1.readReg64 (.gpr 0#5) = BitVec.ofNat 64 (sc0 + 10) ∧
       s1.readReg64 (.gpr 1#5) = tierCEnframeStoreAddrs.ctx ∧
       s1.readReg64 (.gpr 19#5) = BitVec.ofNat 64 sc0 ∧
       s1.readReg64 (.gpr 20#5) = BitVec.ofNat 64 req ∧
       s1.readReg64 (.gpr 21#5) = BitVec.ofNat 64 sc0 ∧
       s1.readReg64 (.gpr 24#5) = pageOf tierCEnframeStoreAddrs.lock ∧
       s1.readReg64 (.gpr 25#5) = pageOf tierCEnframeStoreAddrs.ctx) ∧
      (P1 ⊢ (tierCEnframeStoreAddrs.ctx ↦ₛ ctxBs) ∗ ByteMap st0.masterDom (OwnedRwByte st0) st0.byteVal ∗ F)) ?_ ?_
  · skip
    wp_steps
    apply SepWP.done
    · simp
    · simp [hrun]
    · refine ⟨⟨by simp [hsp], rfl, rfl, rfl,
        by repeat (first | apply procPres_setPC | apply procPres_advancePC | apply procPres_setPState | apply procPres_writeReg64 | apply procPres_writeReg32); exact hProc,
        untouchedCS_step hcsHi (by simp) (by simp) (by simp) (by simp [calleeSavedVRegs]),
        by simp,
        by simp [arm64_norm],
        by simpa using hx19, by simpa using hx20, by simpa using hx21,
        by simpa using hx24, by simp [arm64_norm]⟩, Entails.refl _⟩
  · rintro s1 P1 hpc1 hrun1 ⟨⟨hsp1, hbrk1, hperm1, hphys1, hProc1, hcs1, hx0_1, hx1_1, hx19_1, hx20_1, hx21_1, hx24_1, hx25_1⟩, hP1⟩
    apply SepWP.weaken_pre hP1
    refine SepWP.step_ldr64
      (s' := (s1.writeReg64 (.gpr 22#5) (st0.ctx.active[sc0]'hAct0Lt)).setPC (tierCCoarsePl27.base + 236#64))
      hpc1 hrun1 (by simp only [arm64_norm]; rfl) rfl
      (ea := tierCEnframeStoreAddrs.ctx + BitVec.ofNat 64 (80 + 8 * sc0)) (wb := none)
      (by simp [evalAddrMode, extendVal, hx1_1, hx0_1, hShl10])
      (SepLoad64.of_pointsToBytes rfl (by omega) rfl)
      (by rw [applyWriteback, hGetAct0, BitVec.add_assoc]; rfl) ?_

    wp_steps
    wp_if hBrLe
    ·

      exact hTryAvail sc0 _ _ (Or.inl rfl) hsc0_lt hAct0Lt
        rfl (by simp [hrun1]) (by simp [hsp1]) hbrk1 hperm1 hphys1
        (by repeat (first | apply procPres_setPC | apply procPres_advancePC | apply procPres_setPState | apply procPres_writeReg64 | apply procPres_writeReg32); exact hProc1)
        (untouchedCS_step hcs1 (by simp) (by simp) (by simp) (by simp [calleeSavedVRegs]))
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
          rfl (by simp [hrun1]) (by simp [hsp1]) hbrk1 hperm1 hphys1
          (by repeat (first | apply procPres_setPC | apply procPres_advancePC | apply procPres_setPState | apply procPres_writeReg64 | apply procPres_writeReg32); exact hProc1)
          (untouchedCS_step hcs1 (by simp) (by simp) (by simp) (by simp [calleeSavedVRegs]))
          (by simpa using hx19_1) (by simpa using hx20_1)
          (by simpa using hx24_1) (by simpa using hx25_1)
          (by rw [← hCtxGen]; exact Entails.refl _)
      ·
        obtain ⟨hLe31, hNe6⟩ := hNotEq (by simpa [hx19_1, hTrSc0] using hBrEq)
        wp_steps
        wp_if hBrOdd
        ·

          exact hSlow sc0 _ _ (Or.inl rfl) hsc0_lt
            rfl (by simp [hrun1]) (by simp [hsp1]) hbrk1 hperm1 hphys1
            (by repeat (first | apply procPres_setPC | apply procPres_advancePC | apply procPres_setPState | apply procPres_writeReg64 | apply procPres_writeReg32); exact hProc1)
            (untouchedCS_step hcs1 (by simp) (by simp) (by simp) (by simp [calleeSavedVRegs]))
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
          refine SepWP.seq (mid := tierCCoarsePl27.base + 268#64)
            (Mid := fun s2 P2 =>
              (s2.sp = s0.sp - 80#64 ∧ s2.brk = s.brk ∧ s2.mem = s.mem ∧ s2.physMemAvail = s.physMemAvail ∧
               MallocngProcPreserved s0 s2 ∧ MallocImplUntouchedCS s0 s2 ∧
               s2.readReg64 (.gpr 1#5) = tierCEnframeStoreAddrs.ctx ∧
               s2.readReg64 (.gpr 19#5) = BitVec.ofNat 64 sc0 ∧
               s2.readReg64 (.gpr 20#5) = BitVec.ofNat 64 req ∧
               s2.readReg64 (.gpr 21#5) = BitVec.ofNat 64 (sc0 + 58) ∧
               s2.readReg64 (.gpr 24#5) = pageOf tierCEnframeStoreAddrs.lock ∧
               s2.readReg64 (.gpr 25#5) = pageOf tierCEnframeStoreAddrs.ctx) ∧
              (P2 ⊢ (tierCEnframeStoreAddrs.ctx ↦ₛ ctxBs) ∗ ByteMap st0.masterDom (OwnedRwByte st0) st0.byteVal ∗ F)) ?_ ?_
          · wp_steps
            apply SepWP.done
            · simp
            · simp [hrun1]
            · refine ⟨⟨by simp [hsp1], hbrk1, hperm1, hphys1,
                by repeat (first | apply procPres_setPC | apply procPres_advancePC | apply procPres_setPState | apply procPres_writeReg64 | apply procPres_writeReg32); exact hProc1,
                untouchedCS_step hcs1 (by simp) (by simp) (by simp) (by simp [calleeSavedVRegs]),
                by simpa using hx1_1, by simpa using hx19_1, by simpa using hx20_1,
                by simp,
                by simpa using hx24_1, by simpa using hx25_1⟩, Entails.refl _⟩
          · rintro s2 P2 hpc2 hrun2 ⟨⟨hsp2, hbrk2, hperm2, hphys2, hProc2, hcs2, hx1_2, hx19_2, hx20_2, hx21_2, hx24_2, hx25_2⟩, hP2⟩
            apply SepWP.weaken_pre hP2
            refine SepWP.step_ldr64
              (s' := (s2.writeReg64 (.gpr 0#5) (st0.ctx.usageByClass[sc0]'(by omega))).setPC (tierCCoarsePl27.base + 272#64))
              hpc2 hrun2 (by simp only [arm64_norm]; rfl) rfl
              (ea := tierCEnframeStoreAddrs.ctx + BitVec.ofNat 64 (464 + 8 * sc0)) (wb := none)
              (by simp [evalAddrMode, extendVal, hx1_2, hx21_2, hShl58])
              (SepLoad64.of_pointsToBytes rfl (by omega) rfl)
              (by rw [applyWriteback, hGetUse0, BitVec.add_assoc]; rfl) ?_

            wp_steps
            wp_if hBrUse0
            ·

              exact hSlow sc0 _ _ (Or.inl rfl) hsc0_lt
                rfl (by simp [hrun2]) (by simp [hsp2]) hbrk2 hperm2 hphys2
                (by repeat (first | apply procPres_setPC | apply procPres_advancePC | apply procPres_setPState | apply procPres_writeReg64 | apply procPres_writeReg32); exact hProc2)
                (untouchedCS_step hcs2 (by simp) (by simp) (by simp) (by simp [calleeSavedVRegs]))
                (by simpa using hx19_2) (by simpa using hx20_2)
                (by simpa using hx24_2) (by simpa using hx25_2)
                (by rw [← hCtxGen]; exact Entails.refl _)
            ·
              refine SepWP.seq (mid := tierCCoarsePl27.base + 292#64)
                (Mid := fun s3 P3 =>
                  (s3.sp = s0.sp - 80#64 ∧ s3.brk = s.brk ∧ s3.mem = s.mem ∧ s3.physMemAvail = s.physMemAvail ∧
                   MallocngProcPreserved s0 s3 ∧ MallocImplUntouchedCS s0 s3 ∧
                   s3.readReg64 (.gpr 0#5) = BitVec.ofNat 64 (sc0 + 1 + 58) ∧
                   s3.readReg64 (.gpr 1#5) = tierCEnframeStoreAddrs.ctx ∧
                   s3.readReg64 (.gpr 2#5) = BitVec.ofNat 64 (sc0 + 1) ∧
                   s3.readReg64 (.gpr 3#5) = BitVec.ofNat 64 (sc0 + 1 + 10) ∧
                   s3.readReg64 (.gpr 19#5) = BitVec.ofNat 64 sc0 ∧
                   s3.readReg64 (.gpr 20#5) = BitVec.ofNat 64 req ∧
                   s3.readReg64 (.gpr 24#5) = pageOf tierCEnframeStoreAddrs.lock ∧
                   s3.readReg64 (.gpr 25#5) = pageOf tierCEnframeStoreAddrs.ctx) ∧
                  (P3 ⊢ (tierCEnframeStoreAddrs.ctx ↦ₛ ctxBs) ∗ ByteMap st0.masterDom (OwnedRwByte st0) st0.byteVal ∗ F)) ?_ ?_
              · wp_steps
                apply SepWP.done
                · simp
                · simp [hrun2]
                · refine ⟨⟨by simp [hsp2], hbrk2, hperm2, hphys2,
                    by repeat (first | apply procPres_setPC | apply procPres_advancePC | apply procPres_setPState | apply procPres_writeReg64 | apply procPres_writeReg32); exact hProc2,
                    untouchedCS_step hcs2 (by simp) (by simp) (by simp) (by simp [calleeSavedVRegs]),
                    by simpa [hx19_2, hTrSc0, hOrr32, hOrr64, hZSc1, hSxSc1, hSxMSc1] using hAdd58_1,
                    by simpa using hx1_2,
                    by simpa [hx19_2, hTrSc0, hOrr32, hOrr64] using hZSc1,
                    by simpa [hx19_2, hTrSc0, hOrr32, hOrr64, hZSc1, hSxSc1, hSxMSc1] using hAdd10_1,
                    by simpa using hx19_2, by simpa using hx20_2,
                    by simpa using hx24_2, by simpa using hx25_2⟩, Entails.refl _⟩
              · rintro s3 P3 hpc3 hrun3 ⟨⟨hsp3, hbrk3, hperm3, hphys3, hProc3, hcs3, hx0_3, hx1_3, hx2_3, hx3_3, hx19_3, hx20_3, hx24_3, hx25_3⟩, hP3⟩
                apply SepWP.weaken_pre hP3
                refine SepWP.step_ldr64
                  (s' := (s3.writeReg64 (.gpr 22#5) (st0.ctx.active[sc0 + 1]'hAct1Lt)).setPC (tierCCoarsePl27.base + 296#64))
                  hpc3 hrun3 (by simp only [arm64_norm]; rfl) rfl
                  (ea := tierCEnframeStoreAddrs.ctx + BitVec.ofNat 64 (80 + 8 * (sc0 + 1))) (wb := none)
                  (by simp [evalAddrMode, extendVal, hx1_3, hx3_3, hShl10_1])
                  (SepLoad64.of_pointsToBytes rfl (by omega) rfl)
                  (by rw [applyWriteback, hGetAct1, BitVec.add_assoc]; rfl) ?_
                refine SepWP.step_ldr64 (pc := tierCCoarsePl27.base + 296#64)
                  (s' := ((s3.writeReg64 (.gpr 22#5) (st0.ctx.active[sc0 + 1]'hAct1Lt)).writeReg64
                    (.gpr 0#5) (st0.ctx.usageByClass[sc0 + 1]'(by omega))).setPC (tierCCoarsePl27.base + 300#64))
                  rfl (by simp [hrun3]) (by simp only [arm64_norm]; rfl) rfl
                  (ea := tierCEnframeStoreAddrs.ctx + BitVec.ofNat 64 (464 + 8 * (sc0 + 1))) (wb := none)
                  (by simp [evalAddrMode, extendVal, hx1_3, hx0_3, hShl58_1])
                  (SepLoad64.of_pointsToBytes rfl (by omega) rfl)
                  (by cases s3; rw [applyWriteback, hGetUse1, BitVec.add_assoc]; rfl) ?_
                refine SepWP.seq (mid := tierCCoarsePl27.base + 324#64)
                  (Mid := fun s4 P4 =>
                    (s4.sp = s0.sp - 80#64 ∧ s4.brk = s.brk ∧ s4.mem = s.mem ∧ s4.physMemAvail = s.physMemAvail ∧
                     MallocngProcPreserved s0 s4 ∧ MallocImplUntouchedCS s0 s4 ∧
                     s4.readReg64 (.gpr 2#5) = BitVec.ofNat 64 (sc0 + 1) ∧
                     s4.readReg64 (.gpr 19#5) = BitVec.ofNat 64 sc0 ∧
                     s4.readReg64 (.gpr 20#5) = BitVec.ofNat 64 req ∧
                     s4.readReg64 (.gpr 22#5) = st0.ctx.active[sc0 + 1]'hAct1Lt ∧
                     s4.readReg64 (.gpr 24#5) = pageOf tierCEnframeStoreAddrs.lock ∧
                     s4.readReg64 (.gpr 25#5) = pageOf tierCEnframeStoreAddrs.ctx) ∧
                    (P4 ⊢ (tierCEnframeStoreAddrs.ctx ↦ₛ ctxBs) ∗ ByteMap st0.masterDom (OwnedRwByte st0) st0.byteVal ∗ F)) ?_ ?_
                · skip
                  wp_steps
                  wp_if hCbzAct1
                  · wp_steps
                    apply SepWP.done
                    · simp
                    · simp [hrun3]
                    · refine ⟨⟨by simp [hsp3], hbrk3, hperm3, hphys3,
                        by repeat (first | apply procPres_setPC | apply procPres_advancePC | apply procPres_setPState | apply procPres_writeReg64 | apply procPres_writeReg32); exact hProc3,
                        untouchedCS_step hcs3 (by simp) (by simp) (by simp) (by simp [calleeSavedVRegs]),
                        by simpa using hx2_3, by simpa using hx19_3, by simpa using hx20_3,
                        by simp [hCbzAct1],
                        by simpa using hx24_3, by simpa using hx25_3⟩, Entails.refl _⟩
                  · have hAct1Ne : st0.ctx.active[sc0 + 1]'hAct1Lt ≠ 0#64 := by
                      intro hEq0; simp [hEq0] at hCbzAct1
                    have hwf_s : MallocngWF tierCEnframeStoreAddrs.base brkStart s.brk liveCost peakCost st0 := hwf0
                    obtain ⟨g1, hg1, hMetaEq1, _, _⟩ :=
                      active_head_group_of_nonzero hwf_s hAct1Lt hActL1Lt hAct1Ne
                    have hExt1 := meta_extract hwf_s hNoRes0 hg1
                    have hm1Len : g1.metaBytes.length = 40 := by simp [GroupDesc.metaBytes]
                    generalize hm1Gen : g1.metaBytes = m1Bs at hExt1 hm1Len
                    have hRearr1 : ((tierCEnframeStoreAddrs.ctx ↦ₛ ctxBs) ∗ ByteMap st0.masterDom (OwnedRwByte st0) st0.byteVal ∗ F) =
                        ((st0.ctx.active[sc0 + 1]'hAct1Lt ↦ₛ m1Bs) ∗
                         ((tierCEnframeStoreAddrs.ctx ↦ₛ ctxBs) ∗
                          ByteMap st0.masterDom (fun a => OwnedRwByte st0 a ∧ ¬ InRegion g1.metaPtr 40 a) st0.byteVal ∗ F)) := by
                      rw [hExt1, hMetaEq1]; ac_rfl
                    rw [hRearr1]
                    wp_steps
                    wp_if hAv1
                    · apply SepWP.done
                      · simp
                      · simp [hrun3]
                      · refine ⟨⟨by simp [hsp3], hbrk3, hperm3, hphys3,
                          by repeat (first | apply procPres_setPC | apply procPres_advancePC | apply procPres_setPState | apply procPres_writeReg64 | apply procPres_writeReg32); exact hProc3,
                          untouchedCS_step hcs3 (by simp) (by simp) (by simp) (by simp [calleeSavedVRegs]),
                          by simpa using hx2_3, by simpa using hx19_3, by simpa using hx20_3,
                          by simp, by simpa using hx24_3, by simpa using hx25_3⟩, ?_⟩
                        rw [← hRearr1]; exact Entails.refl _
                    · wp_steps
                      wp_if hFr1
                      · apply SepWP.done
                        · simp
                        · simp [hrun3]
                        · refine ⟨⟨by simp [hsp3], hbrk3, hperm3, hphys3,
                            by repeat (first | apply procPres_setPC | apply procPres_advancePC | apply procPres_setPState | apply procPres_writeReg64 | apply procPres_writeReg32); exact hProc3,
                            untouchedCS_step hcs3 (by simp) (by simp) (by simp) (by simp [calleeSavedVRegs]),
                            by simpa using hx2_3, by simpa using hx19_3, by simpa using hx20_3,
                            by simp, by simpa using hx24_3, by simpa using hx25_3⟩, ?_⟩
                          rw [← hRearr1]; exact Entails.refl _
                      · wp_steps
                        apply SepWP.done
                        · simp
                        · simp [hrun3]
                        · refine ⟨⟨by simp [hsp3], hbrk3, hperm3, hphys3,
                            by repeat (first | apply procPres_setPC | apply procPres_advancePC | apply procPres_setPState | apply procPres_writeReg64 | apply procPres_writeReg32); exact hProc3,
                            untouchedCS_step hcs3 (by simp) (by simp) (by simp) (by simp [calleeSavedVRegs]),
                            by simpa using hx2_3, by simpa using hx19_3, by simpa using hx20_3,
                            by simp, by simpa using hx24_3, by simpa using hx25_3⟩, ?_⟩
                          rw [← hRearr1]; exact Entails.refl _
                · rintro s4 P4 hpc4 hrun4 ⟨⟨hsp4, hbrk4, hperm4, hphys4, hProc4, hcs4, hx2_4, hx19_4, hx20_4, hx22_4, hx24_4, hx25_4⟩, hP4⟩
                  apply SepWP.weaken_pre hP4

                  wp_steps
                  wp_if hBrHi
                  ·

                    exact hSlow sc0 _ _ (Or.inl rfl) hsc0_lt
                      rfl (by simp [hrun4]) (by simp [hsp4]) hbrk4 hperm4 hphys4
                      (by repeat (first | apply procPres_setPC | apply procPres_advancePC | apply procPres_setPState | apply procPres_writeReg64 | apply procPres_writeReg32); exact hProc4)
                      (untouchedCS_step hcs4 (by simp) (by simp) (by simp) (by simp [calleeSavedVRegs]))
                      (by simpa using hx19_4) (by simpa using hx20_4)
                      (by simpa using hx24_4) (by simpa using hx25_4)
                      (by rw [← hCtxGen]; exact Entails.refl _)
                  ·
                    refine SepWP.seq (mid := tierCCoarsePl27.base + 336#64)
                      (Mid := fun s5 P5 =>
                        (s5.sp = s0.sp - 80#64 ∧ s5.brk = s.brk ∧ s5.mem = s.mem ∧ s5.physMemAvail = s.physMemAvail ∧
                         MallocngProcPreserved s0 s5 ∧ MallocImplUntouchedCS s0 s5 ∧
                         s5.readReg64 (.gpr 19#5) = BitVec.ofNat 64 (sc0 + 1) ∧
                         s5.readReg64 (.gpr 20#5) = BitVec.ofNat 64 req ∧
                         s5.readReg64 (.gpr 22#5) = st0.ctx.active[sc0 + 1]'hAct1Lt ∧
                         s5.readReg64 (.gpr 24#5) = pageOf tierCEnframeStoreAddrs.lock ∧
                         s5.readReg64 (.gpr 25#5) = pageOf tierCEnframeStoreAddrs.ctx) ∧
                        (P5 ⊢ (tierCEnframeStoreAddrs.ctx ↦ₛ st0.ctx.toBytes) ∗
                          ByteMap st0.masterDom (OwnedRwByte st0) st0.byteVal ∗ F)) ?_ ?_
                    · skip
                      wp_steps
                      apply SepWP.done
                      · simp
                      · simp [hrun4]
                      · refine ⟨⟨by simp [hsp4], hbrk4, hperm4, hphys4,
                          by repeat (first | apply procPres_setPC | apply procPres_advancePC | apply procPres_setPState | apply procPres_writeReg64 | apply procPres_writeReg32); exact hProc4,
                          untouchedCS_step hcs4 (by simp) (by simp) (by simp) (by simp [calleeSavedVRegs]),
                          by apply BitVec.eq_of_toNat_eq; simp; omega,
                          by simpa using hx20_4, by simpa using hx22_4,
                          by simpa using hx24_4, by simpa using hx25_4⟩, ?_⟩
                        rw [← hCtxGen]; exact Entails.refl _
                    · rintro s5 P5 hpc5 hrun5 ⟨⟨hsp5, hbrk5, hperm5, hphys5, hProc5, hcs5, hx19_5, hx20_5, hx22_5, hx24_5, hx25_5⟩, hP5⟩

                      exact hTryAvail (sc0 + 1) s5 P5 (Or.inr ⟨hGe4, hLe31, hNe6, hEven, rfl⟩) hSc1Lt hAct1Lt
                        hpc5 hrun5 hsp5 hbrk5 hperm5 hphys5 hProc5 hcs5
                        hx19_5 hx20_5 hx22_5 hx24_5 hx25_5 hP5


end CaseStudies.AlloyRlp.Proofs
