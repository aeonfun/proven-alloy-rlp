module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawMallocEnframeHead

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
set_option Elab.async false

/-! Actual block27 enframe stores. Every offset, redzone and residual-size
branch follows the retained instructions; caller resources are framed. -/

private theorem enframe_bv_aux (n idx totOff16 res : Nat) (hn : n ≤ 255) (hi : idx ≤ 31) :
    (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 n)) = 0#64 → n = 0) ∧
    BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 n)) <<< 4) = BitVec.ofNat 32 n <<< 4 ∧
    BitVec.truncate 16 (BitVec.truncate 32 (BitVec.ofNat 64 n)) = BitVec.ofNat 16 n ∧
    BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 idx)) &&& 255#64 = BitVec.ofNat 64 idx ∧
    BitVec.zeroExtend 8 (BitVec.ofNat 64 idx) = BitVec.ofNat 8 idx ∧
    BitVec.truncate 16 (BitVec.truncate 32 (BitVec.ofNat 64 totOff16)) = BitVec.ofNat 16 totOff16 ∧
    BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 idx)) &&& 31#64 = BitVec.ofNat 64 idx ∧
    BitVec.zeroExtend 8 (BitVec.ofNat 64 (min res 5 <<< 5)) + BitVec.zeroExtend 8 (BitVec.ofNat 64 idx) =
      BitVec.truncate 8 (BitVec.ofNat 32 (min res 5 <<< 5) + BitVec.ofNat 32 idx) ∧
    BitVec.zeroExtend 64 (BitVec.ofNat 8 idx) = BitVec.ofNat 64 idx ∧
    BitVec.setWidth 64 (BitVec.ofNat 32 idx) = BitVec.ofNat 64 idx ∧
    (res ≤ 4 → BitVec.zeroExtend 64 (BitVec.truncate 32 ((BitVec.zeroExtend 64 (BitVec.ofNat 32 res) &&& 7#64) <<< 5)) =
      BitVec.ofNat 64 (min res 5 <<< 5)) ∧
    (∀ a b : BitVec 32, a - b = BitVec.ofNat 32 res → res < 1048576 → ((a = b) ↔ res = 0)) := by
  have hI : (List.range 32).all (fun k =>
    decide (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 k)) &&& 255#64 = BitVec.ofNat 64 k ∧
      BitVec.zeroExtend 8 (BitVec.ofNat 64 k) = BitVec.ofNat 8 k ∧
      BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 k)) &&& 31#64 = BitVec.ofNat 64 k ∧
      BitVec.zeroExtend 64 (BitVec.ofNat 8 k) = BitVec.ofNat 64 k ∧
      BitVec.setWidth 64 (BitVec.ofNat 32 k) = BitVec.ofNat 64 k)) = true := by decide
  have hR : (List.range 5).all (fun r =>
    decide (BitVec.zeroExtend 64 (BitVec.truncate 32 ((BitVec.zeroExtend 64 (BitVec.ofNat 32 r) &&& 7#64) <<< 5)) =
      BitVec.ofNat 64 (min r 5 <<< 5))) = true := by decide
  obtain ⟨h4, h5, h7, h9, h10⟩ := of_decide_eq_true (List.all_eq_true.mp hI idx (List.mem_range.mpr (by omega)))
  have hMin : min res 5 ≤ 5 := Nat.min_le_right _ _
  have hShl : BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 n)) <<< 4) =
      BitVec.ofNat 32 n <<< 4 := by apply BitVec.eq_of_toNat_eq; simp [Nat.shiftLeft_eq]
  refine ⟨by bv_omega, hShl, by bv_omega, h4, h5, by bv_omega, h7, by bv_omega, h9, h10,
    fun hLe => of_decide_eq_true (List.all_eq_true.mp hR res (List.mem_range.mpr (by omega))), ?_⟩
  intro a b hab hr; constructor <;> intro h
  · have : BitVec.ofNat 32 res = 0#32 := by rw [← hab, h, BitVec.sub_self]
    bv_omega
  · subst h; bv_omega

private theorem setPC_pres {framePtr : BitVec 64} {phys : Nat} {s0 s : State} (pc : BitVec 64)
    (hP : MallocngProcPreserved s0 s) (hU : RawMallocEnframePreserved s0 s framePtr phys) :
    (s.setPC pc).pc = pc ∧ (s.setPC pc).status = s.status ∧ (s.setPC pc).sp = s.sp ∧
    (s.setPC pc).brk = s.brk ∧ (s.setPC pc).mem.perm = s.mem.perm ∧
    MallocngProcPreserved s0 (s.setPC pc) ∧ RawMallocEnframePreserved s0 (s.setPC pc) framePtr phys := by
  cases s; exact ⟨rfl, rfl, rfl, rfl, rfl, hP, hU⟩

theorem raw_malloc_enframe_step1 [RlpRawPlaced] {framePtr : BitVec 64} {phys : Nat}
    {s0 s : State} {F : SepProp} {oom : State → SepProp}
    {start storage metaPtr : BitVec 64} {stride req idx off : Nat}
    {slotBs metaBytes : List (BitVec 8)}
    (hFit0 : req + 4 ≤ stride) (hFit : 16 * off + req ≤ stride - 4) (hOff255 : off ≤ 255)
    (hSlotLen : slotBs.length = stride) (hMetaLen : metaBytes.length = 40)
    (hMemGet : pack64 (metaBytes.getD 16 0#8) (metaBytes.getD 17 0#8) (metaBytes.getD 18 0#8) (metaBytes.getD 19 0#8)
      (metaBytes.getD 20 0#8) (metaBytes.getD 21 0#8) (metaBytes.getD 22 0#8) (metaBytes.getD 23 0#8) + 16#64 = storage)
    (hOffSE : BitVec.signExtend 64 (BitVec.ofNat 32 off <<< 4) = BitVec.ofNat 64 (16 * off))
    (hpc : s.pc = rawPl27.base + 964#64)
    (hrun : s.status = .Running) (hsp : s.sp = s0.sp - 80#64)
    (hProc : MallocngProcPreserved s0 s) (hcsHi : RawMallocEnframePreserved s0 s framePtr phys)
    (hx0 : s.readReg64 (.gpr 0#5) = start) (hx1 : s.readReg64 (.gpr 1#5) = BitVec.ofNat 64 off)
    (hx2 : s.readReg64 (.gpr 2#5) = storage) (hx4 : s.readReg64 (.gpr 4#5) = 0#64)
    (hx6 : s.readReg64 (.gpr 6#5) = start + BitVec.ofNat 64 (stride - 4))
    (hx20 : s.readReg64 (.gpr 20#5) = BitVec.ofNat 64 req)
    (hx22 : s.readReg64 (.gpr 22#5) = metaPtr) (hx23 : s.readReg64 (.gpr 23#5) = BitVec.ofNat 64 idx) :
    SepWP (rawPC27.rebase rawPl27.base (fun _ => none)) (rawPl27.base + 1000#64) s
      (((start - 4#64) ↦ₛ slotBs) ∗ (metaPtr ↦ₛ metaBytes) ∗ F)
      (fun s1 P1 =>
        (s1.sp = s0.sp - 80#64 ∧ s1.brk = s.brk ∧ s1.mem.perm = s.mem.perm ∧
         MallocngProcPreserved s0 s1 ∧ RawMallocEnframePreserved s0 s1 framePtr phys ∧
         s1.readReg64 (.gpr 0#5) = start + BitVec.ofNat 64 (16 * off) ∧
         s1.readReg64 (.gpr 2#5) = storage ∧ s1.readReg64 (.gpr 4#5) = 0#64 ∧
         s1.readReg64 (.gpr 6#5) = start + BitVec.ofNat 64 (stride - 4) ∧
         s1.readReg64 (.gpr 20#5) = BitVec.ofNat 64 req ∧ s1.readReg64 (.gpr 23#5) = BitVec.ofNat 64 idx) ∧
        (P1 ⊢ ((start - 4#64) ↦ₛ enframeB1 slotBs off) ∗ (metaPtr ↦ₛ metaBytes) ∗ F))
      oom := by
  obtain ⟨hZeroEq, hShlEq, hTr16, _, _, _, _, _, _, _, _, _⟩ := enframe_bv_aux off 0 0 0 hOff255 (Nat.zero_le _)
  wp_steps
  wp_if hcond
  · have hOff0 : off = 0 := hZeroEq hcond
    have hPres := setPC_pres (rawPl27.base + 1000#64) hProc hcsHi
    apply SepWP.done; · exact hPres.1
    · exact hPres.2.1.trans hrun
    · refine ⟨⟨hPres.2.2.1.trans hsp, hPres.2.2.2.1, hPres.2.2.2.2.1, hPres.2.2.2.2.2.1, hPres.2.2.2.2.2.2,
        ?_, (State.readReg64_setPC ..).trans hx2, (State.readReg64_setPC ..).trans hx4,
        (State.readReg64_setPC ..).trans hx6, (State.readReg64_setPC ..).trans hx20,
        (State.readReg64_setPC ..).trans hx23⟩, ?_⟩
      · rw [State.readReg64_setPC, hx0, hOff0]; exact (BitVec.add_zero start).symm
      · dsimp only [enframeB1]; rw [ite_eq_left hOff0]; exact Entails.refl _
  · have hOffNe : off ≠ 0 := fun h0 => hcond (by subst h0; rfl)
    wp_steps 2
    wp_str8_perm m1 hm1
    wp_str16_perm m2 hm2
    wp_step
    wp_str8_perm m3 hm3
    wp_steps 2
    apply SepWP.done; · rfl
    · exact hrun
    · refine ⟨⟨by simpa using hsp, rfl, by simpa using hm3.trans (hm2.trans hm1), hProc,
        raw_malloc_enframe_preserved_step hcsHi (by simp) (by simp) (by simp) rfl (by simp) (by simp),
        by simp, ?_, by simpa using hx4, by simpa using hx6, by simpa using hx20, by simpa using hx23⟩, ?_⟩
      · simp [← ByteSlice.pack64_eq_readLE_8]
        simpa only [List.getD_eq_getElem?_getD] using hMemGet
      · dsimp only [enframeB1]; rw [ite_eq_right hOffNe]; exact Entails.refl _

theorem raw_malloc_enframe_step2 [RlpRawPlaced] {framePtr : BitVec 64} {phys : Nat}
    {s0 s1 : State} {F : SepProp} {oom : State → SepProp}
    {start storage : BitVec 64} {stride req idx off totOff16 res : Nat}
    {bs1 : List (BitVec 8)}
    (hFit0 : req + 4 ≤ stride) (hFit : 16 * off + req ≤ stride - 4) (hIdx31 : idx ≤ 31)
    (hResEq : res = stride - 4 - (16 * off + req)) (hResLt : res < 1048576)
    (hLen1 : bs1.length = stride)
    (hLen2 : (enframeB2 bs1 off idx totOff16).length = stride)
    (hLen3 : (enframeB3 (enframeB2 bs1 off idx totOff16) off req stride res).length = stride)
    (hBs3Idx : (enframeB3 (enframeB2 bs1 off idx totOff16) off req stride res).getD (16 * off + 1) 0#8 = BitVec.ofNat 8 idx)
    (hPS4 : (start + BitVec.ofNat 64 (16 * off) - storage) >>> 4 = BitVec.ofNat 64 totOff16)
    (hSub32 : BitVec.truncate 32 ((start + BitVec.ofNat 64 (stride - 4)) - (start + BitVec.ofNat 64 (16 * off))) -
      BitVec.truncate 32 (BitVec.ofNat 64 req) = BitVec.ofNat 32 res)
    (hNegAddr : res ≠ 0 → (start + BitVec.ofNat 64 (stride - 4)) + BitVec.signExtend 64 (0#32 - BitVec.ofNat 32 res) =
      start - 4#64 + BitVec.ofNat 64 (4 + 16 * off + req))
    (hSle4 : res ≠ 0 → (BitVec.ofNat 32 res).sle 4#32 = decide (res ≤ 4))
    (hpc1 : s1.pc = rawPl27.base + 1000#64) (hrun1 : s1.status = .Running)
    (hProc1 : MallocngProcPreserved s0 s1) (hcs1 : RawMallocEnframePreserved s0 s1 framePtr phys)
    (hx0_1 : s1.readReg64 (.gpr 0#5) = start + BitVec.ofNat 64 (16 * off))
    (hx2_1 : s1.readReg64 (.gpr 2#5) = storage) (hx4_1 : s1.readReg64 (.gpr 4#5) = 0#64)
    (hx6_1 : s1.readReg64 (.gpr 6#5) = start + BitVec.ofNat 64 (stride - 4))
    (hx20_1 : s1.readReg64 (.gpr 20#5) = BitVec.ofNat 64 req)
    (hx23_1 : s1.readReg64 (.gpr 23#5) = BitVec.ofNat 64 idx) :
    SepWP (rawPC27.rebase rawPl27.base (fun _ => none)) (rawPl27.base + 1064#64) s1
      (((start - 4#64) ↦ₛ bs1) ∗ F)
      (fun s2 P2 =>
        (s2.sp = s1.sp ∧ s2.brk = s1.brk ∧ s2.mem.perm = s1.mem.perm ∧
         MallocngProcPreserved s0 s2 ∧ RawMallocEnframePreserved s0 s2 framePtr phys ∧
         s2.readReg64 (.gpr 0#5) = start + BitVec.ofNat 64 (16 * off) ∧
         s2.readReg64 (.gpr 1#5) = BitVec.ofNat 64 idx ∧
         s2.readReg64 (.gpr 4#5) = BitVec.ofNat 64 (min res 5 <<< 5)) ∧
        (P2 ⊢ ((start - 4#64) ↦ₛ enframeB3 (enframeB2 bs1 off idx totOff16) off req stride res) ∗ F))
      oom := by
  subst hResEq
  obtain ⟨_, _, _, hIdx255, hIdxZ8, hTot16, _, _, hIdxZ64, hIdxSW, hLe4R, hEqRes0⟩ :=
    enframe_bv_aux 0 idx totOff16 (stride - 4 - (16 * off + req)) (Nat.zero_le _) hIdx31
  wp_steps 2
  wp_str8_perm m1 hm1
  wp_steps 2
  wp_str16_perm m2 hm2
  wp_step
  wp_conv_pre => change ((start - 4#64) ↦ₛ enframeB2 bs1 off idx totOff16) ∗ F
  wp_step
  wp_if hBeq
  · have hRes0 : stride - 4 - (16 * off + req) = 0 := (hEqRes0 _ _ hSub32 hResLt).mp hBeq
    apply SepWP.done; · rfl
    · exact hrun1
    · refine ⟨⟨rfl, rfl, by simpa using hm2.trans hm1, hProc1,
        raw_malloc_enframe_preserved_step hcs1 (by simp) (by simp) (by simp) rfl rfl rfl,
        by simpa using hx0_1, by simp [hIdxSW], ?_⟩, ?_⟩
      · rw [hRes0]; simpa using hx4_1
      · dsimp only [enframeB3]; rw [ite_eq_left hRes0]; exact Entails.refl _
  · have hResNe : stride - 4 - (16 * off + req) ≠ 0 := fun h0 => hBeq ((hEqRes0 _ _ hSub32 hResLt).mpr h0)
    have hAddrN := hNegAddr hResNe
    have hSle := hSle4 hResNe
    wp_steps 2
    wp_str8_perm m3 hm3
    wp_step
    wp_if hLeCond
    · have hLe4 : stride - 4 - (16 * off + req) ≤ 4 := of_decide_eq_true hLeCond
      have hShl4 := hLe4R hLe4
      wp_steps
      have hMinSW : BitVec.setWidth 64 (BitVec.ofNat 32 (min (stride - 4 - (16 * off + req)) 5 <<< 5)) =
          BitVec.ofNat 64 (min (stride - 4 - (16 * off + req)) 5 <<< 5) := by
        have : min (stride - 4 - (16 * off + req)) 5 ≤ 5 := Nat.min_le_right _ _
        bv_omega
      have hB3Eq : enframeB3 (enframeB2 bs1 off idx totOff16) off req stride (stride - 4 - (16 * off + req)) =
          ByteSlice.write8 (enframeB2 bs1 off idx totOff16) (4 + 16 * off + req) 0#8 := by
        dsimp only [enframeB3]; rw [ite_eq_right hResNe, ite_eq_left hLe4]
      apply SepWP.done; · rfl
      · exact hrun1
      · refine ⟨⟨rfl, rfl, by simpa using hm3.trans (hm2.trans hm1), hProc1,
          raw_malloc_enframe_preserved_step hcs1 (by simp) (by simp) (by simp) rfl rfl rfl,
          by simpa using hx0_1, ?_, by simp [hMinSW]⟩, by rw [hB3Eq]; exact Entails.refl _⟩
        simp only [State.readReg64_setMem, State.readReg64_setPC, State.readReg64_setPState,
          State.readReg64_writeReg64, ← hB3Eq, hBs3Idx]
        exact hIdxZ64
    · have hGe5 : 5 ≤ stride - 4 - (16 * off + req) := by
        have := of_decide_eq_false (Bool.eq_false_of_ne_true hLeCond); omega
      wp_str8_perm m4 hm4
      wp_step
      wp_str32_perm m5 hm5
      wp_step
      have hS5 : stride - 4 - 1 = stride - 5 := by omega
      have hB3Eq : enframeB3 (enframeB2 bs1 off idx totOff16) off req stride (stride - 4 - (16 * off + req)) =
          ByteSlice.write32 (ByteSlice.write8 (ByteSlice.write8 (enframeB2 bs1 off idx totOff16)
            (4 + 16 * off + req) 0#8) (stride - 5) 0#8) (stride - 4)
            (BitVec.ofNat 32 (stride - 4 - (16 * off + req))) := by
        dsimp only [enframeB3]; rw [ite_eq_right hResNe, ite_eq_right (by omega)]
      apply SepWP.done; · rfl
      · exact hrun1
      · refine ⟨⟨rfl, rfl, by simpa using hm5.trans (hm4.trans (hm3.trans (hm2.trans hm1))), hProc1,
          raw_malloc_enframe_preserved_step hcs1 (by simp) (by simp) (by simp) rfl rfl rfl,
          by simpa using hx0_1, ?_, ?_⟩, by rw [hS5, hB3Eq]; exact Entails.refl _⟩
        · simp only [State.readReg64_setMem, State.readReg64_setPC, State.readReg64_setPState,
            State.readReg64_writeReg64, hS5, ← hB3Eq, hBs3Idx]
          exact hIdxZ64
        · rw [show min (stride - 4 - (16 * off + req)) 5 = 5 by omega]; simp


/-- Final header byte store stops before the already proved real epilogue. -/
theorem raw_malloc_enframe_step3 [RlpRawPlaced] {framePtr : BitVec 64} {phys : Nat}
    {s0 s : State} {F : SepProp} {oom : State → SepProp}
    {start : BitVec 64} {stride idx off res : Nat} {bs3 : List (BitVec 8)}
    (hFit : 16 * off + 4 ≤ stride) (hIdx31 : idx ≤ 31) (hLen3 : bs3.length = stride)
    (hR5Or : BitVec.truncate 8 (BitVec.ofNat 32 (min res 5 <<< 5) + BitVec.ofNat 32 idx) =
      BitVec.ofNat 8 ((min res 5 <<< 5) ||| idx))
    (hpc : s.pc = rawPl27.base + 1064#64) (hrun : s.status = .Running)
    (hProc : MallocngProcPreserved s0 s) (hcs : RawMallocEnframePreserved s0 s framePtr phys)
    (hx0 : s.readReg64 .x0 = start + BitVec.ofNat 64 (16 * off))
    (hx1 : s.readReg64 .x1 = BitVec.ofNat 64 idx)
    (hx4 : s.readReg64 .x4 = BitVec.ofNat 64 (min res 5 <<< 5)) :
    SepWP (rawPC27.rebase rawPl27.base (fun _ => none)) (rawPl27.base + 1076#64) s
      (((start - 4#64) ↦ₛ bs3) ∗ F)
      (fun sf Q =>
        (sf.sp = s.sp ∧ sf.brk = s.brk ∧ sf.mem.perm = s.mem.perm ∧
          MallocngProcPreserved s0 sf ∧ RawMallocEnframePreserved s0 sf framePtr phys ∧
          sf.readReg64 .x0 = start + BitVec.ofNat 64 (16 * off)) ∧
        (Q ⊢ ((start - 4#64) ↦ₛ ByteSlice.write8 bs3 (16 * off + 1)
          (BitVec.ofNat 8 ((min res 5 <<< 5) ||| idx))) ∗ F)) oom := by
  obtain ⟨_, _, _, _, _, _, hIdx31M, hAdd8, _, _, _, _⟩ :=
    enframe_bv_aux 0 idx 0 res (Nat.zero_le _) hIdx31
  wp_steps 2
  wp_str8_perm m1 hm1
  apply SepWP.done (by simp [arm64_norm]) (by simp [arm64_norm, hrun])
  refine ⟨⟨rfl, rfl, by simpa using hm1, hProc,
    raw_malloc_enframe_preserved_step hcs (by simp) (by simp) (by simp) rfl rfl rfl,
    by simpa using hx0⟩, ?_⟩
  exact Entails.refl _

theorem raw_malloc_enframe_return [RlpRawPlaced] {framePtr : BitVec 64} {phys : Nat}
    {s0 s2 : State} {F : SepProp} {oom : State → SepProp}
    {start : BitVec 64} {stride idx off res : Nat}
    {bs3 : List (BitVec 8)}
    (hFit : 16 * off + 4 ≤ stride) (hIdx31 : idx ≤ 31) (hLen3 : bs3.length = stride)
    (hR5Or : BitVec.truncate 8 (BitVec.ofNat 32 (min res 5 <<< 5) + BitVec.ofNat 32 idx) =
      BitVec.ofNat 8 ((min res 5 <<< 5) ||| idx))
    (hpc2 : s2.pc = rawPl27.base + 1064#64) (hrun2 : s2.status = .Running)
    (hsp2 : s2.sp = s0.sp - 80#64) (hsp_align : s0.sp &&& 15#64 = 0#64)
    (hProc2 : MallocngProcPreserved s0 s2) (hcs2 : RawMallocEnframePreserved s0 s2 framePtr phys)
    (hx0_2 : s2.readReg64 (.gpr 0#5) = start + BitVec.ofNat 64 (16 * off))
    (hx1_2 : s2.readReg64 (.gpr 1#5) = BitVec.ofNat 64 idx)
    (hx4_2 : s2.readReg64 (.gpr 4#5) = BitVec.ofNat 64 (min res 5 <<< 5)) :
    SepWP (rawPC27.rebase rawPl27.base (fun _ => none)) (s0.readReg64 (.gpr 30#5)) s2
      (MallocImplSavedRegs s0 (s0.sp - 80#64) ∗ ((start - 4#64) ↦ₛ bs3) ∗ F)
      (fun sf P_f =>
        sf.sp = s0.sp ∧ sf.brk = s2.brk ∧ sf.mem.perm = s2.mem.perm ∧
        MallocngProcPreserved s0 sf ∧ CalleeSavedPreserved s0 sf ∧ sf.physMemAvail = s2.physMemAvail ∧
        sf.readReg64 (.gpr 0#5) = start + BitVec.ofNat 64 (16 * off) ∧
        (P_f ⊢ MallocImplSavedRegs s0 (s0.sp - 80#64) ∗
          ((start - 4#64) ↦ₛ ByteSlice.write8 bs3 (16 * off + 1) (BitVec.ofNat 8 ((min res 5 <<< 5) ||| idx))) ∗ F))
      oom := by
  obtain ⟨_, _, _, _, _, _, hIdx31M, hAdd8, _, _, _, _⟩ := enframe_bv_aux 0 idx 0 res (Nat.zero_le _) hIdx31
  wp_conv_pre => unfold MallocImplSavedRegs; simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  apply SepWP.exists_left; intro vPad
  wp_steps 2
  wp_str8_perm m1 hm1
  wp_steps 6
  apply SepWP.done; · rfl
  · exact hrun2
  refine ⟨rfl, rfl, by simpa using hm1, hProc2, ?_, rfl, by simpa using hx0_2, ?_⟩
  · rcases hcs2.1 with ⟨h26, h27, h28, hv⟩
    refine ⟨by simp, by simp, by simp, by simp, by simp, by simp, by simp,
      by simpa using h26, by simpa using h27, by simpa using h28, by simp, ?_⟩
    simpa [calleeSavedVRegs] using hv
  · refine sepConj_mono ?_ (Entails.refl _)
    unfold MallocImplSavedRegs
    exact sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _)
      (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _)
      (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _) (sepConj_mono (Entails.refl _)
        (Entails.sepExists_intro vPad)))))))))


end CaseStudies.AlloyRlp.Proofs.Raw
