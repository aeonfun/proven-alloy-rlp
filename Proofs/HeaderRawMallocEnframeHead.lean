module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawMallocEpilogue

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
set_option Elab.async false

/-- Registers are anchored to malloc entry; the physical budget is
anchored separately to the current instruction cut after allocating calls. -/
def RawMallocEnframePreserved (entry sf : State) (framePtr : BitVec 64) (phys : Nat) : Prop :=
  MallocImplUntouchedCS entry sf ∧ sf.readReg64 .fp = framePtr ∧
    sf.physMemAvail = phys

theorem raw_malloc_enframe_preserved_step {entry s sf : State} {framePtr : BitVec 64} {phys : Nat}
    (h : RawMallocEnframePreserved entry s framePtr phys)
    (h26 : sf.readReg64 .x26 = s.readReg64 .x26)
    (h27 : sf.readReg64 .x27 = s.readReg64 .x27)
    (h28 : sf.readReg64 .x28 = s.readReg64 .x28)
    (hv : calleeSavedVRegs sf = calleeSavedVRegs s)
    (hfp : sf.readReg64 .fp = s.readReg64 .fp)
    (hp : sf.physMemAvail = s.physMemAvail) : RawMallocEnframePreserved entry sf framePtr phys :=
  ⟨untouchedCS_step h.1 h26 h27 h28 hv, hfp.trans h.2.1, hp.trans h.2.2⟩

/-! Actual block27 stride lookup and enframe head/mask instructions. The
arithmetic helpers follow the upstream placed proof; instruction fetches are
proved for the retained Tier C block. Physical budget and frame pointer are
retained explicitly for caller composition. -/

private theorem getStride_bv_helpers :
    (∀ b : BitVec 8, BitVec.zeroExtend 64 (BitVec.zeroExtend 32 b) = BitVec.zeroExtend 64 b) ∧
    (∀ h : BitVec 16, BitVec.zeroExtend 64 (BitVec.zeroExtend 32 h) = BitVec.zeroExtend 64 h) ∧
    (∀ b : BitVec 8, BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 b)) = BitVec.zeroExtend 64 b) ∧
    (∀ h : BitVec 16, BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 h)) = BitVec.zeroExtend 64 h) ∧
    (∀ u : BitVec 64, (u == 0#64) = true → (u != 0#64) = false) ∧
    (∀ u : BitVec 64, (u == 0#64) = false → (u != 0#64) = true) :=
  ⟨fun _ => by bv_bits, fun _ => by bv_bits, fun _ => by bv_bits, fun _ => by bv_bits,
   fun _ h => by revert h; bv_bits, fun _ h => by revert h; bv_bits⟩

theorem raw_malloc_getStride_ldr8_step [RlpRawPlaced] {framePtr : BitVec 64} {phys : Nat}
    {s0 s : State} {G : SepProp} {metaPtr packedWord cycVal : BitVec 64}
    {metaBytes : List (BitVec 8)} {req idx : Nat}
    (hMetaLen : metaBytes.length = 40)
    (hPk : pack64 (metaBytes.getD 32 0#8) (metaBytes.getD 33 0#8) (metaBytes.getD 34 0#8) (metaBytes.getD 35 0#8)
      (metaBytes.getD 36 0#8) (metaBytes.getD 37 0#8) (metaBytes.getD 38 0#8) (metaBytes.getD 39 0#8) = packedWord)
    (hB0 : (BitVec.zeroExtend 64 (metaBytes.getD 32 0#8) &&& 0x1f#64 == 0#64) = true)
    (_hB0N : (BitVec.zeroExtend 64 (metaBytes.getD 32 0#8) &&& 0x1f#64 != 0#64) = false)
    (hpc : s.pc = rawPl27.base + 420#64) (hrun : s.status = .Running)
    (hProc : MallocngProcPreserved s0 s) (hcsHi : RawMallocEnframePreserved s0 s framePtr phys)
    (hx19 : s.readReg64 (.gpr 19#5) = cycVal) (hx20 : s.readReg64 (.gpr 20#5) = BitVec.ofNat 64 req)
    (hx21 : s.readReg64 (.gpr 21#5) = BitVec.ofNat 64 idx) (hx22 : s.readReg64 (.gpr 22#5) = metaPtr)
    (hx23 : s.readReg64 (.gpr 23#5) = BitVec.ofNat 64 idx) :
    SepWP (rawPC27.rebase rawPl27.base (fun _ => none)) (rawPl27.base + 436#64) s ((metaPtr ↦ₛ metaBytes) ∗ G)
      (fun s1 P1 =>
        (s1.sp = s.sp ∧ s1.brk = s.brk ∧ s1.mem.perm = s.mem.perm ∧
         MallocngProcPreserved s0 s1 ∧ RawMallocEnframePreserved s0 s1 framePtr phys ∧
         s1.readReg64 (.gpr 4#5) = packedWord ∧
         s1.readReg64 (.gpr 19#5) = cycVal ∧ s1.readReg64 (.gpr 20#5) = BitVec.ofNat 64 req ∧
         s1.readReg64 (.gpr 21#5) = BitVec.ofNat 64 idx ∧ s1.readReg64 (.gpr 22#5) = metaPtr ∧
         s1.readReg64 (.gpr 23#5) = BitVec.ofNat 64 idx) ∧
        (P1 ⊢ (metaPtr ↦ₛ metaBytes) ∗ G))
      (fun _ => ⌜False⌝) := by
  skip
  have hReadPk : ByteSlice.readLE metaBytes 32 8 = packedWord := by
    rw [← ByteSlice.pack64_eq_readLE_8]; dsimp only [Nat.reduceAdd]; exact hPk
  have hHide : Nonempty (PLift ((BitVec.zeroExtend 64 (metaBytes.getD 32 0#8) &&& 0x1f#64 == 0#64) = true ∧
    ByteSlice.readLE metaBytes 32 8 = packedWord)) := ⟨⟨⟨hB0, hReadPk⟩⟩⟩
  clear hPk hB0 hReadPk
  wp_step
  wp_step
  obtain ⟨⟨hB0, hReadPk⟩⟩ := hHide
  conv => arg 3; rw [hB0]
  clear hB0
  have hHide2 : Nonempty (PLift (ByteSlice.readLE metaBytes 32 8 = packedWord)) := ⟨⟨hReadPk⟩⟩
  clear hReadPk
  wp_steps 2
  obtain ⟨⟨hReadPk⟩⟩ := hHide2
  apply SepWP.done; · rfl
  · exact hrun
  · exact ⟨⟨rfl, rfl, rfl, hProc, raw_malloc_enframe_preserved_step hcsHi (by simp) (by simp) (by simp) rfl (by simp) (by simp),
      by simp [hReadPk], by simpa using hx19, by simpa using hx20, by simpa using hx21,
      by simpa using hx22, by simpa using hx23⟩, Entails.refl _⟩

theorem raw_malloc_getStride_step [RlpRawPlaced] {framePtr : BitVec 64} {phys : Nat}
    {s0 s : State} {F : SepProp} {metaPtr packedWord cycVal : BitVec 64}
    {metaBytes : List (BitVec 8)} {stride lastIdx sc req idx : Nat}
    (hMetaLen : metaBytes.length = 40)
    (hPk : pack64 (metaBytes.getD 32 0#8) (metaBytes.getD 33 0#8) (metaBytes.getD 34 0#8) (metaBytes.getD 35 0#8)
      (metaBytes.getD 36 0#8) (metaBytes.getD 37 0#8) (metaBytes.getD 38 0#8) (metaBytes.getD 39 0#8) = packedWord)
    (hTst0 : (((metaBytes.getD 32 0#8).zeroExtend 32).zeroExtend 64 &&& 0x1f#64 == 0#64) = decide (lastIdx = 0))
    (hZ : lastIdx = 0 → ((packedWord &&& 0xfffffffffffff000#64) == 0#64) = false ∧
      (packedWord &&& 0xfffffffffffff000#64) - 0x10#64 = BitVec.ofNat 64 stride)
    (hNZ : lastIdx ≠ 0 → sc < 48 ∧
      (((pack16 (metaBytes.getD 32 0#8) (metaBytes.getD 33 0#8)).zeroExtend 32).zeroExtend 64 >>> 6) &&& 0x3f#64 =
        BitVec.ofNat 64 sc ∧
      (BitVec.ofNat 64 sc <<< 1) = BitVec.ofNat 64 (2 * sc) ∧
      (((BitVec.ofNat 16 (sizeClass sc)).zeroExtend 32).zeroExtend 64 &&& 0xffff#64) <<< 4 = BitVec.ofNat 64 stride)
    (hpc : s.pc = rawPl27.base + 420#64) (hrun : s.status = .Running) (hsp : s.sp = s0.sp - 80#64)
    (hProc : MallocngProcPreserved s0 s) (hcsHi : RawMallocEnframePreserved s0 s framePtr phys)
    (hx19 : s.readReg64 (.gpr 19#5) = cycVal) (hx20 : s.readReg64 (.gpr 20#5) = BitVec.ofNat 64 req)
    (hx21 : s.readReg64 (.gpr 21#5) = BitVec.ofNat 64 idx) (hx22 : s.readReg64 (.gpr 22#5) = metaPtr)
    (hx23 : s.readReg64 (.gpr 23#5) = BitVec.ofNat 64 idx) :
    SepWP (rawPC27.rebase rawPl27.base (fun _ => none)) (rawPl27.base + 836#64) s
      ((metaPtr ↦ₛ metaBytes) ∗ ((rawPl27.ρ "__malloc_size_classes") ↦ᵣ sizeClassBytes) ∗ F)
      (fun s1 P1 =>
        (s1.sp = s0.sp - 80#64 ∧ s1.brk = s.brk ∧ s1.mem.perm = s.mem.perm ∧
         MallocngProcPreserved s0 s1 ∧ RawMallocEnframePreserved s0 s1 framePtr phys ∧
         s1.readReg64 (.gpr 4#5) = BitVec.ofNat 64 stride ∧ s1.readReg64 (.gpr 19#5) = cycVal ∧
         s1.readReg64 (.gpr 20#5) = BitVec.ofNat 64 req ∧ s1.readReg64 (.gpr 21#5) = BitVec.ofNat 64 idx ∧
         s1.readReg64 (.gpr 22#5) = metaPtr ∧ s1.readReg64 (.gpr 23#5) = BitVec.ofNat 64 idx) ∧
        (P1 ⊢ (metaPtr ↦ₛ metaBytes) ∗ ((rawPl27.ρ "__malloc_size_classes") ↦ᵣ sizeClassBytes) ∗ F))
      (fun _ => ⌜False⌝) := by
  have hScLen : sizeClassBytes.length = 96 := sizeClassBytes_length
  by_cases hL0 : lastIdx = 0
  · obtain ⟨hMNe0, hStrEq⟩ := hZ hL0
    clear hZ hNZ
    have hB0 : (BitVec.zeroExtend 64 (metaBytes.getD 32 0#8) &&& 0x1f#64 == 0#64) = true := by
      rw [← getStride_bv_helpers.1]; simpa only [hL0, decide_true] using hTst0
    have hB0N : (BitVec.zeroExtend 64 (metaBytes.getD 32 0#8) &&& 0x1f#64 != 0#64) = false :=
      getStride_bv_helpers.2.2.2.2.1 _ hB0
    clear hTst0
    refine SepWP.seq_entails_emp
      (raw_malloc_getStride_ldr8_step hMetaLen hPk hB0 hB0N hpc hrun hProc hcsHi hx19 hx20 hx21 hx22 hx23) ?_
    rintro sm hpcm hrunm ⟨hspm, hbrkm, hpermm, hProcm, hcsm, hx4pk, hx19m, hx20m, hx21m, hx22m, hx23m⟩
    clear hPk hB0 hB0N
    have hHide0 : Nonempty (PLift (((packedWord &&& 0xfffffffffffff000#64) == 0#64) = false ∧
      (packedWord &&& 0xfffffffffffff000#64) - 0x10#64 = BitVec.ofNat 64 stride)) := ⟨⟨⟨hMNe0, hStrEq⟩⟩⟩
    clear hMNe0 hStrEq
    wp_steps 2
    wp_if hBr2
    · obtain ⟨⟨hMNe0, _⟩⟩ := hHide0
      have hEq0 : packedWord &&& 0xfffffffffffff000#64 = 0#64 := hBr2
      rw [hEq0] at hMNe0; cases hMNe0
    · wp_steps 3
      obtain ⟨⟨_, hStrEq⟩⟩ := hHide0
      apply SepWP.done; · simp
      · simp [hrunm]
      · exact ⟨⟨by simp [hspm, hsp], by simp [hbrkm], by simp [arm64_norm, hpermm],
          by repeat (first | apply procPres_setPC | apply procPres_setPState | apply procPres_writeReg64 | apply procPres_writeReg32); exact hProcm,
          raw_malloc_enframe_preserved_step hcsm (by simp) (by simp) (by simp) (by simp [calleeSavedVRegs]) (by simp) (by simp),
          by simp [hStrEq], by simp [hx19m], by simp [hx20m], by simp [hx21m],
          by simp [hx22m], by simp [hx23m]⟩, Entails.refl _⟩
  · skip
    obtain ⟨hSc48, hUbfx, hShl1, hStrEq⟩ := hNZ hL0
    have hB0 : (BitVec.zeroExtend 64 (metaBytes.getD 32 0#8) &&& 0x1f#64 == 0#64) = false := by
      rw [← getStride_bv_helpers.1]; simpa only [hL0, decide_false] using hTst0
    clear hZ hNZ hPk hTst0
    have hUbfx1 : ((BitVec.zeroExtend 64 (pack16 (metaBytes.getD 32 0#8) (metaBytes.getD 33 0#8))) >>> 6) &&& 0x3f#64 =
        BitVec.ofNat 64 sc := by rw [← getStride_bv_helpers.2.1]; exact hUbfx
    have hRead2 : (ByteSlice.readLE metaBytes 32 2 >>> 6) &&& 0x3f#64 = BitVec.ofNat 64 sc := by
      rw [ByteSlice.readLE_two]; dsimp only [Nat.reduceAdd]; exact hUbfx1
    have hPackSc : pack16 (sizeClassBytes.getD (2 * sc) 0#8) (sizeClassBytes.getD (2 * sc + 1) 0#8) =
        BitVec.ofNat 16 (sizeClass sc) := pack16_sizeClassBytes hSc48
    generalize hScV : sizeClass sc = scVal at hPackSc hStrEq; clear hScV
    have hReadSc : ByteSlice.readLE sizeClassBytes (2 * sc) 2 =
        BitVec.zeroExtend 64 (BitVec.ofNat 16 scVal) := by
      rw [ByteSlice.readLE_two, hPackSc]
    have hStrEq1 : ((BitVec.zeroExtend 64 (BitVec.ofNat 16 scVal)) &&& 0xffff#64) <<< 4 =
        BitVec.ofNat 64 stride := by rw [← getStride_bv_helpers.2.1]; exact hStrEq
    generalize hScB : sizeClassBytes = scBytes at hScLen hPackSc hReadSc ⊢; clear hScB
    have hHideNZ : Nonempty (PLift ((BitVec.zeroExtend 64 (metaBytes.getD 32 0#8) &&& 0x1f#64 == 0#64) = false)) :=
      ⟨⟨hB0⟩⟩
    clear hB0 hUbfx hStrEq
    wp_step
    wp_step
    obtain ⟨⟨hB0⟩⟩ := hHideNZ
    conv => arg 3; rw [hB0]
    clear hB0
    wp_steps
    apply SepWP.done; · simp
    · simp [hrun]
    · exact ⟨⟨by simp [hsp], by simp, by simp [arm64_norm],
        by repeat (first | apply procPres_setPC | apply procPres_setPState | apply procPres_writeReg64 | apply procPres_writeReg32); exact hProc,
        raw_malloc_enframe_preserved_step hcsHi (by simp) (by simp) (by simp) (by simp [calleeSavedVRegs]) (by simp) (by simp),
        by simp,
        by simp [hx19], by simp [hx20], by simp [hx21],
        by simp [hx22], by simp [hx23]⟩, Entails.refl _⟩

private theorem enframe_mask_bv_aux (x3 : BitVec 64) (w1 : BitVec 32) (hw1 : w1 &&& 255#32 = w1) :
    let x5 := x3 >>> 4
    let m32 := BitVec.truncate 32 (((x5 ||| (x3 >>> 5)) ||| ((x5 ||| (x3 >>> 5)) >>> 2)) |||
      (((x5 ||| (x3 >>> 5)) ||| ((x5 ||| (x3 >>> 5)) >>> 2)) >>> 4))
    let w1_raw : BitVec 32 :=
      if x5.ult (BitVec.zeroExtend 64 (w1 &&& m32)) = true then
        (w1 &&& m32) + BitVec.truncate 32 (~~~(BitVec.zeroExtend 64 (BitVec.truncate 32 x5)))
      else w1 &&& m32
    BitVec.truncate 32 (BitVec.zeroExtend 64 w1) = w1 ∧
    ((w1.signExtend 64).ule x5 = true → x5.ult (w1.signExtend 64) = false) ∧
    (w1 = BitVec.ofNat 32 w1.toNat → BitVec.zeroExtend 64 w1 = BitVec.ofNat 64 w1.toNat) ∧
    (¬ (w1.signExtend 64).ule x5 = true →
      w1_raw &&& 255#32 = w1_raw ∧
      x5.ult (w1_raw.signExtend 64) = false ∧
      (w1_raw = BitVec.ofNat 32 w1_raw.toNat → BitVec.zeroExtend 64 w1_raw = BitVec.ofNat 64 w1_raw.toNat)) := by
  dsimp only
  have hTrZ : ∀ a : BitVec 32, BitVec.truncate 32 (a.zeroExtend 64) = a := fun _ => by bv_omega
  refine ⟨hTrZ w1, by bv_bits, fun h => by rw [h]; bv_omega, fun hNotUle => ?_⟩
  have hGt : (x3 >>> 4).ult (w1.signExtend 64) = true := by revert hNotUle; bv_bits
  obtain ⟨hUltF, hAnd, _⟩ := enframeMaskReduce_spec x3 w1 hw1 hGt
  generalize hr3 : (((x3 >>> 4 ||| (x3 >>> 5)) ||| ((x3 >>> 4 ||| (x3 >>> 5)) >>> 2)) |||
    (((x3 >>> 4 ||| (x3 >>> 5)) ||| ((x3 >>> 4 ||| (x3 >>> 5)) >>> 2)) >>> 4)) = r3 at hUltF hAnd ⊢
  generalize hx5 : (x3 >>> 4) = x5 at hUltF hAnd ⊢
  have hNotX5 : BitVec.truncate 32 (~~~(BitVec.zeroExtend 64 (BitVec.truncate 32 x5))) = ~~~(x5.truncate 32) := by bv_bits
  rw [hNotX5]
  exact ⟨hAnd, hUltF, fun h => by rw [h]; bv_omega⟩

private theorem enframe_step_bv_simps :
    (∀ x1v : BitVec 64, x1v &&& 255#64 = x1v →
      BitVec.truncate 32 x1v &&& 255#32 = BitVec.truncate 32 x1v ∧
      x1v = BitVec.zeroExtend 64 (BitVec.truncate 32 x1v)) ∧
    (∀ u : BitVec 64, (u &&& 255#64) &&& 255#64 = u &&& 255#64) :=
  ⟨fun _ h => ⟨by revert h; bv_bits, by revert h; bv_bits⟩, fun _ => by bv_bits⟩

theorem raw_malloc_enframe_mask_step [RlpRawPlaced] {framePtr : BitVec 64} {phys : Nat}
    {s0 s : State} {P : SepProp} {start storage metaPtr : BitVec 64} {stride req idx : Nat}
    (hShr4 : BitVec.ofNat 64 (stride - 4 - req) >>> 4 = BitVec.ofNat 64 ((stride - 4 - req) / 16))
    (hW1Fit : ∀ w : BitVec 32, w &&& 255#32 = w →
      (BitVec.ofNat 64 ((stride - 4 - req) / 16)).ult (w.signExtend 64) = false →
      w.toNat ≤ 255 ∧ 16 * w.toNat + req ≤ stride - 4 ∧ w = BitVec.ofNat 32 w.toNat)
    (hpc : s.pc = rawPl27.base + 912#64) (hrun : s.status = .Running) (hsp : s.sp = s0.sp - 80#64)
    (hProc : MallocngProcPreserved s0 s) (hcsHi : RawMallocEnframePreserved s0 s framePtr phys)
    (hx0 : s.readReg64 (.gpr 0#5) = start)
    (hx1_and : s.readReg64 (.gpr 1#5) &&& 255#64 = s.readReg64 (.gpr 1#5))
    (hx2 : s.readReg64 (.gpr 2#5) = storage) (hx3 : s.readReg64 (.gpr 3#5) = BitVec.ofNat 64 (stride - 4 - req))
    (hx4 : s.readReg64 (.gpr 4#5) = 0#64) (hx5 : s.readReg64 (.gpr 5#5) = BitVec.ofNat 64 (stride - 4 - req) >>> 4)
    (hx6 : s.readReg64 (.gpr 6#5) = start + BitVec.ofNat 64 (stride - 4))
    (hx20 : s.readReg64 (.gpr 20#5) = BitVec.ofNat 64 req)
    (hx22 : s.readReg64 (.gpr 22#5) = metaPtr) (hx23 : s.readReg64 (.gpr 23#5) = BitVec.ofNat 64 idx) :
    SepWP (rawPC27.rebase rawPl27.base (fun _ => none)) (rawPl27.base + 964#64) s P
      (fun s1 P1 =>
        (∃ off : Nat, off ≤ 255 ∧ 16 * off + req ≤ stride - 4 ∧
          s1.sp = s0.sp - 80#64 ∧ s1.brk = s.brk ∧ s1.mem.perm = s.mem.perm ∧
          MallocngProcPreserved s0 s1 ∧ RawMallocEnframePreserved s0 s1 framePtr phys ∧
          s1.readReg64 (.gpr 0#5) = start ∧ s1.readReg64 (.gpr 1#5) = BitVec.ofNat 64 off ∧
          s1.readReg64 (.gpr 2#5) = storage ∧ s1.readReg64 (.gpr 4#5) = 0#64 ∧
          s1.readReg64 (.gpr 6#5) = start + BitVec.ofNat 64 (stride - 4) ∧
          s1.readReg64 (.gpr 20#5) = BitVec.ofNat 64 req ∧ s1.readReg64 (.gpr 22#5) = metaPtr ∧
          s1.readReg64 (.gpr 23#5) = BitVec.ofNat 64 idx) ∧ (P1 ⊢ P))
      (fun _ => ⌜False⌝) := by
  have hShrF : Unit → _ := fun _ => hShr4; clear hShr4
  obtain ⟨hw1, hx1⟩ := enframe_step_bv_simps.1 _ hx1_and
  generalize hw1_def : BitVec.truncate 32 (s.readReg64 (.gpr 1#5)) = w1 at hw1 hx1
  clear hw1_def hx1_and
  have hAux : Unit → _ ∧ _ ∧ _ := fun _ => ⟨enframe_mask_bv_aux (BitVec.ofNat 64 (stride - 4 - req)) w1 hw1, hW1Fit, hw1⟩
  clear hW1Fit hw1
  wp_steps
  wp_if hHs
  · obtain ⟨⟨hTrW1, hUleImp, hZXNat, _⟩, hW1Fit, hw1⟩ := hAux ()
    have hUltF : (BitVec.ofNat 64 ((stride - 4 - req) / 16)).ult (w1.signExtend 64) = false := by
      rw [← hShrF ()]; exact hUleImp (by simpa only [hTrW1] using hHs)
    obtain ⟨h255, hFit, hW1Eq⟩ := hW1Fit w1 hw1 hUltF
    have hX1Eq := hx1.trans (hZXNat hW1Eq)
    clear hW1Eq
    apply SepWP.done; · simp
    · simp [hrun]
    · refine ⟨⟨w1.toNat, h255, hFit, by simp [hsp], rfl, rfl,
        procPres_setPC (procPres_setPState hProc),
        raw_malloc_enframe_preserved_step hcsHi (by simp) (by simp) (by simp) (by simp [calleeSavedVRegs]) (by simp) (by simp),
        by simp [hx0], by simp [hX1Eq], by simp [hx2], by simp [hx4],
        by simp [hx6], by simp [hx20], by simp [hx22], by simp [hx23]⟩, Entails.refl _⟩
  · wp_steps
    wp_if hLoop
    · obtain ⟨⟨hTrW1, _, _, hMaskImp⟩, _, _⟩ := hAux ()
      obtain ⟨_, hUltF', _⟩ := hMaskImp (by simpa only [hTrW1] using hHs)
      exact False.elim (Bool.false_ne_true (hUltF'.symm.trans (by simpa only [hTrW1] using hLoop)))
    · obtain ⟨⟨hTrW1, _, _, hMaskImp⟩, hW1Fit, _⟩ := hAux ()
      obtain ⟨hw1', hUltF', hZXNat'⟩ := hMaskImp (by simpa only [hTrW1] using hHs)
      obtain ⟨h255, hFit, _⟩ := hW1Fit _ hw1' (by rw [← hShrF ()]; exact hUltF')
      clear hZXNat' hMaskImp hAux hW1Fit hTrW1
      apply SepWP.done; · exact State.pc_setPC ..
      · exact (State.status_setPC ..).trans ((State.status_setPState ..).trans (by simp [hrun]))
      · refine ⟨⟨_, h255, hFit,
          by simp [hsp], by simp, by simp [arm64_norm],
          by repeat (first | apply procPres_setPC | apply procPres_setPState | apply procPres_writeReg64 | apply procPres_writeReg32); exact hProc,
          raw_malloc_enframe_preserved_step hcsHi (by simp) (by simp) (by simp) (by simp [calleeSavedVRegs]) (by simp) (by simp),
          by simp [hx0], by simp, by simp [hx2], by simp [hx4], by simp [hx6],
          by simp [hx20], by simp [hx22], by simp [hx23]⟩, Entails.refl _⟩

theorem raw_malloc_enframe_head_step [RlpRawPlaced] {framePtr : BitVec 64} {phys : Nat}
    {s0 s : State} {F : SepProp} {start storage metaPtr cycVal : BitVec 64}
    {slotBs metaBytes : List (BitVec 8)} {stride req idx : Nat}
    (hFit0 : req + 4 ≤ stride) (hSlotLen : slotBs.length = stride) (hMetaLen : metaBytes.length = 40)
    (hMemPk : pack64 (metaBytes.getD 16 0#8) (metaBytes.getD 17 0#8) (metaBytes.getD 18 0#8) (metaBytes.getD 19 0#8)
      (metaBytes.getD 20 0#8) (metaBytes.getD 21 0#8) (metaBytes.getD 22 0#8) (metaBytes.getD 23 0#8) + 16#64 = storage)
    (hSlot0 : (slotBs[0]?).getD 0#8 = 0#8)
    (hStrSubReq : (BitVec.ofNat 64 stride - BitVec.ofNat 64 req) - 4#64 = BitVec.ofNat 64 (stride - 4 - req))
    (hStrSub4 : BitVec.ofNat 64 stride - 4#64 = BitVec.ofNat 64 (stride - 4))
    (hMadd : storage + BitVec.ofNat 64 stride * BitVec.ofNat 64 idx = start)
    (hpc : s.pc = rawPl27.base + 836#64) (hrun : s.status = .Running) (hsp : s.sp = s0.sp - 80#64)
    (hProc : MallocngProcPreserved s0 s) (hcsHi : RawMallocEnframePreserved s0 s framePtr phys)
    (hx4 : s.readReg64 (.gpr 4#5) = BitVec.ofNat 64 stride) (hx19 : s.readReg64 (.gpr 19#5) = cycVal)
    (hx20 : s.readReg64 (.gpr 20#5) = BitVec.ofNat 64 req) (hx21 : s.readReg64 (.gpr 21#5) = BitVec.ofNat 64 idx)
    (hx22 : s.readReg64 (.gpr 22#5) = metaPtr) (hx23 : s.readReg64 (.gpr 23#5) = BitVec.ofNat 64 idx) :
    SepWP (rawPC27.rebase rawPl27.base (fun _ => none)) (rawPl27.base + 912#64) s
      (((start - 4#64) ↦ₛ slotBs) ∗ (metaPtr ↦ₛ metaBytes) ∗ F)
      (fun s1 P1 =>
        (s1.sp = s0.sp - 80#64 ∧ s1.brk = s.brk ∧ s1.mem.perm = s.mem.perm ∧
          MallocngProcPreserved s0 s1 ∧ RawMallocEnframePreserved s0 s1 framePtr phys ∧
          s1.readReg64 (.gpr 0#5) = start ∧
          s1.readReg64 (.gpr 1#5) &&& 255#64 = s1.readReg64 (.gpr 1#5) ∧
          s1.readReg64 (.gpr 2#5) = storage ∧ s1.readReg64 (.gpr 3#5) = BitVec.ofNat 64 (stride - 4 - req) ∧
          s1.readReg64 (.gpr 4#5) = 0#64 ∧ s1.readReg64 (.gpr 5#5) = BitVec.ofNat 64 (stride - 4 - req) >>> 4 ∧
          s1.readReg64 (.gpr 6#5) = start + BitVec.ofNat 64 (stride - 4) ∧
          s1.readReg64 (.gpr 20#5) = BitVec.ofNat 64 req ∧ s1.readReg64 (.gpr 22#5) = metaPtr ∧
          s1.readReg64 (.gpr 23#5) = BitVec.ofNat 64 idx) ∧
        (P1 ⊢ ((start - 4#64) ↦ₛ slotBs) ∗ (metaPtr ↦ₛ metaBytes) ∗ F))
      (fun _ => ⌜False⌝) := by
  obtain ⟨_, hAnd64⟩ := enframe_step_bv_simps
  have hReadMem : ByteSlice.readLE metaBytes 16 8 + 16#64 = storage := by
    rw [← ByteSlice.pack64_eq_readLE_8]; exact hMemPk
  have hSlot0D : slotBs.getD 0 0#8 = 0#8 := by rw [List.getD_eq_getElem?_getD, hSlot0]
  have hSlot1 : ByteSlice.readLE slotBs 0 1 = 0#64 := by rw [ByteSlice.readLE_one, hSlot0D]; rfl
  wp_steps
  wp_if hCbz4
  · wp_steps
    apply SepWP.done; · rfl
    · exact hrun
    · exact ⟨⟨by simpa using hsp, rfl, rfl, hProc, raw_malloc_enframe_preserved_step hcsHi (by simp) (by simp) (by simp) rfl (by simp) (by simp),
        by simp, by simp [hAnd64], by simp, by simp, by simp, by simp, by simp,
        by simpa using hx20, by simpa using hx22, by simpa using hx23⟩, Entails.refl _⟩
  · wp_steps
    apply SepWP.done; · rfl
    · exact hrun
    · exact ⟨⟨by simpa using hsp, rfl, rfl, hProc, raw_malloc_enframe_preserved_step hcsHi (by simp) (by simp) (by simp) rfl (by simp) (by simp),
        by simp, by simp [hAnd64], by simp, by simp, by simp, by simp, by simp,
        by simpa using hx20, by simpa using hx22, by simpa using hx23⟩, Entails.refl _⟩


end CaseStudies.AlloyRlp.Proofs.Raw
