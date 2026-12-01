module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorMallocSmallFastComplete
import VerifiedLibraries.Mallocng.Proofs.PlacedMallocImplStage2

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib ProofLib.ProgramReflection ProofLib.GenPlacedFetches
open VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
set_option Elab.async false

abbrev tierCSlotReturnMpl [RlpTierCHeapPlaced] := nestedMpl

gen_block_fetches tierCSlotReturn 27 alloyRlpTierCHeapMultiLib RlpTierCHeapPlaced 278 rebase rho sub
  [768 → 796, 412 → 412]

@[simp, arm64_norm, wp_norm] theorem tierCSlotReturn_context [RlpTierCHeapPlaced] :
    tierCSlotReturnPl27.ρ "__malloc_context" = tierCEnframeStoreAddrs.ctx := by
  have hl : lookupBlockSym "__malloc_context" alloyRlpTierCHeapMultiLib.blocks = none := by decide
  simp only [tierCSlotReturnPl27, MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, hl]
  rfl

@[simp, arm64_norm, wp_norm] theorem tierCSlotReturn_lock [RlpTierCHeapPlaced] :
    tierCSlotReturnPl27.ρ "__malloc_lock" = tierCEnframeStoreAddrs.lock := by
  have hl : lookupBlockSym "__malloc_lock" alloyRlpTierCHeapMultiLib.blocks = none := by decide
  simp only [tierCSlotReturnPl27, MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, hl]
  rfl

@[simp, arm64_norm] theorem tierCSlotReturnPC27_rebase_fetch_0x308 [RlpTierCHeapPlaced]
    (b : BitVec 64) (X : String → Option (State → State)) :
    (tierCSlotReturnPC27.rebase b X).fetch (b + 776#64) =
      some (.addSubImm .W64 .ADD .x0 .x25
        ((lo12Of tierCEnframeStoreAddrs.ctx).truncate 12) false) := by
  exact fetch_rebase_addLo12_of_placeable (w := 0x91000320#32) (r :=
    { off := 776, kind := .addLo12, sym := "__malloc_context" }) tierCSlotReturnPlaceable27
    (by rfl_kernel) rfl (Or.inr (by rfl_kernel))
    (hookAtOff?_rebase_of_placeable (b := b) (X := X)
      tierCSlotReturn27_code_eq tierCSlotReturn27_tree_size tierCSlotReturnPlaceable27 (by decide))
    (by rfl_kernel) rfl
    (by simpa only [tierCSlotReturn_context] using
      (blk_target_ext_zero (lib := tierCSlotReturnLib27) (pl := tierCSlotReturnPl27)
        (r := { off := 776, kind := .addLo12, sym := "__malloc_context" })
        (sym := "__malloc_context") rfl (by rfl_kernel) rfl)) rfl rfl

@[simp, arm64_norm] theorem tierCSlotReturnPC27_rebase_fetch_0x19c [RlpTierCHeapPlaced]
    (b : BitVec 64) (X : String → Option (State → State)) :
    (tierCSlotReturnPC27.rebase b X).fetch (b + 412#64) =
      some (.addSubImm .W64 .ADD .x0 .x24
        ((lo12Of tierCEnframeStoreAddrs.lock).truncate 12) false) := by
  exact fetch_rebase_addLo12_of_placeable (w := 0x91000300#32) (r :=
    { off := 412, kind := .addLo12, sym := "__malloc_lock" }) tierCSlotReturnPlaceable27
    (by rfl_kernel) rfl (Or.inr (by rfl_kernel))
    (hookAtOff?_rebase_of_placeable (b := b) (X := X)
      tierCSlotReturn27_code_eq tierCSlotReturn27_tree_size tierCSlotReturnPlaceable27 (by decide))
    (by rfl_kernel) rfl
    (by simpa only [tierCSlotReturn_lock] using
      (blk_target_ext_zero (lib := tierCSlotReturnLib27) (pl := tierCSlotReturnPl27)
        (r := { off := 412, kind := .addLo12, sym := "__malloc_lock" })
        (sym := "__malloc_lock") rfl (by rfl_kernel) rfl)) rfl rfl

private theorem bit31_all_32 :
    (List.range 32).all (fun k => decide ((BitVec.ofNat 32 k).getLsbD 31 = false)) = true := by
  decide

private theorem bit31_false_of_readReg32_ofNat {v : BitVec 64} {idx : Nat}
    (h32 : BitVec.truncate 32 v = BitVec.ofNat 32 idx) (hIdx : idx ≤ 31) :
    v.getLsbD 31 = false ∧
    v[31] = false ∧
    BitVec.zeroExtend 64 (BitVec.truncate 32 v) = BitVec.ofNat 64 idx := by
  have h1 : (BitVec.truncate 32 v).getLsbD 31 = v.getLsbD 31 := by
    simp
  have h2 : (BitVec.ofNat 32 idx).getLsbD 31 = false :=
    of_decide_eq_true (List.all_eq_true.mp bit31_all_32 idx (List.mem_range.mpr (by omega)))
  have hg : v.getLsbD 31 = false := by rw [← h1, h32, h2]
  have hz : BitVec.zeroExtend 64 (BitVec.truncate 32 v) = BitVec.ofNat 64 idx := by
    rw [h32]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  exact ⟨hg, hg, hz⟩

private theorem and_u32_eq_zeroExtend_truncate (v : BitVec 64) :
    v &&& 4294967295#64 = BitVec.zeroExtend 64 (BitVec.truncate 32 v) := by
  bv_bits

private theorem sc_sxtw_shl3_all :
    (List.range 48).all (fun k =>
      decide (
        (BitVec.signExtend 64 (BitVec.ofNat 32 k) <<< 3) = BitVec.ofNat 64 (8 * k) ∧
        (BitVec.signExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 k)) <<< 3) =
          BitVec.ofNat 64 (8 * k))) = true := by
  decide

private theorem sc_sxtw_shl3_bv {sc : Nat} (hsc : sc < 48) :
    (BitVec.signExtend 64 (BitVec.ofNat 32 sc) <<< 3) = BitVec.ofNat 64 (8 * sc) ∧
    (BitVec.signExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 sc)) <<< 3) =
      BitVec.ofNat 64 (8 * sc) :=
  of_decide_eq_true (List.all_eq_true.mp sc_sxtw_shl3_all sc (List.mem_range.mpr hsc))

/-- Actual successful alloc_slot caller continuation: the sign-bit branch,
class-indexed active pointer and mmap counter loads, and branch to shared
malloc join. The sign-bit check follows from idx ≤ 31, the internal claimed-slot
invariant. No allocator premise is used in this caller continuation. -/
theorem tierCAllocatorVm_malloc_slot_return [RlpTierCHeapPlaced]
    (s0 s : State) (ctxBs : List (BitVec 8)) (sc idx : Nat)
    (mmc : BitVec 32) (metaPtr : BitVec 64)
    (hCtxLen : ctxBs.length = 928) (hsc : sc < 48) (hidx : idx ≤ 31)
    (hMmc : pack32 (ctxBs.getD 12 0#8) (ctxBs.getD 13 0#8) (ctxBs.getD 14 0#8) (ctxBs.getD 15 0#8) = mmc)
    (hAct : ByteSlice.readLE ctxBs (80 + 8 * sc) 8 = metaPtr)
    (hpc : s.pc = tierCSlotReturnPl27.base + 768#64) (hrun : s.status = .Running)
    (hProc : MallocngProcPreserved s0 s) (hcs : MallocImplUntouchedCS s0 s)
    (h0 : s.readReg32 .x0 = BitVec.ofNat 32 idx)
    (h19 : s.readReg64 .x19 = BitVec.ofNat 64 sc)
    (h24 : s.readReg64 .x24 = pageOf tierCEnframeStoreAddrs.lock)
    (h25 : s.readReg64 .x25 = pageOf tierCEnframeStoreAddrs.ctx) :
    SepWP (tierCSlotReturnPC27.rebase tierCSlotReturnPl27.base (fun _ => none))
      (tierCSlotReturnPl27.base + 416#64) s (tierCEnframeStoreAddrs.ctx ↦ₛ ctxBs)
      (sepPost (fun sf => sf.sp = s.sp ∧ sf.brk = s.brk ∧ sf.mem = s.mem ∧
        sf.physMemAvail = s.physMemAvail ∧ MallocngProcPreserved s0 sf ∧ MallocImplUntouchedCS s0 sf ∧
        sf.readReg64 .x0 = tierCEnframeStoreAddrs.lock ∧
        sf.readReg64 .x19 = BitVec.zeroExtend 64 mmc ∧ sf.readReg64 .x20 = s.readReg64 .x20 ∧
        sf.readReg64 .x21 = BitVec.ofNat 64 idx ∧ sf.readReg64 .x22 = metaPtr ∧
        sf.readReg64 .x23 = BitVec.ofNat 64 idx) (tierCEnframeStoreAddrs.ctx ↦ₛ ctxBs)) := by
  obtain ⟨hBit, _, h0Z⟩ := bit31_false_of_readReg32_ofNat h0 hidx
  have hScSxShift := (sc_sxtw_shl3_bv hsc).2
  have hSxSc := sxtw_sbfm_ofNat hsc
  have hSxIdx := sxtw_sbfm_ofNat (by omega : idx < 48)
  have hZIdx : (BitVec.ofNat 32 idx).zeroExtend 64 = BitVec.ofNat 64 idx := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
  have hRound : BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 idx)) = BitVec.ofNat 64 idx := by
    bv_omega
  have hScShift : (BitVec.ofNat 64 sc <<< 3) = BitVec.ofNat 64 (8 * sc) := by
    apply BitVec.eq_of_toNat_eq; simp [Nat.shiftLeft_eq, Nat.mul_comm]
  wp_steps
  apply SepWP.done
  · rfl
  · exact hrun
  · refine ⟨⟨rfl, rfl, rfl, rfl,
      (by repeat (first | apply procPres_setPC | apply procPres_advancePC | apply procPres_setPState | apply procPres_writeReg64 | apply procPres_writeReg32); exact hProc),
      untouchedCS_step hcs (by simp) (by simp) (by simp) (by simp [calleeSavedVRegs]),
      by simp only [arm64_norm], ?_, by simp only [arm64_norm], ?_, ?_, ?_⟩, Entails.refl _⟩
    · simp only [arm64_norm, hMmc]
    · simpa only [arm64_norm, hRound, BitVec.ushiftRight_zero, ← BitVec.getLsbD_eq_getElem] using hSxIdx
    · simpa only [arm64_norm, Nat.add_comm] using hAct
    · simp only [arm64_norm, hRound]

end CaseStudies.AlloyRlp.Proofs
