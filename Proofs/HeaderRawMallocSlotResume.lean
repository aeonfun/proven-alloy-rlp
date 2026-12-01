module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawMallocSlotRequest
import all VerifiedLibraries.Mallocng.Proofs.PlacedMallocImplStage2
import all VerifiedLibraries.Mallocng.Proofs.PlacedMallocImplStage2b

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs
open ProofLib.ProgramReflection ProofLib.GenPlacedFetches

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

@[simp, arm64_norm] theorem raw_malloc_add_776_fetch [RlpRawPlaced]
    (b : BitVec 64) (X : String → Option (State → State)) :
    (rawPC27.rebase b X).fetch (b + 776#64) =
      some (.addSubImm .W64 .ADD (.gpr 0#5) (.gpr 25#5)
        ((lo12Of (rawPl27.ρ "__malloc_context")).truncate 12) false) := by
  exact fetch_rebase_addLo12_of_placeable
    (r := {off := 776, kind := .addLo12, sym := "__malloc_context"})
    (w := 0x91000320#32) rawPlaceable27 (by rfl_kernel) rfl
    (Or.inr (blk_relaxableAt_false_first_none (by rfl_kernel)))
    (hookAtOff?_rebase_of_placeable (b := b) (X := X)
      raw27_code_eq raw27_tree_size rawPlaceable27 (by decide))
    (by rfl_kernel) rfl
    (blk_target_ext_zero (lib := rawLib27) (pl := rawPl27)
      (sym := "__malloc_context") rfl (by rfl_kernel) rfl) rfl rfl

attribute [local simp, arm64_norm, wp_norm] raw_malloc_context_addr raw_malloc_lock_addr

/-- Actual successful alloc_slot continuation back to the common real
unlock call. The returned index excludes the signed-failure branch; both
context loads are justified by owned bytes, with no caller-code premise. -/
theorem raw_malloc_slot_resume [RlpRawPlaced] (s0 : State) (ctx : CtxFields) (sc idx : Nat)
    (hsc : sc < 48) (hidx : idx ≤ 31)
    (hAct : ctx.active.length = 48) (hUse : ctx.usageByClass.length = 48)
    (hUnm : ctx.unmapSeq.length = 32) (hBnc : ctx.bounces.length = 32) (hPad : ctx.seqPad.length = 7)
    (hpc : s0.pc = rawPl27.base + 768#64) (hrun : s0.status = .Running)
    (hw0 : s0.readReg32 .x0 = BitVec.ofNat 32 idx)
    (hx19 : s0.readReg64 .x19 = BitVec.ofNat 64 sc)
    (hx24 : s0.readReg64 .x24 = pageOf (rawAllocatorAddrs rawMpl).lock)
    (hx25 : s0.readReg64 .x25 = pageOf (rawAllocatorAddrs rawMpl).ctx) :
    SepWP (rawPC27.rebase rawPl27.base (fun _ => none)) (rawPl27.base + 416#64) s0
      ((rawAllocatorAddrs rawMpl).ctx ↦ₛ ctx.toBytes)
      (sepPost (fun sf => sf.sp = s0.sp ∧ sf.brk = s0.brk ∧ sf.mem = s0.mem ∧
        MallocngProcPreserved s0 sf ∧ RawMallocEnframePreserved s0 sf (s0.readReg64 .fp) s0.physMemAvail ∧
        sf.readReg64 .x0 = (rawAllocatorAddrs rawMpl).lock ∧
        sf.readReg64 .x19 = BitVec.zeroExtend 64 ctx.mmapCounter ∧
        sf.readReg64 .x20 = s0.readReg64 .x20 ∧ sf.readReg64 .x21 = BitVec.ofNat 64 idx ∧
        sf.readReg64 .x22 = ctx.active[sc]'(by omega) ∧ sf.readReg64 .x23 = BitVec.ofNat 64 idx)
        ((rawAllocatorAddrs rawMpl).ctx ↦ₛ ctx.toBytes)) := by
  have hf776 := raw_malloc_add_776_fetch rawPl27.base (fun _ => none)
  have hf412 := raw_malloc_add_412_fetch rawPl27.base (fun _ => none)
  have hCtxLen := raw_malloc_ctxBytes_length ctx hAct hUse hUnm hBnc hPad
  have hCtxOps := ctxBytes_ops ctx hAct hUse hUnm hBnc hPad
  have hGetMmc := hCtxOps.1
  have hGetAct := hCtxOps.2.2.1 sc hsc
  obtain ⟨hBit31, hBit31e, hZIdx⟩ := bit31_false_of_readReg32_ofNat hw0 hidx
  obtain ⟨hExtSc3, hShlSc3⟩ := sc_sxtw_shl3_bv hsc
  have hSxMSc := sxtw_sbfm_ofNat hsc
  have hZ32 : BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 idx)) = BitVec.ofNat 64 idx := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  have hIdxB31 : (BitVec.ofNat 64 idx).getLsbD 31 = false := by
    rw [BitVec.getLsbD]
    apply Nat.testBit_lt_two_pow
    rw [BitVec.toNat_ofNat]
    omega
  have hAddr80 : ((rawAllocatorAddrs rawMpl).ctx + BitVec.ofNat 64 (8 * sc)) + 80#64 =
      (rawAllocatorAddrs rawMpl).ctx + BitVec.ofNat 64 (80 + 8 * sc) := by
    rw [BitVec.add_assoc]
    congr 1
    bv_omega
  have hZI : BitVec.zeroExtend 64 (BitVec.ofNat 32 idx) = BitVec.ofNat 64 idx := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  have hReadAct : ByteSlice.readLE ctx.toBytes (80 + 8 * sc) 8 = ctx.active[sc]'(by omega) := by
    rw [← ByteSlice.pack64_eq_readLE_8]
    exact hGetAct
  dsimp only [Reg.x0] at hBit31 hBit31e hZIdx
  wp_steps
  apply SepWP.done (by simp [arm64_norm]) (by simp [arm64_norm, hrun])
  constructor
  · simp [arm64_norm, MallocngProcPreserved, RawMallocEnframePreserved, MallocImplUntouchedCS,
      hZI, and_u32_eq_zeroExtend_truncate]
  · exact Entails.refl _

end CaseStudies.AlloyRlp.Proofs.Raw
