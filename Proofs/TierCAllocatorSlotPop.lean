module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorSlotDispatch
import VerifiedLibraries.Mallocng.Proofs.PlacedAllocSlotStage2
import VerifiedLibraries.Mallocng.Proofs.PlacedMallocImplStage2

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib ProofLib.ProgramReflection ProofLib.GenPlacedFetches
open VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
set_option Elab.async false

abbrev tierCSlotPopMpl [RlpTierCHeapPlaced] := nestedMpl

gen_block_fetches tierCSlotPop 26 alloyRlpTierCHeapMultiLib RlpTierCHeapPlaced 590 rebase rho sub [520 → 592]
gen_placed_odd_sites tierCSlotPopPC26 tierCSlotPopLib26 tierCSlotPopTree26
  tierCSlotPop26_code_eq tierCSlotPop26_tree_size
  via_placement tierCSlotPopPl26 tierCSlotPopPlaceable26 [556 → 556]

@[simp, arm64_norm, wp_norm] theorem tierCSlotPop_debruijn [RlpTierCHeapPlaced] :
    tierCSlotPopPl26.ρ "debruijn32.4681 [musl_heap]" = tierCEnframeStoreAddrs.debruijnFree := by
  have hl : lookupBlockSym "debruijn32.4681 [musl_heap]" alloyRlpTierCHeapMultiLib.blocks = none := by decide
  simp only [tierCSlotPopPl26, MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, hl]
  rfl

/-- Actual available-slot bit pop, metadata store, de Bruijn lookup, every
saved-register load and full RET. No permissions or physical capacity change. -/
theorem tierCAllocatorVm_slot_pop [RlpTierCHeapPlaced]
    (s : State) (m sp0 r29 ret r21 r22 r23 r24 r25 r26 : BitVec 64)
    (bs : List (BitVec 8)) (av : BitVec 32)
    (hLen : bs.length = 40) (hAvNe : av ≠ 0#32)
    (hpc : s.pc = tierCSlotPopPl26.base + 520#64) (hrun : s.status = .Running)
    (hsp : s.sp = sp0 - 96#64) (hal : s.spAligned = true)
    (h0 : s.readReg32 .x0 = av) (h2 : s.readReg64 .x2 = m) :
    SepWP (tierCSlotPopPC26.rebase tierCSlotPopPl26.base (fun _ => none)) ret s
      (tierCSlotSaved8 sp0 r29 ret r21 r22 r23 r24 r25 r26 ∗
       (m ↦ₛ bs) ∗ (tierCEnframeStoreAddrs.debruijnFree ↦ᵣ mallocngDebruijn32Table))
      (sepPost (fun sf => sf.sp = sp0 ∧ sf.brk = s.brk ∧
        sf.mem.perm = s.mem.perm ∧ sf.physMemAvail = s.physMemAvail ∧
        MallocngProcPreserved s sf ∧
        sf.readReg64 .x0 = BitVec.ofNat 64 (ctz32DeBruijn av) ∧
        sf.readReg64 .x19 = s.readReg64 .x19 ∧ sf.readReg64 .x20 = s.readReg64 .x20 ∧
        sf.readReg64 .x21 = r21 ∧ sf.readReg64 .x22 = r22 ∧
        sf.readReg64 .x23 = r23 ∧ sf.readReg64 .x24 = r24 ∧
        sf.readReg64 .x25 = r25 ∧ sf.readReg64 .x26 = r26 ∧
        sf.readReg64 .x27 = s.readReg64 .x27 ∧ sf.readReg64 .x28 = s.readReg64 .x28 ∧
        sf.readReg64 .x29 = r29 ∧ sf.readReg64 .lr = ret ∧
        calleeSavedVRegs sf = calleeSavedVRegs s)
        (tierCSlotSaved8 sp0 r29 ret r21 r22 r23 r24 r25 r26 ∗
         (m ↦ₛ ByteSlice.write32 bs 24 (av - ((-av) &&& av))) ∗
         (tierCEnframeStoreAddrs.debruijnFree ↦ᵣ mallocngDebruijn32Table))) := by
  obtain ⟨hIsoNe, hBic, hNegIso, hHashLt, hHashZ, hDb, hIdx32⟩ := fastPop_bv_props hAvNe
  have hw0 : BitVec.setWidth 32 (s.readReg64 (Reg.gpr 0#5)) = av := h0
  have hIso64 : BitVec.zeroExtend 64 ((0#32 - av) &&& av) ≠ 0#64 := by
    intro hz
    apply hIsoNe
    have ht := congrArg (BitVec.truncate 32) hz
    simpa using ht
  have hBic' : av &&& ~~~(0#32 - av) = av - ((-av) &&& av) := hBic
  have hEa : BitVec.zeroExtend 64
      (BitVec.truncate 32 (BitVec.zeroExtend 64
        (0#32 + ((-av) &&& av) * 124511785#32) >>> 27)) =
      BitVec.ofNat 64 ((((-av) &&& av) * 0x076be629#32) >>> 27).toNat := by
    rw [BitVec.zero_add]
    have hz : ∀ v : BitVec 32, BitVec.zeroExtend 64
        (BitVec.truncate 32 (BitVec.zeroExtend 64 v >>> 27)) = BitVec.zeroExtend 64 (v >>> 27) := by
      intro v; bv_bits
    rw [hz]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  have hZHash : BitVec.zeroExtend 64 (BitVec.truncate 32
      (BitVec.ofNat 64 ((((-av) &&& av) * 0x076be629#32) >>> 27).toNat)) =
      BitVec.ofNat 64 ((((-av) &&& av) * 0x076be629#32) >>> 27).toNat := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  generalize hHashIdx : ((((-av) &&& av) * 0x076be629#32) >>> 27).toNat = hashIdx
    at hHashLt hHashZ hDb hEa hZHash
  have hRead : mallocngDebruijn32Table.length = 32 := debruijn32Table_length
  have hIdxNat : (BitVec.ofNat 8 (ctz32DeBruijn av)).toNat = ctz32DeBruijn av := by
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : ctz32DeBruijn av < 256)]
  have hAl0 : sp0 &&& 15#64 = 0#64 := by
    have hh := spAligned_of_sub96 hsp hal
    simpa only [beq_iff_eq] using hh
  simp only [tierCSlotSaved8, sepConj_assoc]
  wp_steps 2
  wp_str32_perm m1 hm1
  wp_steps
  let sm := ((((((s.writeReg64 .x3 (BitVec.zeroExtend 64 (0#32 - ((0#32 - av) &&& av)))).writeReg64 .x2
      124511785#64).writeReg64 .x1 tierCEnframeStoreAddrs.debruijnFree).writeReg64 .x0
      (BitVec.ofNat 64 hashIdx)).setPState
      { n := (((0#32 - av) &&& av)).msb, z := ((0#32 - av) &&& av) == 0#32 }).setPC
      (tierCSlotPopPl26.base + 572#64)).setMem m1
  change SepWP _ _ sm _ _ _
  refine SepWP.step_ldr8
    (s' := (sm.writeReg64 .x0 (BitVec.ofNat 64 (ctz32DeBruijn av))).setPC (tierCSlotPopPl26.base + 576#64))
    rfl hrun (by simp only [sm, arm64_norm]; rfl) rfl
    (ea := tierCEnframeStoreAddrs.debruijnFree + BitVec.ofNat 64 hashIdx) (wb := none)
    (by simp [sm, arm64_norm, evalAddrMode, extendVal, hZHash]
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
        omega)
    (SepLoad8.of_pointsToBytesRO
      (F := tierCSlotSaved8 sp0 r29 ret r21 r22 r23 r24 r25 r26 ∗
        (m ↦ₛ ByteSlice.write32 bs 24 (av - ((-av) &&& av))))
      (by simp only [tierCSlotSaved8, sepConj_assoc]; ac_rfl) (by omega) rfl)
    (by simp only [applyWriteback, writeReg_W32_zext8, sm, arm64_norm]
        rw [show mallocngDebruijn32Table.getD hashIdx 0#8 = BitVec.ofNat 8 (ctz32DeBruijn av) from hDb]
        congr 3
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
        omega) ?_
  dsimp only [sm]
  wp_steps
  apply SepWP.done
  · rfl
  · exact hrun
  · refine ⟨⟨?_, rfl, hm1, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
      ?_, by simp only [arm64_norm], by simp only [arm64_norm],
      by simp only [arm64_norm], by simp only [arm64_norm],
      by simp only [arm64_norm], by simp only [arm64_norm],
      by simp only [arm64_norm], by simp only [arm64_norm],
      by simp only [arm64_norm], by simp only [arm64_norm],
      by simp only [arm64_norm], by simp only [arm64_norm],
      by simp only [calleeSavedVRegs, arm64_norm]⟩, ?_⟩
    · simp only [arm64_norm]
    · simp only [arm64_norm]
    · exact Entails.refl _

end CaseStudies.AlloyRlp.Proofs
