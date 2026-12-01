module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorMallocSmallEntry
import VerifiedLibraries.Mallocng.Proofs.PlacedMallocImplStage2

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib ProofLib.ProgramReflection ProofLib.GenPlacedFetches
open VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
set_option Elab.async false

abbrev tierCSmallMpl [RlpTierCHeapPlaced] := nestedMpl

gen_block_fetches tierCSmall 27 alloyRlpTierCHeapMultiLib RlpTierCHeapPlaced 278 rebase rho sub [60 → 220]
gen_placed_odd_sites tierCSmallPC27 tierCSmallLib27 tierCSmallTree27
  tierCSmall27_code_eq tierCSmall27_tree_size
  via_placement tierCSmallPl27 tierCSmallPlaceable27 [88 → 108, 196 → 204]


@[simp, arm64_norm, wp_norm] theorem tierCSmall_libc [RlpTierCHeapPlaced] :
    tierCSmallPl27.ρ "__libc" = nestedMpl.ρ "__libc" := by
  have hl : lookupBlockSym "__libc" alloyRlpTierCHeapMultiLib.blocks = none := by decide
  simp [tierCSmallPl27, MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, hl]

@[simp, arm64_norm, wp_norm] theorem tierCSmall_context [RlpTierCHeapPlaced] :
    tierCSmallPl27.ρ "__malloc_context" = nestedMpl.ρ "__malloc_context" := by
  have hl : lookupBlockSym "__malloc_context" alloyRlpTierCHeapMultiLib.blocks = none := by decide
  simp [tierCSmallPl27, MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, hl]

@[simp, arm64_norm, wp_norm] theorem tierCSmall_lock [RlpTierCHeapPlaced] :
    tierCSmallPl27.ρ "__malloc_lock" = nestedMpl.ρ "__malloc_lock" := by
  have hl : lookupBlockSym "__malloc_lock" alloyRlpTierCHeapMultiLib.blocks = none := by decide
  simp [tierCSmallPl27, MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, hl]

@[simp, arm64_norm, wp_norm] theorem tierCSmall_sizeClasses [RlpTierCHeapPlaced] :
    tierCSmallPl27.ρ "__malloc_size_classes" = nestedMpl.ρ "__malloc_size_classes" := by
  have hl : lookupBlockSym "__malloc_size_classes" alloyRlpTierCHeapMultiLib.blocks = none := by decide
  simp [tierCSmallPl27, MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, hl]

@[simp, arm64_norm, wp_norm] theorem tierCSmall_debruijn [RlpTierCHeapPlaced] :
    tierCSmallPl27.ρ "debruijn32.4681 [musl_heap]" = nestedMpl.ρ "debruijn32.4681 [musl_heap]" := by
  have hl : lookupBlockSym "debruijn32.4681 [musl_heap]" alloyRlpTierCHeapMultiLib.blocks = none := by decide
  simp [tierCSmallPl27, MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, hl]

@[simp, arm64_norm] theorem tierCSmallPC27_rebase_fetch_0x60 [RlpTierCHeapPlaced]
    (b : BitVec 64) (X : String → Option (State → State)) :
    (tierCSmallPC27.rebase b X).fetch (b + 96#64) =
      some (.addSubImm .W64 .ADD .x3 .x3
        ((lo12Of (nestedMpl.ρ "debruijn32.4681 [musl_heap]")).truncate 12) false) := by
  exact fetch_rebase_addLo12_of_placeable (w := 0x91000063#32) (r :=
    { off := 96, kind := .addLo12, sym := "debruijn32.4681 [musl_heap]" }) tierCSmallPlaceable27
    (by rfl_kernel) rfl (Or.inr (by rfl_kernel))
    (hookAtOff?_rebase_of_placeable (b := b) (X := X)
      tierCSmall27_code_eq tierCSmall27_tree_size tierCSmallPlaceable27 (by decide))
    (by rfl_kernel) rfl
    (by simpa only [tierCSmall_debruijn] using
      (blk_target_ext_zero (lib := tierCSmallLib27) (pl := tierCSmallPl27)
        (r := { off := 96, kind := .addLo12, sym := "debruijn32.4681 [musl_heap]" })
        (sym := "debruijn32.4681 [musl_heap]") rfl (by decide) rfl)) rfl rfl

@[simp, arm64_norm, wp_norm] theorem tierCSmall_addr_libc [RlpTierCHeapPlaced] :
    nestedMpl.ρ "__libc" = tierCEnframeStoreAddrs.libc := rfl

@[simp, arm64_norm, wp_norm] theorem tierCSmall_addr_lock [RlpTierCHeapPlaced] :
    nestedMpl.ρ "__malloc_lock" = tierCEnframeStoreAddrs.lock := rfl

@[simp, arm64_norm, wp_norm] theorem tierCSmall_addr_debruijn [RlpTierCHeapPlaced] :
    nestedMpl.ρ "debruijn32.4681 [musl_heap]" = tierCEnframeStoreAddrs.debruijnFree := rfl

@[simp, arm64_norm, wp_norm] theorem tierCSmall_addr_sizeClasses [RlpTierCHeapPlaced] :
    nestedMpl.ρ "__malloc_size_classes" = tierCEnframeStoreAddrs.sizeClasses := rfl

private theorem sizeToClass_entry_bv (req : Nat) (hReq : req ≤ 131051) :
    let u := (req + 3) / 16
    BitVec.ofNat 64 req + 3#64 = BitVec.ofNat 64 (req + 3) ∧
    (BitVec.ofNat 64 (req + 3) >>> 4) = BitVec.ofNat 64 u ∧
    (((BitVec.ofNat 64 (req + 3)).ule 0x9f#64 = true) ↔ u ≤ 9) ∧
    (((0x9f#64).ult (BitVec.ofNat 64 (req + 3)) = true) ↔ 10 ≤ u) ∧
    (u ≤ 9 → BitVec.signExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 u)) = BitVec.ofNat 64 u) := by
  intro u
  have hlt64 : req + 3 < 2 ^ 64 := by omega
  have hAdd : BitVec.ofNat 64 req + 3#64 = BitVec.ofNat 64 (req + 3) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have hShr : BitVec.ofNat 64 (req + 3) >>> 4 = BitVec.ofNat 64 u := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, u]
    have : (req + 3) % 2 ^ 64 = req + 3 := Nat.mod_eq_of_lt hlt64
    rw [this, Nat.shiftRight_eq_div_pow]
    have hdivlt : (req + 3) / 16 < 2 ^ 64 := by omega
    exact (Nat.mod_eq_of_lt hdivlt).symm
  have hLe : ((BitVec.ofNat 64 (req + 3)).ule 0x9f#64 = true) ↔ u ≤ 9 := by
    simp only [BitVec.ule_iff_toNat_le, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64, u]
    change req + 3 ≤ 159 ↔ (req + 3) / 16 ≤ 9
    omega
  have hGt : ((0x9f#64).ult (BitVec.ofNat 64 (req + 3)) = true) ↔ 10 ≤ u := by
    simp only [BitVec.ult_iff_toNat_lt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt64, u]
    change 159 < req + 3 ↔ 10 ≤ (req + 3) / 16
    omega
  refine ⟨hAdd, hShr, hLe, hGt, fun hu => ?_⟩
  have hU : (List.range 10).all (fun k =>
    decide (BitVec.signExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 k)) = BitVec.ofNat 64 k)) = true := by
    decide
  exact of_decide_eq_true (List.all_eq_true.mp hU u (List.mem_range.mpr (by omega)))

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


private theorem writeReg_W32_zext16 (s : State) (rt : Reg) (v : BitVec 16) :
    s.writeReg .W32 rt (v.zeroExtend 64) = s.writeReg64 rt (v.zeroExtend 64) := by
  have h : BitVec.zeroExtend 64 (BitVec.truncate 32 (v.zeroExtend 64)) = v.zeroExtend 64 := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth]
    have := v.isLt; omega
  unfold State.writeReg; dsimp only; rw [h]

set_option maxHeartbeats 400000 in
theorem tierCAllocatorVm_malloc_stc_table [RlpTierCHeapPlaced]
    {req u sc0 idx baseSc sc1 sz1 sz2 : Nat} {bByte : BitVec 8}
    {scAddr debAddr : BitVec 64}
    {scBytes debBytes : List (BitVec 8)} {s0 sA : State} {G : SepProp}
    (hScLen : scBytes.length = 96) (hDebLen : debBytes.length = 32)
    (hReadDeb : debBytes.getD idx 0#8 = bByte)
    (hReadSc1 : ByteSlice.readLE scBytes (2 * (baseSc + 1)) 2 = BitVec.ofNat 64 sz1)
    (hReadSc2 : ByteSlice.readLE scBytes (2 * sc1) 2 = BitVec.ofNat 64 sz2)
    (hIdxLt : idx < 32) (hBaseLt : baseSc + 2 < 48) (hSc1Lt : sc1 < 48)
    (hBaseBv : (BitVec.truncate 32 (BitVec.ofNat 64 bByte.toNat) - 1#32) <<< 2 = BitVec.ofNat 32 baseSc)
    (hB1Bv : BitVec.ofNat 32 baseSc + 1#32 = BitVec.ofNat 32 (baseSc + 1))
    (hB2Bv : BitVec.ofNat 32 baseSc + 2#32 = BitVec.ofNat 32 (baseSc + 2))
    (hCsel : BitVec.zeroExtend 64
      (if (BitVec.ofNat 64 sz1).ult (BitVec.ofNat 64 (u + 1)) = true then
        BitVec.truncate 32 (BitVec.ofNat 64 (baseSc + 2))
      else BitVec.truncate 32 (BitVec.ofNat 64 baseSc)) = BitVec.ofNat 64 sc1)
    (hSc2Le : (BitVec.ofNat 64 (u + 1)).ule (BitVec.ofNat 64 sz2) = true → sc0 = sc1)
    (hSc2Gt : ¬ ((BitVec.ofNat 64 (u + 1)).ule (BitVec.ofNat 64 sz2) = true) →
      sc0 = sc1 + 1 ∧ sc1 + 1 < 48)
    (hS1Add : BitVec.ofNat 32 sc1 + 1#32 = BitVec.ofNat 32 (sc1 + 1))
    (hpcA : sA.pc = tierCSmallPl27.base + 140#64) (hrunA : sA.status = .Running)
    (hspA : sA.sp = s0.sp - 80#64)
    (hProcA : MallocngProcPreserved s0 sA) (hcsA : MallocImplUntouchedCS s0 sA)
    (hx0A : sA.readReg64 (.gpr 0#5) = BitVec.ofNat 64 idx)
    (hx1A : sA.readReg64 (.gpr 1#5) = BitVec.ofNat 64 (u + 1))
    (hx2A : sA.readReg64 (.gpr 2#5) = scAddr)
    (hx3A : sA.readReg64 (.gpr 3#5) = debAddr)
    (hx20A : sA.readReg64 (.gpr 20#5) = BitVec.ofNat 64 req) :
    SepWP (tierCSmallPC27.rebase tierCSmallPl27.base (fun _ => none)) (tierCSmallPl27.base + 196#64) sA
      (((scAddr ↦ᵣ scBytes) ∗ (debAddr ↦ᵣ debBytes) ∗ G))
      (fun s_m P_m =>
        (s_m.sp = s0.sp - 80#64 ∧ s_m.brk = sA.brk ∧ s_m.mem.perm = sA.mem.perm ∧ s_m.physMemAvail = sA.physMemAvail ∧
         MallocngProcPreserved s0 s_m ∧ MallocImplUntouchedCS s0 s_m ∧
         s_m.readReg64 (.gpr 19#5) = BitVec.ofNat 64 sc0 ∧
         s_m.readReg64 (.gpr 20#5) = BitVec.ofNat 64 req ∧
         s_m.readReg64 (.gpr 21#5) = BitVec.ofNat 64 sc0) ∧
        (P_m ⊢ (scAddr ↦ᵣ scBytes) ∗ (debAddr ↦ᵣ debBytes) ∗ G))
      (fun _ => ⌜False⌝) := by
  have hIdxUxt : BitVec.setWidth 64 (BitVec.ofNat 32 idx) = BitVec.ofNat 64 idx := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
  refine SepWP.seq (mid := tierCSmallPl27.base + 160#64)
    (Mid := fun sB PB =>
      (sB.sp = s0.sp - 80#64 ∧ sB.brk = sA.brk ∧ sB.mem.perm = sA.mem.perm ∧ sB.physMemAvail = sA.physMemAvail ∧
       MallocngProcPreserved s0 sB ∧ MallocImplUntouchedCS s0 sB ∧
       sB.readReg64 (.gpr 0#5) = BitVec.ofNat 64 (baseSc + 2) ∧
       sB.readReg64 (.gpr 1#5) = BitVec.ofNat 64 (u + 1) ∧
       sB.readReg64 (.gpr 2#5) = scAddr ∧
       sB.readReg64 (.gpr 3#5) = BitVec.ofNat 64 (baseSc + 1) ∧
       sB.readReg64 (.gpr 19#5) = BitVec.ofNat 64 baseSc ∧
       sB.readReg64 (.gpr 20#5) = BitVec.ofNat 64 req) ∧
      (PB ⊢ (scAddr ↦ᵣ scBytes) ∗ (debAddr ↦ᵣ debBytes) ∗ G)) ?_ ?_
  · refine SepWP.step_ldr8
      (s' := (sA.writeReg64 (.gpr 19#5) (BitVec.ofNat 64 bByte.toNat)).setPC (tierCSmallPl27.base + 144#64))
      hpcA hrunA (by simp only [arm64_norm]; rfl) rfl
      (ea := debAddr + BitVec.ofNat 64 idx) (wb := none)
      (by simp [evalAddrMode, extendVal, hx3A, hx0A, hIdxUxt])
      (SepLoad8.right (SepLoad8.of_pointsToBytesRO rfl (by omega) rfl))
      (by rw [applyWriteback, writeReg_W32_zext8, hReadDeb, BitVec.add_assoc]; rfl) ?_

    wp_steps
    apply SepWP.done
    · simp
    · simp [hrunA]
    · have hZBase' : BitVec.zeroExtend 64 (BitVec.ofNat 32 baseSc) = BitVec.ofNat 64 baseSc := by
        apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
      have hZB1 : BitVec.zeroExtend 64 (BitVec.ofNat 32 (baseSc + 1)) = BitVec.ofNat 64 (baseSc + 1) := by
        apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
      have hZB2 : BitVec.zeroExtend 64 (BitVec.ofNat 32 (baseSc + 2)) = BitVec.ofNat 64 (baseSc + 2) := by
        apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
      refine ⟨⟨by simp [hspA], rfl, rfl, rfl,
        by repeat (first | apply procPres_setPC | apply procPres_advancePC | apply procPres_setPState | apply procPres_writeReg64 | apply procPres_writeReg32); exact hProcA,
        untouchedCS_step hcsA (by simp) (by simp) (by simp) (by simp [calleeSavedVRegs]),
        ?_, by simpa using hx1A, by simpa using hx2A, ?_, ?_, by simpa using hx20A⟩, Entails.refl _⟩
      · simpa [hBaseBv, hB2Bv] using hZB2
      · simpa [hBaseBv, hB1Bv] using hZB1
      · simpa [hBaseBv] using hZBase'
  · rintro sB PB hpcB hrunB ⟨⟨hspB, hbrkB, hpermB, hphysB, hProcB, hcsB, hx0B, hx1B, hx2B, hx3B, hx19B, hx20B⟩, hPB⟩
    apply SepWP.weaken_pre hPB
    have hSxMSc1 := sxtw_sbfm_ofNat hSc1Lt
    obtain ⟨_, _, hSxSc1Shl, _⟩ := sc_sxtw_bv sc1 hSc1Lt
    obtain ⟨_, _, hSxB1', _⟩ := sc_sxtw_bv (baseSc + 1) (by omega)
    have hPackSc1 : BitVec.zeroExtend 64
        (pack16 (scBytes.getD (2 * (baseSc + 1)) 0#8) (scBytes.getD (2 * (baseSc + 1) + 1) 0#8)) =
        BitVec.ofNat 64 sz1 := by
      rwa [← ByteSlice.readLE_two]
    have hPackSc2 : BitVec.zeroExtend 64
        (pack16 (scBytes.getD (2 * sc1) 0#8) (scBytes.getD (2 * sc1 + 1) 0#8)) =
        BitVec.ofNat 64 sz2 := by
      rwa [← ByteSlice.readLE_two]
    refine SepWP.seq (mid := tierCSmallPl27.base + 176#64)
      (Mid := fun sC PC =>
        (sC.sp = s0.sp - 80#64 ∧ sC.brk = sA.brk ∧ sC.mem.perm = sA.mem.perm ∧ sC.physMemAvail = sA.physMemAvail ∧
         MallocngProcPreserved s0 sC ∧ MallocImplUntouchedCS s0 sC ∧
         sC.readReg64 (.gpr 1#5) = BitVec.ofNat 64 (u + 1) ∧
         sC.readReg64 (.gpr 2#5) = scAddr ∧
         sC.readReg64 (.gpr 19#5) = BitVec.ofNat 64 sc1 ∧
         sC.readReg64 (.gpr 20#5) = BitVec.ofNat 64 req ∧
         sC.readReg64 (.gpr 21#5) = BitVec.ofNat 64 sc1) ∧
        (PC ⊢ (scAddr ↦ᵣ scBytes) ∗ (debAddr ↦ᵣ debBytes) ∗ G)) ?_ ?_
    · refine SepWP.step_ldr16
        (s' := (sB.writeReg64 (.gpr 3#5) (BitVec.ofNat 64 sz1)).setPC (tierCSmallPl27.base + 164#64))
        hpcB hrunB (by simp only [arm64_norm]; rfl) rfl
        (ea := scAddr + BitVec.ofNat 64 (2 * (baseSc + 1))) (wb := none)
        (by simp [evalAddrMode, extendVal, hx2B, hx3B, hSxB1'])
        (SepLoad16.of_pointsToBytesRO rfl (by omega) rfl)
        (by rw [applyWriteback, writeReg_W32_zext16, hPackSc1, BitVec.add_assoc]; rfl) ?_

      wp_steps
      apply SepWP.done
      · simp
      · simp [hrunB]
      · refine ⟨⟨by simp [hspB], hbrkB, hpermB, hphysB,
          by repeat (first | apply procPres_setPC | apply procPres_advancePC | apply procPres_setPState | apply procPres_writeReg64 | apply procPres_writeReg32); exact hProcB,
          untouchedCS_step hcsB (by simp) (by simp) (by simp) (by simp [calleeSavedVRegs]),
          by simpa using hx1B, by simpa using hx2B, ?_, by simpa using hx20B, ?_⟩, Entails.refl _⟩
        · simp [arm64_norm]
        · simpa [hx0B, hx19B, hx1B, hCsel] using hSxMSc1
    · rintro sC PC hpcC hrunC ⟨⟨hspC, hbrkC, hpermC, hphysC, hProcC, hcsC, hx1C, hx2C, hx19C, hx20C, hx21C⟩, hPC⟩
      apply SepWP.weaken_pre hPC
      refine SepWP.step_ldr16
        (s' := (sC.writeReg64 (.gpr 0#5) (BitVec.ofNat 64 sz2)).setPC (tierCSmallPl27.base + 180#64))
        hpcC hrunC (by simp only [arm64_norm]; rfl) rfl
        (ea := scAddr + BitVec.ofNat 64 (2 * sc1)) (wb := none)
        (by simp [evalAddrMode, extendVal, hx2C, hx19C, hSxSc1Shl])
        (SepLoad16.of_pointsToBytesRO rfl (by omega) rfl)
        (by rw [applyWriteback, writeReg_W32_zext16, hPackSc2, BitVec.add_assoc]; rfl) ?_

      wp_steps
      wp_if hBr2
      · have hSc0Eq : sc0 = sc1 := hSc2Le hBr2
        apply SepWP.done
        · simp
        · simp [hrunC]
        · refine ⟨⟨by simp [hspC], hbrkC, hpermC, hphysC,
            by repeat (first | apply procPres_setPC | apply procPres_advancePC | apply procPres_setPState | apply procPres_writeReg64 | apply procPres_writeReg32); exact hProcC,
            untouchedCS_step hcsC (by simp) (by simp) (by simp) (by simp [calleeSavedVRegs]),
            by simpa [hSc0Eq] using hx19C, by simpa using hx20C, by simpa [hSc0Eq] using hx21C⟩, Entails.refl _⟩
      · obtain ⟨hSc0Eq, hSc2Lt48⟩ := hSc2Gt hBr2
        have hSxMSc2 := sxtw_sbfm_ofNat hSc2Lt48
        obtain ⟨hSxSc2, _, _, _⟩ := sc_sxtw_bv (sc1 + 1) hSc2Lt48
        have hZSc2 : BitVec.zeroExtend 64 (BitVec.ofNat 32 (sc1 + 1)) = BitVec.ofNat 64 (sc1 + 1) := by
          apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
        have hTrSc1 : BitVec.truncate 32 (BitVec.ofNat 64 sc1) = BitVec.ofNat 32 sc1 := by
          apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
        wp_steps
        apply SepWP.done
        · simp
        · simp [hrunC]
        · refine ⟨⟨by simp [hspC], hbrkC, hpermC, hphysC,
            by repeat (first | apply procPres_setPC | apply procPres_advancePC | apply procPres_setPState | apply procPres_writeReg64 | apply procPres_writeReg32); exact hProcC,
            untouchedCS_step hcsC (by simp) (by simp) (by simp) (by simp [calleeSavedVRegs]),
            by simpa [hx19C, hTrSc1, hS1Add, hSc0Eq] using hZSc2,
            by simpa using hx20C,
            by simpa [hx19C, hTrSc1, hS1Add, hSc0Eq, hZSc2, hSxSc2] using hSxMSc2⟩, Entails.refl _⟩

theorem tierCAllocatorVm_malloc_sizeToClass [RlpTierCHeapPlaced]
    {tp : BitVec 64} {req sc0 : Nat} {s0 s : State} {F : SepProp}
    (hReq : req ≤ 131051)
    (hsc0 : sc0 = sizeToClassUnits ((req + 3) / 16))
    (hpc : s.pc = tierCSmallPl27.base + 60#64) (hrun : s.status = .Running)
    (hsp : s.sp = s0.sp - 80#64)
    (hProc : MallocngProcPreserved s0 s) (hcsHi : MallocImplUntouchedCS s0 s)
    (hx20 : s.readReg64 (.gpr 20#5) = BitVec.ofNat 64 req) :
    SepWP (tierCSmallPC27.rebase tierCSmallPl27.base (fun _ => none)) (tierCSmallPl27.base + 220#64) s
      (MallocngRoTablesA tierCEnframeStoreAddrs ∗ MallocngRuntime tierCEnframeStoreAddrs tp ∗ F)
      (fun s1 P1 =>
        (s1.sp = s0.sp - 80#64 ∧ s1.brk = s.brk ∧ s1.mem.perm = s.mem.perm ∧ s1.physMemAvail = s.physMemAvail ∧
         MallocngProcPreserved s0 s1 ∧ MallocImplUntouchedCS s0 s1 ∧
         s1.readReg64 (.gpr 19#5) = BitVec.ofNat 64 sc0 ∧
         s1.readReg64 (.gpr 20#5) = BitVec.ofNat 64 req ∧
         s1.readReg64 (.gpr 21#5) = BitVec.ofNat 64 sc0 ∧
         s1.readReg64 (.gpr 24#5) = pageOf tierCEnframeStoreAddrs.lock) ∧
        (P1 ⊢ MallocngRoTablesA tierCEnframeStoreAddrs ∗ MallocngRuntime tierCEnframeStoreAddrs tp ∗ F))
      (fun _ => ⌜False⌝) := by
  obtain ⟨hAdd3, hShr4, hLe9Iff, _hGt9Iff, _hSxtw9⟩ := sizeToClass_entry_bv req hReq
  have hu_hi : (req + 3) / 16 ≤ 8190 := by omega
  generalize hu_eq : (req + 3) / 16 = u at hsc0 hShr4 hLe9Iff hu_hi
  refine SepWP.seq (mid := tierCSmallPl27.base + 196#64)
    (Mid := fun s_m P_m =>
      (s_m.sp = s0.sp - 80#64 ∧ s_m.brk = s.brk ∧ s_m.mem.perm = s.mem.perm ∧ s_m.physMemAvail = s.physMemAvail ∧
       MallocngProcPreserved s0 s_m ∧ MallocImplUntouchedCS s0 s_m ∧
       s_m.readReg64 (.gpr 19#5) = BitVec.ofNat 64 sc0 ∧
       s_m.readReg64 (.gpr 20#5) = BitVec.ofNat 64 req ∧
       s_m.readReg64 (.gpr 21#5) = BitVec.ofNat 64 sc0) ∧
      (P_m ⊢ MallocngRoTablesA tierCEnframeStoreAddrs ∗ MallocngRuntime tierCEnframeStoreAddrs tp ∗ F)) ?_ ?_
  · have hRoEq : MallocngRoTablesA tierCEnframeStoreAddrs =
        ((tierCEnframeStoreAddrs.sizeClasses ↦ᵣ sizeClassBytes) ∗
         (tierCEnframeStoreAddrs.debruijnFree ↦ᵣ debruijn32Table) ∗
         ((tierCEnframeStoreAddrs.medCntTab ↦ᵣ medCntTabBytes) ∗
          (tierCEnframeStoreAddrs.smallCntTab ↦ᵣ smallCntTabBytes) ∗
          (tierCEnframeStoreAddrs.debruijnAlloc ↦ᵣ debruijn32Table))) := rfl
    rw [hRoEq]
    generalize hRoRestGen :
      ((tierCEnframeStoreAddrs.medCntTab ↦ᵣ medCntTabBytes) ∗
       (tierCEnframeStoreAddrs.smallCntTab ↦ᵣ smallCntTabBytes) ∗
       (tierCEnframeStoreAddrs.debruijnAlloc ↦ᵣ debruijn32Table)) = roRest at hRoEq ⊢
    wp_steps
    wp_if hBr9
    ·
      have hsc0_u : sc0 = u := by rw [hsc0]; simp [sizeToClassUnits, hBr9]
      have hSxM9 := sxtw_sbfm_ofNat (by omega : u < 48)
      wp_steps
      apply SepWP.done
      · simp
      · simp [hrun]
      · refine ⟨⟨by simp [hsp], rfl, rfl, rfl,
          by repeat (first | apply procPres_setPC | apply procPres_advancePC | apply procPres_setPState | apply procPres_writeReg64 | apply procPres_writeReg32); exact hProc,
          untouchedCS_step hcsHi (by simp) (by simp) (by simp) (by simp [calleeSavedVRegs]),
          by simp [hsc0_u],
          by simpa using hx20,
          by simpa [hAdd3, hShr4, hsc0_u] using hSxM9⟩, ?_⟩
        rw [← hRoEq]; exact Entails.refl _
    ·
      have hu_lo : 10 ≤ u := by omega
      obtain ⟨idx, bByte, baseSc, sc1, sz1, sz2, hReadDeb, hReadSc1, hReadSc2,
        hIdxLt, hBaseLt, hSc1Lt, hAddU, hTrU, hHashBv, hBaseBv, hB1Bv, hB2Bv,
        hCsel, hSc2Le, hSc2Gt, hS1Add⟩ := sizeToClass_large_unpack u hu_lo hu_hi
      have hScLen : sizeClassBytes.length = 96 := sizeClassBytes_length
      have hDebLen : debruijn32Table.length = 32 := debruijn32Table_length
      generalize hScGen : sizeClassBytes = scBytes at hScLen hReadSc1 hReadSc2 ⊢
      generalize hDebGen : debruijn32Table = debBytes at hDebLen hReadDeb ⊢
      refine SepWP.seq (mid := tierCSmallPl27.base + 140#64)
        (Mid := fun sA PA =>
          (sA.sp = s0.sp - 80#64 ∧ sA.brk = s.brk ∧ sA.mem.perm = s.mem.perm ∧ sA.physMemAvail = s.physMemAvail ∧
           MallocngProcPreserved s0 sA ∧ MallocImplUntouchedCS s0 sA ∧
           sA.readReg64 (.gpr 0#5) = BitVec.ofNat 64 idx ∧
           sA.readReg64 (.gpr 1#5) = BitVec.ofNat 64 (u + 1) ∧
           sA.readReg64 (.gpr 2#5) = tierCEnframeStoreAddrs.sizeClasses ∧
           sA.readReg64 (.gpr 3#5) = tierCEnframeStoreAddrs.debruijnFree ∧
           sA.readReg64 (.gpr 20#5) = BitVec.ofNat 64 req) ∧
          (PA ⊢ ((tierCEnframeStoreAddrs.sizeClasses ↦ᵣ scBytes) ∗
            (tierCEnframeStoreAddrs.debruijnFree ↦ᵣ debBytes) ∗ roRest) ∗ MallocngRuntime tierCEnframeStoreAddrs tp ∗ F)) ?_ ?_
      · wp_steps
        apply SepWP.done
        · simp
        · simp [hrun]
        · refine ⟨⟨by simp [hsp], rfl, rfl, rfl,
            by repeat (first | apply procPres_setPC | apply procPres_advancePC | apply procPres_setPState | apply procPres_writeReg64 | apply procPres_writeReg32); exact hProc,
            untouchedCS_step hcsHi (by simp) (by simp) (by simp) (by simp [calleeSavedVRegs]),
            ?_, ?_, by simp [arm64_norm], by simp [arm64_norm], by simpa using hx20⟩, Entails.refl _⟩
          · simpa [hAdd3, hShr4, hAddU, hTrU, sizeToClassHashRaw, arm64_norm] using hHashBv
          · simp
      · rintro sA PA hpcA hrunA ⟨⟨hspA, hbrkA, hpermA, hphysA, hProcA, hcsA, hx0A, hx1A, hx2A, hx3A, hx20A⟩, hPA⟩
        apply SepWP.weaken_pre (Entails.trans hPA (Entails.of_eq (by ac_rfl : (((tierCEnframeStoreAddrs.sizeClasses ↦ᵣ scBytes) ∗
            (tierCEnframeStoreAddrs.debruijnFree ↦ᵣ debBytes) ∗ roRest) ∗ MallocngRuntime tierCEnframeStoreAddrs tp ∗ F) =
          (tierCEnframeStoreAddrs.sizeClasses ↦ᵣ scBytes) ∗ (tierCEnframeStoreAddrs.debruijnFree ↦ᵣ debBytes) ∗
            (roRest ∗ MallocngRuntime tierCEnframeStoreAddrs tp ∗ F))))
        refine SepWP.mono (oom := fun _ => ⌜False⌝)
          (post := fun s_m P_m =>
            (s_m.sp = s0.sp - 80#64 ∧ s_m.brk = sA.brk ∧ s_m.mem.perm = sA.mem.perm ∧ s_m.physMemAvail = sA.physMemAvail ∧
             MallocngProcPreserved s0 s_m ∧ MallocImplUntouchedCS s0 s_m ∧
             s_m.readReg64 (.gpr 19#5) = BitVec.ofNat 64 sc0 ∧
             s_m.readReg64 (.gpr 20#5) = BitVec.ofNat 64 req ∧
             s_m.readReg64 (.gpr 21#5) = BitVec.ofNat 64 sc0) ∧
            (P_m ⊢ (tierCEnframeStoreAddrs.sizeClasses ↦ᵣ scBytes) ∗ (tierCEnframeStoreAddrs.debruijnFree ↦ᵣ debBytes) ∗
              (roRest ∗ MallocngRuntime tierCEnframeStoreAddrs tp ∗ F))) ?_ ?_ ?_
        · exact tierCAllocatorVm_malloc_stc_table hScLen hDebLen hReadDeb hReadSc1 hReadSc2
            hIdxLt hBaseLt hSc1Lt hBaseBv hB1Bv hB2Bv hCsel
            (fun h => hsc0.trans (hSc2Le h))
            (fun h => ⟨hsc0.trans (hSc2Gt h).1, (hSc2Gt h).2⟩)
            hS1Add hpcA hrunA hspA hProcA hcsA hx0A hx1A hx2A hx3A hx20A
        · rintro s_m P_m _hpc_m _hrun_m ⟨⟨hspm, hbrkm, hpermm, hphysm, hProcm, hcsm, hx19m, hx20m, hx21m⟩, hPm⟩
          refine ⟨⟨hspm, hbrkm.trans hbrkA, hpermm.trans hpermA, hphysm.trans hphysA, hProcm, hcsm, hx19m, hx20m, hx21m⟩, ?_⟩
          refine Entails.trans hPm ?_
          rw [← hScGen, ← hDebGen]
          refine Entails.of_eq ?_
          rw [show (tierCEnframeStoreAddrs.sizeClasses ↦ᵣ sizeClassBytes) ∗ (tierCEnframeStoreAddrs.debruijnFree ↦ᵣ debruijn32Table) ∗
                (roRest ∗ MallocngRuntime tierCEnframeStoreAddrs tp ∗ F) =
              ((tierCEnframeStoreAddrs.sizeClasses ↦ᵣ sizeClassBytes) ∗ (tierCEnframeStoreAddrs.debruijnFree ↦ᵣ debruijn32Table) ∗
                roRest) ∗ MallocngRuntime tierCEnframeStoreAddrs tp ∗ F by ac_rfl,
              ← hRoEq]
        · intro _ _ _ h; exact h
  ·
    rintro s_m P_m hpc_m hrun_m ⟨⟨hsp_m, hbrk_m, hperm_m, hphys_m, hProc_m, hcs_m, hx19_m, hx20_m, hx21_m⟩, hPm⟩
    apply SepWP.weaken_pre hPm
    dsimp only [MallocngRuntime]
    wp_steps
    apply SepWP.done
    · simp
    · simp [hrun_m]
    · refine ⟨⟨by simp [hsp_m], hbrk_m, hperm_m, hphys_m,
        by repeat (first | apply procPres_setPC | apply procPres_advancePC | apply procPres_setPState | apply procPres_writeReg64 | apply procPres_writeReg32); exact hProc_m,
        untouchedCS_step hcs_m (by simp) (by simp) (by simp) (by simp [calleeSavedVRegs]),
        by simpa using hx19_m, by simpa using hx20_m, by simpa using hx21_m,
        by simp [arm64_norm]⟩, Entails.refl _⟩


end CaseStudies.AlloyRlp.Proofs
