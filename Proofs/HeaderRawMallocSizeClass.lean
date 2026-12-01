module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawMallocClaimReturn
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
  via_placement rawPl27 rawPlaceable27 [88 → 88, 204 → 204]

@[simp, arm64_norm] theorem raw_malloc_add_96_fetch [RlpRawPlaced]
    (b : BitVec 64) (X : String → Option (State → State)) :
    (rawPC27.rebase b X).fetch (b + 96#64) =
      some (.addSubImm .W64 .ADD (.gpr 3#5) (.gpr 3#5)
        ((lo12Of (rawPl27.ρ "debruijn32.4681 [musl_heap]")).truncate 12) false) := by
  exact fetch_rebase_addLo12_of_placeable
    (r := {off := 96, kind := .addLo12, sym := "debruijn32.4681 [musl_heap]"})
    (w := 0x91000063#32) rawPlaceable27 (by rfl_kernel) rfl
    (Or.inr (by rfl_kernel))
    (hookAtOff?_rebase_of_placeable (b := b) (X := X)
      raw27_code_eq raw27_tree_size rawPlaceable27 (by decide))
    (by rfl_kernel) rfl
    (blk_target_ext_zero (lib := rawLib27) (pl := rawPl27)
      (sym := "debruijn32.4681 [musl_heap]") rfl (by rfl_kernel) rfl) rfl rfl

attribute [local simp, arm64_norm, wp_norm] raw_malloc_size_classes_addr raw_malloc_debruijn_addr raw_malloc_lock_addr raw_malloc_libc_addr

/-! Actual small/medium size-class selection and lock test in retained
block27. The frame pointer and physical budget are preserved explicitly.
The table/arithmetic lemmas are reused from the stock proof; all instruction
steps below use the actual Tier C program. -/

theorem raw_malloc_stc_table_step [RlpRawPlaced] {framePtr : BitVec 64} {phys : Nat}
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
    (hpcA : sA.pc = rawPl27.base + miOff_stc_ldrb) (hrunA : sA.status = .Running)
    (hspA : sA.sp = s0.sp - 80#64)
    (hProcA : MallocngProcPreserved s0 sA) (hcsA : RawMallocEnframePreserved s0 sA framePtr phys)
    (hx0A : sA.readReg64 (.gpr 0#5) = BitVec.ofNat 64 idx)
    (hx1A : sA.readReg64 (.gpr 1#5) = BitVec.ofNat 64 (u + 1))
    (hx2A : sA.readReg64 (.gpr 2#5) = scAddr)
    (hx3A : sA.readReg64 (.gpr 3#5) = debAddr)
    (hx20A : sA.readReg64 (.gpr 20#5) = BitVec.ofNat 64 req) :
    SepWP (rawPC27.rebase rawPl27.base (fun _ => none)) (rawPl27.base + miOff_lock_check) sA
      (((scAddr ↦ᵣ scBytes) ∗ (debAddr ↦ᵣ debBytes) ∗ G))
      (fun s_m P_m =>
        (s_m.sp = s0.sp - 80#64 ∧ s_m.brk = sA.brk ∧ s_m.mem.perm = sA.mem.perm ∧
         MallocngProcPreserved s0 s_m ∧ RawMallocEnframePreserved s0 s_m framePtr phys ∧
         s_m.readReg64 (.gpr 19#5) = BitVec.ofNat 64 sc0 ∧
         s_m.readReg64 (.gpr 20#5) = BitVec.ofNat 64 req ∧
         s_m.readReg64 (.gpr 21#5) = BitVec.ofNat 64 sc0) ∧
        (P_m ⊢ (scAddr ↦ᵣ scBytes) ∗ (debAddr ↦ᵣ debBytes) ∗ G))
      (fun _ => ⌜False⌝) := by
  have hIdxUxt : BitVec.setWidth 64 (BitVec.ofNat 32 idx) = BitVec.ofNat 64 idx := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
  refine SepWP.seq (mid := rawPl27.base + miOff_stc_ldrh1)
    (Mid := fun sB PB =>
      (sB.sp = s0.sp - 80#64 ∧ sB.brk = sA.brk ∧ sB.mem.perm = sA.mem.perm ∧
       MallocngProcPreserved s0 sB ∧ RawMallocEnframePreserved s0 sB framePtr phys ∧
       sB.readReg64 (.gpr 0#5) = BitVec.ofNat 64 (baseSc + 2) ∧
       sB.readReg64 (.gpr 1#5) = BitVec.ofNat 64 (u + 1) ∧
       sB.readReg64 (.gpr 2#5) = scAddr ∧
       sB.readReg64 (.gpr 3#5) = BitVec.ofNat 64 (baseSc + 1) ∧
       sB.readReg64 (.gpr 19#5) = BitVec.ofNat 64 baseSc ∧
       sB.readReg64 (.gpr 20#5) = BitVec.ofNat 64 req) ∧
      (PB ⊢ (scAddr ↦ᵣ scBytes) ∗ (debAddr ↦ᵣ debBytes) ∗ G)) ?_ ?_
  · refine SepWP.step_ldr8
      (s' := (sA.writeReg64 (.gpr 19#5) (BitVec.ofNat 64 bByte.toNat)).setPC (rawPl27.base + miOff_stc_after_ldrb))
      hpcA hrunA (by dsimp only [miOff_stc_ldrb]; simp only [arm64_norm]; rfl) rfl
      (ea := debAddr + BitVec.ofNat 64 idx) (wb := none)
      (by simp [evalAddrMode, extendVal, hx3A, hx0A, hIdxUxt])
      (SepLoad8.right (SepLoad8.of_pointsToBytesRO rfl (by omega) rfl))
      (by rw [applyWriteback, writeReg_W32_zext8, hReadDeb, BitVec.add_assoc]; rfl) ?_
    dsimp only [miOff_stc_after_ldrb, miOff_stc_ldrh1]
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
      refine ⟨⟨by simp [hspA], rfl, rfl,
        by repeat (first | apply procPres_setPC | apply procPres_advancePC | apply procPres_setPState | apply procPres_writeReg64 | apply procPres_writeReg32); exact hProcA,
        raw_malloc_enframe_preserved_step hcsA (by simp) (by simp) (by simp) (by simp [calleeSavedVRegs]) (by simp) (by simp),
        ?_, by simpa using hx1A, by simpa using hx2A, ?_, ?_, by simpa using hx20A⟩, Entails.refl _⟩
      · simpa [hBaseBv, hB2Bv] using hZB2
      · simpa [hBaseBv, hB1Bv] using hZB1
      · simpa [hBaseBv] using hZBase'
  · rintro sB PB hpcB hrunB ⟨⟨hspB, hbrkB, hpermB, hProcB, hcsB, hx0B, hx1B, hx2B, hx3B, hx19B, hx20B⟩, hPB⟩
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
    refine SepWP.seq (mid := rawPl27.base + miOff_stc_ldrh2)
      (Mid := fun sC PC =>
        (sC.sp = s0.sp - 80#64 ∧ sC.brk = sA.brk ∧ sC.mem.perm = sA.mem.perm ∧
         MallocngProcPreserved s0 sC ∧ RawMallocEnframePreserved s0 sC framePtr phys ∧
         sC.readReg64 (.gpr 1#5) = BitVec.ofNat 64 (u + 1) ∧
         sC.readReg64 (.gpr 2#5) = scAddr ∧
         sC.readReg64 (.gpr 19#5) = BitVec.ofNat 64 sc1 ∧
         sC.readReg64 (.gpr 20#5) = BitVec.ofNat 64 req ∧
         sC.readReg64 (.gpr 21#5) = BitVec.ofNat 64 sc1) ∧
        (PC ⊢ (scAddr ↦ᵣ scBytes) ∗ (debAddr ↦ᵣ debBytes) ∗ G)) ?_ ?_
    · refine SepWP.step_ldr16
        (s' := (sB.writeReg64 (.gpr 3#5) (BitVec.ofNat 64 sz1)).setPC (rawPl27.base + miOff_stc_after_ldrh1))
        hpcB hrunB (by dsimp only [miOff_stc_ldrh1]; simp only [arm64_norm]; rfl) rfl
        (ea := scAddr + BitVec.ofNat 64 (2 * (baseSc + 1))) (wb := none)
        (by simp [evalAddrMode, extendVal, hx2B, hx3B, hSxB1'])
        (SepLoad16.of_pointsToBytesRO rfl (by omega) rfl)
        (by rw [applyWriteback, writeReg_W32_zext16, hPackSc1, BitVec.add_assoc]; rfl) ?_
      dsimp only [miOff_stc_after_ldrh1, miOff_stc_ldrh2]
      wp_steps
      apply SepWP.done
      · simp
      · simp [hrunB]
      · refine ⟨⟨by simp [hspB], hbrkB, hpermB,
          by repeat (first | apply procPres_setPC | apply procPres_advancePC | apply procPres_setPState | apply procPres_writeReg64 | apply procPres_writeReg32); exact hProcB,
          raw_malloc_enframe_preserved_step hcsB (by simp) (by simp) (by simp) (by simp [calleeSavedVRegs]) (by simp) (by simp),
          by simpa using hx1B, by simpa using hx2B, ?_, by simpa using hx20B, ?_⟩, Entails.refl _⟩
        · simp [arm64_norm]
        · simpa [hx0B, hx19B, hx1B, hCsel] using hSxMSc1
    · rintro sC PC hpcC hrunC ⟨⟨hspC, hbrkC, hpermC, hProcC, hcsC, hx1C, hx2C, hx19C, hx20C, hx21C⟩, hPC⟩
      apply SepWP.weaken_pre hPC
      refine SepWP.step_ldr16
        (s' := (sC.writeReg64 (.gpr 0#5) (BitVec.ofNat 64 sz2)).setPC (rawPl27.base + miOff_stc_after_ldrh2))
        hpcC hrunC (by dsimp only [miOff_stc_ldrh2]; simp only [arm64_norm]; rfl) rfl
        (ea := scAddr + BitVec.ofNat 64 (2 * sc1)) (wb := none)
        (by simp [evalAddrMode, extendVal, hx2C, hx19C, hSxSc1Shl])
        (SepLoad16.of_pointsToBytesRO rfl (by omega) rfl)
        (by rw [applyWriteback, writeReg_W32_zext16, hPackSc2, BitVec.add_assoc]; rfl) ?_
      dsimp only [miOff_stc_after_ldrh2, miOff_lock_check]
      wp_steps
      wp_if hBr2
      · have hSc0Eq : sc0 = sc1 := hSc2Le hBr2
        apply SepWP.done
        · simp
        · simp [hrunC]
        · refine ⟨⟨by simp [hspC], hbrkC, hpermC,
            by repeat (first | apply procPres_setPC | apply procPres_advancePC | apply procPres_setPState | apply procPres_writeReg64 | apply procPres_writeReg32); exact hProcC,
            raw_malloc_enframe_preserved_step hcsC (by simp) (by simp) (by simp) (by simp [calleeSavedVRegs]) (by simp) (by simp),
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
        · refine ⟨⟨by simp [hspC], hbrkC, hpermC,
            by repeat (first | apply procPres_setPC | apply procPres_advancePC | apply procPres_setPState | apply procPres_writeReg64 | apply procPres_writeReg32); exact hProcC,
            raw_malloc_enframe_preserved_step hcsC (by simp) (by simp) (by simp) (by simp [calleeSavedVRegs]) (by simp) (by simp),
            by simpa [hx19C, hTrSc1, hS1Add, hSc0Eq] using hZSc2,
            by simpa using hx20C,
            by simpa [hx19C, hTrSc1, hS1Add, hSc0Eq, hZSc2, hSxSc2] using hSxMSc2⟩, Entails.refl _⟩

theorem raw_malloc_sizeToClass_lock_step [RlpRawPlaced] {framePtr : BitVec 64} {phys : Nat}
    {tp : BitVec 64} {req sc0 : Nat} {s0 s : State} {F : SepProp}
    (hReq : req ≤ 131051)
    (hsc0 : sc0 = sizeToClassUnits ((req + 3) / 16))
    (hpc : s.pc = rawPl27.base + miOff_small_entry) (hrun : s.status = .Running)
    (hsp : s.sp = s0.sp - 80#64)
    (hProc : MallocngProcPreserved s0 s) (hcsHi : RawMallocEnframePreserved s0 s framePtr phys)
    (hx20 : s.readReg64 (.gpr 20#5) = BitVec.ofNat 64 req) :
    SepWP (rawPC27.rebase rawPl27.base (fun _ => none)) (rawPl27.base + miOff_after_lock) s
      (MallocngRoTablesA (rawAllocatorAddrs rawMpl) ∗ MallocngRuntime (rawAllocatorAddrs rawMpl) tp ∗ F)
      (fun s1 P1 =>
        (s1.sp = s0.sp - 80#64 ∧ s1.brk = s.brk ∧ s1.mem.perm = s.mem.perm ∧
         MallocngProcPreserved s0 s1 ∧ RawMallocEnframePreserved s0 s1 framePtr phys ∧
         s1.readReg64 (.gpr 19#5) = BitVec.ofNat 64 sc0 ∧
         s1.readReg64 (.gpr 20#5) = BitVec.ofNat 64 req ∧
         s1.readReg64 (.gpr 21#5) = BitVec.ofNat 64 sc0 ∧
         s1.readReg64 (.gpr 24#5) = pageOf (rawAllocatorAddrs rawMpl).lock) ∧
        (P1 ⊢ MallocngRoTablesA (rawAllocatorAddrs rawMpl) ∗ MallocngRuntime (rawAllocatorAddrs rawMpl) tp ∗ F))
      (fun _ => ⌜False⌝) := by
  have hf96 := raw_malloc_add_96_fetch rawPl27.base (fun _ => none)
  obtain ⟨hAdd3, hShr4, hLe9Iff, _hGt9Iff, _hSxtw9⟩ := sizeToClass_entry_bv req hReq
  have hu_hi : (req + 3) / 16 ≤ 8190 := by omega
  generalize hu_eq : (req + 3) / 16 = u at hsc0 hShr4 hLe9Iff hu_hi
  refine SepWP.seq (mid := rawPl27.base + miOff_lock_check)
    (Mid := fun s_m P_m =>
      (s_m.sp = s0.sp - 80#64 ∧ s_m.brk = s.brk ∧ s_m.mem.perm = s.mem.perm ∧
       MallocngProcPreserved s0 s_m ∧ RawMallocEnframePreserved s0 s_m framePtr phys ∧
       s_m.readReg64 (.gpr 19#5) = BitVec.ofNat 64 sc0 ∧
       s_m.readReg64 (.gpr 20#5) = BitVec.ofNat 64 req ∧
       s_m.readReg64 (.gpr 21#5) = BitVec.ofNat 64 sc0) ∧
      (P_m ⊢ MallocngRoTablesA (rawAllocatorAddrs rawMpl) ∗ MallocngRuntime (rawAllocatorAddrs rawMpl) tp ∗ F)) ?_ ?_
  · have hRoEq : MallocngRoTablesA (rawAllocatorAddrs rawMpl) =
        (((rawAllocatorAddrs rawMpl).sizeClasses ↦ᵣ sizeClassBytes) ∗
         ((rawAllocatorAddrs rawMpl).debruijnFree ↦ᵣ debruijn32Table) ∗
         (((rawAllocatorAddrs rawMpl).medCntTab ↦ᵣ medCntTabBytes) ∗
          ((rawAllocatorAddrs rawMpl).smallCntTab ↦ᵣ smallCntTabBytes) ∗
          ((rawAllocatorAddrs rawMpl).debruijnAlloc ↦ᵣ debruijn32Table))) := rfl
    rw [hRoEq]
    generalize hRoRestGen :
      (((rawAllocatorAddrs rawMpl).medCntTab ↦ᵣ medCntTabBytes) ∗
       ((rawAllocatorAddrs rawMpl).smallCntTab ↦ᵣ smallCntTabBytes) ∗
       ((rawAllocatorAddrs rawMpl).debruijnAlloc ↦ᵣ debruijn32Table)) = roRest at hRoEq ⊢
    wp_steps
    wp_if hBr9
    ·
      have hsc0_u : sc0 = u := by rw [hsc0]; simp [sizeToClassUnits, hBr9]
      have hSxM9 := sxtw_sbfm_ofNat (by omega : u < 48)
      wp_steps
      apply SepWP.done
      · simp
      · simp [hrun]
      · refine ⟨⟨by simp [hsp], rfl, rfl,
          by repeat (first | apply procPres_setPC | apply procPres_advancePC | apply procPres_setPState | apply procPres_writeReg64 | apply procPres_writeReg32); exact hProc,
          raw_malloc_enframe_preserved_step hcsHi (by simp) (by simp) (by simp) (by simp [calleeSavedVRegs]) (by simp) (by simp),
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
      refine SepWP.seq (mid := rawPl27.base + miOff_stc_ldrb)
        (Mid := fun sA PA =>
          (sA.sp = s0.sp - 80#64 ∧ sA.brk = s.brk ∧ sA.mem.perm = s.mem.perm ∧
           MallocngProcPreserved s0 sA ∧ RawMallocEnframePreserved s0 sA framePtr phys ∧
           sA.readReg64 (.gpr 0#5) = BitVec.ofNat 64 idx ∧
           sA.readReg64 (.gpr 1#5) = BitVec.ofNat 64 (u + 1) ∧
           sA.readReg64 (.gpr 2#5) = (rawAllocatorAddrs rawMpl).sizeClasses ∧
           sA.readReg64 (.gpr 3#5) = (rawAllocatorAddrs rawMpl).debruijnFree ∧
           sA.readReg64 (.gpr 20#5) = BitVec.ofNat 64 req) ∧
          (PA ⊢ (((rawAllocatorAddrs rawMpl).sizeClasses ↦ᵣ scBytes) ∗
            ((rawAllocatorAddrs rawMpl).debruijnFree ↦ᵣ debBytes) ∗ roRest) ∗ MallocngRuntime (rawAllocatorAddrs rawMpl) tp ∗ F)) ?_ ?_
      · wp_steps
        apply SepWP.done
        · simp
        · simp [hrun]
        · refine ⟨⟨by simp [hsp], rfl, rfl,
            by repeat (first | apply procPres_setPC | apply procPres_advancePC | apply procPres_setPState | apply procPres_writeReg64 | apply procPres_writeReg32); exact hProc,
            raw_malloc_enframe_preserved_step hcsHi (by simp) (by simp) (by simp) (by simp [calleeSavedVRegs]) (by simp) (by simp),
            ?_, ?_, by simp [arm64_norm], by simp [arm64_norm], by simpa using hx20⟩, Entails.refl _⟩
          · simpa [hAdd3, hShr4, hAddU, hTrU, sizeToClassHashRaw, arm64_norm] using hHashBv
          · simp
      · rintro sA PA hpcA hrunA ⟨⟨hspA, hbrkA, hpermA, hProcA, hcsA, hx0A, hx1A, hx2A, hx3A, hx20A⟩, hPA⟩
        apply SepWP.weaken_pre (Entails.trans hPA (Entails.of_eq (by ac_rfl : ((((rawAllocatorAddrs rawMpl).sizeClasses ↦ᵣ scBytes) ∗
            ((rawAllocatorAddrs rawMpl).debruijnFree ↦ᵣ debBytes) ∗ roRest) ∗ MallocngRuntime (rawAllocatorAddrs rawMpl) tp ∗ F) =
          ((rawAllocatorAddrs rawMpl).sizeClasses ↦ᵣ scBytes) ∗ ((rawAllocatorAddrs rawMpl).debruijnFree ↦ᵣ debBytes) ∗
            (roRest ∗ MallocngRuntime (rawAllocatorAddrs rawMpl) tp ∗ F))))
        refine SepWP.mono (oom := fun _ => ⌜False⌝)
          (post := fun s_m P_m =>
            (s_m.sp = s0.sp - 80#64 ∧ s_m.brk = sA.brk ∧ s_m.mem.perm = sA.mem.perm ∧
             MallocngProcPreserved s0 s_m ∧ RawMallocEnframePreserved s0 s_m framePtr phys ∧
             s_m.readReg64 (.gpr 19#5) = BitVec.ofNat 64 sc0 ∧
             s_m.readReg64 (.gpr 20#5) = BitVec.ofNat 64 req ∧
             s_m.readReg64 (.gpr 21#5) = BitVec.ofNat 64 sc0) ∧
            (P_m ⊢ ((rawAllocatorAddrs rawMpl).sizeClasses ↦ᵣ scBytes) ∗ ((rawAllocatorAddrs rawMpl).debruijnFree ↦ᵣ debBytes) ∗
              (roRest ∗ MallocngRuntime (rawAllocatorAddrs rawMpl) tp ∗ F))) ?_ ?_ ?_
        · exact raw_malloc_stc_table_step hScLen hDebLen hReadDeb hReadSc1 hReadSc2
            hIdxLt hBaseLt hSc1Lt hBaseBv hB1Bv hB2Bv hCsel
            (fun h => hsc0.trans (hSc2Le h))
            (fun h => ⟨hsc0.trans (hSc2Gt h).1, (hSc2Gt h).2⟩)
            hS1Add hpcA hrunA hspA hProcA hcsA hx0A hx1A hx2A hx3A hx20A
        · rintro s_m P_m _hpc_m _hrun_m ⟨⟨hspm, hbrkm, hpermm, hProcm, hcsm, hx19m, hx20m, hx21m⟩, hPm⟩
          refine ⟨⟨hspm, hbrkm.trans hbrkA, hpermm.trans hpermA, hProcm, hcsm, hx19m, hx20m, hx21m⟩, ?_⟩
          refine Entails.trans hPm ?_
          rw [← hScGen, ← hDebGen]
          refine Entails.of_eq ?_
          rw [show ((rawAllocatorAddrs rawMpl).sizeClasses ↦ᵣ sizeClassBytes) ∗ ((rawAllocatorAddrs rawMpl).debruijnFree ↦ᵣ debruijn32Table) ∗
                (roRest ∗ MallocngRuntime (rawAllocatorAddrs rawMpl) tp ∗ F) =
              (((rawAllocatorAddrs rawMpl).sizeClasses ↦ᵣ sizeClassBytes) ∗ ((rawAllocatorAddrs rawMpl).debruijnFree ↦ᵣ debruijn32Table) ∗
                roRest) ∗ MallocngRuntime (rawAllocatorAddrs rawMpl) tp ∗ F by ac_rfl,
              ← hRoEq]
        · intro _ _ _ h; exact h
  ·
    rintro s_m P_m hpc_m hrun_m ⟨⟨hsp_m, hbrk_m, hperm_m, hProc_m, hcs_m, hx19_m, hx20_m, hx21_m⟩, hPm⟩
    apply SepWP.weaken_pre hPm
    dsimp only [MallocngRuntime]
    wp_steps
    apply SepWP.done
    · simp
    · simp [hrun_m]
    · refine ⟨⟨by simp [hsp_m], hbrk_m, hperm_m,
        by repeat (first | apply procPres_setPC | apply procPres_advancePC | apply procPres_setPState | apply procPres_writeReg64 | apply procPres_writeReg32); exact hProc_m,
        raw_malloc_enframe_preserved_step hcs_m (by simp) (by simp) (by simp) (by simp [calleeSavedVRegs]) (by simp) (by simp),
        by simpa using hx19_m, by simpa using hx20_m, by simpa using hx21_m,
        by simp [arm64_norm]⟩, Entails.refl _⟩


end CaseStudies.AlloyRlp.Proofs.Raw
