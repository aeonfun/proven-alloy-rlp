module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorVmAccounting
public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorMetaBrk
public import VerifiedLibraries.Mallocng.Proofs.PlacedFetchBase

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib ProofLib.ProgramReflection ProofLib.GenPlacedFetches
open VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

abbrev tierCMetaMapMpl [RlpTierCHeapPlaced] := nestedMpl

gen_block_fetches tierCMetaMap 25 alloyRlpTierCHeapMultiLib RlpTierCHeapPlaced 190 rebase rho sub
  [324 → 364, 476 → 504]

@[simp, arm64_norm, wp_norm] theorem tierCAllocatorVm_meta_context [RlpTierCHeapPlaced] :
    tierCMetaMapPl25.ρ "__malloc_context" = nestedMpl.ρ "__malloc_context" := by
  have hl : lookupBlockSym "__malloc_context" alloyRlpTierCHeapMultiLib.blocks = none := by decide
  simp [tierCMetaMapPl25, MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, hl]

@[simp, arm64_norm, wp_norm] theorem tierCAllocatorVm_meta_reserve_mmap [RlpTierCHeapPlaced] :
    tierCMetaMapPl25.base + 364#64 +
      (tierCMetaMapPl25.ρ "__mmap" - tierCMetaMapPl25.base - 364#64) = tierCVmPl33.base := by
  have hl : lookupBlockSym "__mmap" alloyRlpTierCHeapMultiLib.blocks = some (33, 0) := by decide
  have ha : tierCMetaMapPl25.ρ "__mmap" = tierCVmPl33.base := by
    simp [tierCMetaMapPl25, tierCVmPl33, MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, hl]
  rw [ha]
  bv_arith

@[simp, arm64_norm, wp_norm] theorem tierCAllocatorVm_meta_decommit_mmap [RlpTierCHeapPlaced] :
    tierCMetaMapPl25.base + 504#64 +
      (tierCMetaMapPl25.ρ "__mmap" - tierCMetaMapPl25.base - 504#64) = tierCVmPl33.base := by
  have hl : lookupBlockSym "__mmap" alloyRlpTierCHeapMultiLib.blocks = some (33, 0) := by decide
  have ha : tierCMetaMapPl25.ρ "__mmap" = tierCVmPl33.base := by
    simp [tierCMetaMapPl25, tierCVmPl33, MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, hl]
  rw [ha]
  bv_arith

@[simp, arm64_norm] theorem tierCMetaMapPC25_rebase_fetch_0x144 [RlpTierCHeapPlaced]
    (b : BitVec 64) (X : String → Option (State → State)) :
    (tierCMetaMapPC25.rebase b X).fetch (b + 324#64) =
      some (.addSubImm .W64 .ADD .x23 .x20
        ((lo12Of (nestedMpl.ρ "__malloc_context")).truncate 12) false) := by
  exact fetch_rebase_addLo12_of_placeable (w := 0x91000297#32) (r :=
    { off := 324, kind := .addLo12, sym := "__malloc_context" }) tierCMetaMapPlaceable25
    (by rfl_kernel) rfl (Or.inr (by rfl_kernel))
    (hookAtOff?_rebase_of_placeable (b := b) (X := X)
      tierCMetaMap25_code_eq tierCMetaMap25_tree_size tierCMetaMapPlaceable25 (by decide))
    (by rfl_kernel) rfl
    (by simpa only [tierCAllocatorVm_meta_context] using
      (blk_target_ext_zero (lib := tierCMetaMapLib25) (pl := tierCMetaMapPl25)
        (r := { off := 324, kind := .addLo12, sym := "__malloc_context" })
        (sym := "__malloc_context") rfl (by rfl_kernel) rfl)) rfl rfl

/-- The actual metadata reserve setup, including the variable hardware shift
and wrapping multiplication. No bound on the context counter or page register
is needed to identify the exact mmap arguments. -/
theorem tierCAllocatorVm_meta_reserve_entry [RlpTierCHeapPlaced] (s0 : State)
    (counter : BitVec 64)
    (hpc : s0.pc = tierCMetaMapPl25.base + 324#64) (hrun : s0.status = .Running)
    (hx20 : s0.readReg64 .x20 = Obj.pageOf (nestedMpl.ρ "__malloc_context")) :
    let scale := 2#64 <<< (counter.toNat % 64)
    SepWP (tierCMetaMapPC25.rebase tierCMetaMapPl25.base (fun _ => none)) tierCVmPl33.base s0
      ((nestedMpl.ρ "__malloc_context" + 48#64) ↦₆₄ counter)
      (sepPost (fun sf => sf.readReg64 .x0 = 0#64 ∧
        sf.readReg64 .x1 = s0.readReg64 .x24 * scale ∧
        sf.readReg64 .x2 = 0#64 ∧ sf.readReg64 .x3 = 0x22#64 ∧
        sf.readReg64 .x4 = BitVec.ofNat 64 (2^32 - 1) ∧ sf.readReg64 .x5 = 0#64 ∧
        sf.readReg64 .x22 = scale ∧ sf.readReg64 .x23 = nestedMpl.ρ "__malloc_context" ∧
        sf.readReg64 .lr = tierCMetaMapPl25.base + 368#64 ∧
        sf.sp = s0.sp ∧ sf.mem = s0.mem ∧ sf.physMemAvail = s0.physMemAvail ∧
        sf.brk = s0.brk ∧ MallocngProcPreserved s0 sf)
        ((nestedMpl.ρ "__malloc_context" + 48#64) ↦₆₄ counter)) := by
  dsimp only
  simp only [Reg.x20] at hx20
  wp_steps
  wp_done

/-- Reserve virtual metadata pages by the real body-to-wrapper BL and full
wrapper return. Both physical conservation and the exact PROT_NONE ownership
come from the real handler, including its genuine no-gap terminal outcome. -/
theorem tierCAllocatorVm_meta_reserve_return [RlpTierCHeapPlaced] (s0 : State)
    (counter : BitVec 64) (errno : BitVec 32)
    (hpc : s0.pc = tierCMetaMapPl25.base + 324#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem)
    (hx20 : s0.readReg64 .x20 = Obj.pageOf (nestedMpl.ρ "__malloc_context"))
    (hpos : 0 < (s0.readReg64 .x24 * (2#64 <<< (counter.toNat % 64))).toNat)
    (hmax : (s0.readReg64 .x24 * (2#64 <<< (counter.toNat % 64))).toNat ≤ 2^63 - 2) :
    let len := (s0.readReg64 .x24 * (2#64 <<< (counter.toNat % 64))).toNat
    SepWP (tierCMetaMapPC25.rebase tierCMetaMapPl25.base (fun _ => none))
      (tierCMetaMapPl25.base + 368#64) s0
      (((nestedMpl.ρ "__malloc_context" + 48#64) ↦₆₄ counter) ∗
        stackFrame s0 64 ∗ ((s0.tpidrEl0 - 0xa4#64) ↦₃₂ errno))
      (fun sf Q => sf.sp = s0.sp ∧
        CalleeSavedPreserved ((s0.writeReg64 .x22 (2#64 <<< (counter.toNat % 64))).writeReg64
          .x23 (nestedMpl.ρ "__malloc_context")) sf ∧
        (Q ⊢ (tierCAllocatorVmMmapReserveSpec s0.tpidrEl0 errno len).post () s0 sf ∗
          ((nestedMpl.ρ "__malloc_context" + 48#64) ↦₆₄ counter)))
      (fun sf => (tierCAllocatorVmMmapReserveSpec s0.tpidrEl0 errno len).onOom () s0 sf) := by
  dsimp only
  simp only [Reg.x20] at hx20
  wp_step; wp_step; wp_step; wp_step; wp_step; wp_step
  wp_step; wp_step; wp_step; wp_step; wp_step
  have hcall := MultiPlacedLib.subroutine_ok_of_block (P :=
    tierCMetaMapPC25.rebase tierCMetaMapPl25.base (fun _ => none)) (j := 33) (by decide)
    (tierCAllocatorVm_mmapReserve_ok s0.tpidrEl0 errno _ hpos hmax)
    (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _) rfl
  refine SepWP.call_subroutine_frame hcall (x := ())
    (F := ((nestedMpl.ρ "__malloc_context" + 48#64) ↦₆₄ counter))
    (by simp [arm64_norm]) (by simp [arm64_norm, hrun])
    (by simpa only [State.spAligned, arm64_norm] using hsp) rfl ?_ ?_ ?_ ?_ ?_
  · intro R hm
    simp only [MultiPlacedLib.withCodeLoaded, tierCAllocatorVmMmapReserveSpec,
      stackFrame, arm64_norm, hcl, and_self, pure_true, emp_sepConj]
    exact Satisfies.of_entails hm (by sep_entail)
  · intro R sf hs hm
    exact False.elim (not_satisfies_false_sepConj hm)
  · intro R code sf hs hm
    exact False.elim (not_satisfies_false_sepConj hm)
  · intro sf hpcf hrunf hspf hcsf
    refine SepWP.done hpcf hrunf ⟨hspf, ?_, ?_⟩
    · simpa only [CalleeSavedPreserved, arm64_norm] using hcsf
    · simp only [MultiPlacedLib.withCodeLoaded, tierCAllocatorVmMmapReserveSpec,
        MallocngProcPreserved, stackFrame, arm64_norm]
      exact Entails.refl _
  · intro R sf hs hm
    simp only [MultiPlacedLib.withCodeLoaded, tierCAllocatorVmMmapReserveSpec,
      arm64_norm, satisfies_pure_sepConj] at hm ⊢
    exact ⟨hm.1, Satisfies.drop_left hm.2⟩

/-- The actual successful-brk continuation decommits the initial guard page
with MAP_FIXED and PROT_NONE, rather than losing its physical credit. -/
theorem tierCAllocatorVm_meta_decommit_entry [RlpTierCHeapPlaced] (s0 : State)
    (guardAddr : BitVec 64)
    (hpc : s0.pc = tierCMetaMapPl25.base + 476#64) (hrun : s0.status = .Running)
    (hx1 : s0.readReg64 .x1 = nestedMpl.ρ "__malloc_context") :
    SepWP (tierCMetaMapPC25.rebase tierCMetaMapPl25.base (fun _ => none)) tierCVmPl33.base s0
      ((nestedMpl.ρ "__malloc_context" + 920#64) ↦₆₄ guardAddr)
      (sepPost (fun sf => sf.readReg64 .x0 = guardAddr ∧
        sf.readReg64 .x1 = s0.readReg64 .x24 ∧ sf.readReg64 .x2 = 0#64 ∧
        sf.readReg64 .x3 = 0x32#64 ∧ sf.readReg64 .x4 = BitVec.ofNat 64 (2^32 - 1) ∧
        sf.readReg64 .x5 = 0#64 ∧
        sf.readReg64 .x21 = s0.readReg64 .x22 - s0.readReg64 .x24 ∧
        sf.readReg64 .lr = tierCMetaMapPl25.base + 508#64 ∧
        sf.sp = s0.sp ∧ sf.mem = s0.mem ∧ sf.physMemAvail = s0.physMemAvail ∧
        sf.brk = s0.brk ∧ MallocngProcPreserved s0 sf)
        ((nestedMpl.ρ "__malloc_context" + 920#64) ↦₆₄ guardAddr)) := by
  simp only [Reg.x1] at hx1
  wp_steps
  wp_done

/-- Complete the actual guard decommit call, including VM-wait and the errno
normalizer, with the precise physical refund and protected-byte ownership.
Only the internal owned-page conditions are required; no allocator bundle. -/
theorem tierCAllocatorVm_meta_decommit_return [RlpTierCHeapPlaced] (s0 : State)
    (guardAddr : BitVec 64) (bs : List (BitVec 8)) (len : Nat) (errno : BitVec 32)
    (hbs : bs.length = len) (hpos : 0 < len) (hl : 4096 ∣ len)
    (hmin : 65536 ≤ guardAddr.toNat) (ha : 4096 ∣ guardAddr.toNat)
    (hfit : guardAddr.toNat + len ≤ 2^48)
    (hpc : s0.pc = tierCMetaMapPl25.base + 476#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem)
    (hx1 : s0.readReg64 .x1 = nestedMpl.ρ "__malloc_context")
    (hx24 : (s0.readReg64 .x24).toNat = len) :
    SepWP (tierCMetaMapPC25.rebase tierCMetaMapPl25.base (fun _ => none))
      (tierCMetaMapPl25.base + 508#64) s0
      (((nestedMpl.ρ "__malloc_context" + 920#64) ↦₆₄ guardAddr) ∗
        stackFrame s0 64 ∗ ((s0.tpidrEl0 - 0xa4#64) ↦₃₂ errno) ∗
        (guardAddr ↦ₛ bs) ∗ memMapped guardAddr len)
      (fun sf Q => sf.sp = s0.sp ∧
        CalleeSavedPreserved (s0.writeReg64 .x21 (s0.readReg64 .x22 - s0.readReg64 .x24)) sf ∧
        (Q ⊢ (tierCAllocatorVmMmapDecommitSpec s0.tpidrEl0 guardAddr errno bs len).post () s0 sf ∗
          ((nestedMpl.ρ "__malloc_context" + 920#64) ↦₆₄ guardAddr))) := by
  simp only [Reg.x1, Reg.x24] at hx1 hx24
  wp_step; wp_step; wp_step; wp_step
  wp_step; wp_step; wp_step; wp_step
  have hcall := MultiPlacedLib.subroutine_ok_of_block (P :=
    tierCMetaMapPC25.rebase tierCMetaMapPl25.base (fun _ => none)) (j := 33) (by decide)
    (tierCAllocatorVm_mmapDecommit_ok s0.tpidrEl0 guardAddr errno bs len hbs hpos hl hmin ha hfit)
    (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _) rfl
  refine SepWP.call_subroutine_frame hcall (x := ())
    (F := ((nestedMpl.ρ "__malloc_context" + 920#64) ↦₆₄ guardAddr))
    (by simp [arm64_norm]) (by simp [arm64_norm, hrun])
    (by simpa only [State.spAligned, arm64_norm] using hsp) rfl ?_ ?_ ?_ ?_ ?_
  · intro R hm
    simp only [MultiPlacedLib.withCodeLoaded, tierCAllocatorVmMmapDecommitSpec,
      stackFrame, arm64_norm, hcl, hx24, and_self, pure_true, emp_sepConj]
    exact Satisfies.of_entails hm (by sep_entail)
  · intro R sf hs hm
    exact False.elim (not_satisfies_false_sepConj hm)
  · intro R code sf hs hm
    exact False.elim (not_satisfies_false_sepConj hm)
  · intro sf hpcf hrunf hspf hcsf
    refine SepWP.done hpcf hrunf ⟨hspf, ?_, ?_⟩
    · simpa only [CalleeSavedPreserved, arm64_norm] using hcsf
    · simp only [MultiPlacedLib.withCodeLoaded, tierCAllocatorVmMmapDecommitSpec,
        MallocngProcPreserved, stackFrame, arm64_norm]
      exact Entails.refl _
  · intro R sf hs hm
    exact False.elim (not_satisfies_false_sepConj hm)

end CaseStudies.AlloyRlp.Proofs
