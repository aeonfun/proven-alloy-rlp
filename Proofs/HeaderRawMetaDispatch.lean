module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawMetaEntry

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs
open VerifiedLibraries.Mallocng.Proofs.AllocMetaFullH
open ProofLib.ProgramReflection ProofLib.GenPlacedFetches

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

gen_placed_odd_sites rawPC25 rawLib25 rawTree25 raw25_code_eq raw25_tree_size
  via_placement rawPl25 rawPlaceable25 [228 → 228]

@[simp, arm64_norm] theorem raw_meta_libc_244_fetch [RlpRawPlaced]
    (b : BitVec 64) (X : String → Option (State → State)) :
    (rawPC25.rebase b X).fetch (b + 244#64) =
      some (.ldr .W64 .X64 false (.gpr 0#5)
        (.Offset (.gpr 0#5) (lo12Of (rawPl25.ρ "__libc" + 48#64)))) := by
  exact PlacedLib.fetch_rebase_ldstLo12_of_placeable
    (r := {off := 244, kind := .ldst64Lo12, sym := "__libc", addend := 48})
    (w := 0xf9400000#32) (scale := 3) rawPlaceable25 (by rfl_kernel) rfl
    (hookAtOff?_rebase_of_placeable (b := b) (X := X)
      raw25_code_eq raw25_tree_size rawPlaceable25 (by decide))
    (by rfl_kernel) rfl rfl rfl
    (by rfl_kernel) rfl

/-- The real initialized slow-path prologue, including the zero free/bump
branches, additional register saves and the libc page-size maximum. No
incoming argument register, condition flag or page-size-register premise
is used. The actual owned libc cell determines the 4096-byte page size. -/
theorem raw_meta_slow_entry [RlpRawPlaced] (s0 : State) (pages : BitVec 64)
    (hpc : s0.pc = rawPl25.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl s0.mem) :
    let ctx := rawPl25.ρ "__malloc_context"
    SepWP (rawPC25.rebase rawPl25.base (fun _ => none)) (rawPl25.base + 260#64) s0
      (((ctx + 8#64) ↦₃₂ 1#32) ∗ ((ctx + 16#64) ↦₆₄ 0#64) ∗
        ((ctx + 32#64) ↦₆₄ 0#64) ∗ ((ctx + 40#64) ↦₆₄ pages) ∗
        ((rawPl25.ρ "__libc" + 48#64) ↦₆₄ 4096#64) ∗ stackFrame s0 80)
      (sepPost (fun sf => sf.sp = s0.sp - 80#64 ∧
        sf.readReg64 .x1 = ctx ∧ sf.readReg64 .x2 = pages ∧
        sf.readReg64 .x20 + lo12Of ctx = ctx ∧ sf.readReg64 .x24 = 4096#64 ∧
        Cs25Preserved s0 sf ∧ MallocngProcPreserved s0 sf ∧ sf.brk = s0.brk ∧
        sf.mem.perm = s0.mem.perm ∧ sf.physMemAvail = s0.physMemAvail ∧
        physPlusRw sf = physPlusRw s0 ∧ HeapRwUpgrade s0.mem sf.mem [] ∧
        alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl sf.mem)
        (((ctx + 8#64) ↦₃₂ 1#32) ∗ ((ctx + 16#64) ↦₆₄ 0#64) ∗
          ((ctx + 32#64) ↦₆₄ 0#64) ∗ ((ctx + 40#64) ↦₆₄ pages) ∗
          ((rawPl25.ρ "__libc" + 48#64) ↦₆₄ 4096#64) ∗
          rawMetaSavedRegs (s0.sp - 80#64) s0 ∗ memRegion (s0.sp - 16#64) 16)) := by
  dsimp only
  have hf16 := raw_meta_add_16_fetch rawPl25.base (fun _ => none)
  have hf28 := raw_meta_add_28_fetch rawPl25.base (fun _ => none)
  have hf244 := raw_meta_libc_244_fetch rawPl25.base (fun _ => none)
  have hsa : (s0.sp &&& 15#64 == 0#64) = true := hsp
  unfold stackFrame
  rw [show (80 : Nat) = 8 * 10 by rfl, memRegion_cells _ 10 (by decide)]
  cells_unfold
  apply SepWP.exists_elim; intro v80
  apply SepWP.exists_elim; intro v72
  apply SepWP.exists_elim; intro v64
  apply SepWP.exists_elim; intro v56
  apply SepWP.exists_elim; intro v48
  apply SepWP.exists_elim; intro v40
  apply SepWP.exists_elim; intro v32
  apply SepWP.exists_elim; intro v24
  apply SepWP.exists_elim; intro v16
  apply SepWP.exists_elim; intro v8
  wp_stp64_cl m1 hm1 hcl hcl1
  wp_step
  wp_stp64_cl m2 hm2 hcl1 hcl2
  iterate 10 wp_step
  wp_stp64_cl m3 hm3 hcl2 hcl3
  wp_step
  wp_stp64_cl m4 hm4 hcl3 hcl4
  iterate 4 wp_step
  have hperm := hm4.trans (hm3.trans (hm2.trans hm1))
  have hrw := rwBytes_congr (fun a => congrFun hperm a)
  apply SepWP.done (by simp [arm64_norm]) (by simp [arm64_norm, hrun])
  constructor
  · simp [arm64_norm, hperm, hrw, physPlusRw, MallocngProcPreserved,
      Cs25Preserved, hcl4]
    exact heapRwUpgrade_of_perm _ _ [] (fun a => congrFun hperm a)
  · unfold rawMetaSavedRegs
    rw [show (16 : Nat) = 8 * 2 by rfl, memRegion_cells _ 2 (by decide)]
    cells_unfold
    refine Entails.sepExists_right v16 ?_
    refine Entails.sepExists_right v8 ?_
    sep_entail

/-- Stable caller state across the pure metadata dispatch. -/
def rawMetaDispatchStable (s0 sf : State) : Prop :=
  sf.sp = s0.sp ∧ sf.readReg64 .x20 = s0.readReg64 .x20 ∧
    sf.readReg64 .x24 = s0.readReg64 .x24 ∧ Cs25Preserved s0 sf ∧
    MallocngProcPreserved s0 sf ∧ sf.brk = s0.brk ∧ sf.mem = s0.mem ∧
    sf.physMemAvail = s0.physMemAvail

theorem raw_meta_dispatch_resources (s0 sf : State) (h : rawMetaDispatchStable s0 sf) :
    physPlusRw sf = physPlusRw s0 ∧ HeapRwUpgrade s0.mem sf.mem [] := by
  rcases h with ⟨_, _, _, _, _, _, hm, hp⟩
  unfold physPlusRw
  rw [hm, hp]
  exact ⟨rfl, heapRwUpgrade_of_perm _ _ [] (fun _ => rfl)⟩

/-- The available-page branch derives the real alignment test from the
page's alignment and reaches the actual mprotect request. Incoming flags
and the register later used for the protection argument are unrestricted. -/
theorem raw_meta_dispatch_available [RlpRawPlaced] (s0 : State)
    (ctx pages ap : BitVec 64) (hnz : pages ≠ 0#64) (halign : 4096 ∣ ap.toNat)
    (hpc : s0.pc = rawPl25.base + 260#64) (hrun : s0.status = .Running)
    (hx1 : s0.readReg64 .x1 = ctx) (hx2 : s0.readReg64 .x2 = pages)
    (hx24 : s0.readReg64 .x24 = 4096#64) :
    SepWP (rawPC25.rebase rawPl25.base (fun _ => none)) (rawPl25.base + 548#64) s0
      ((ctx + 72#64) ↦₆₄ ap)
      (sepPost (fun sf => rawMetaDispatchStable s0 sf ∧ sf.readReg64 .x21 = ap)
        ((ctx + 72#64) ↦₆₄ ap)) := by
  have hn : (pages == 0#64) = false := beq_false_of_ne hnz
  have hmaskVal : ap &&& 4095#64 = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, BitVec.toNat_ofNat]
    change ap.toNat &&& (2^12 - 1) = 0
    rw [Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_eq_zero_of_dvd halign
  have hmask : (ap &&& 4095#64 == 0#64) = true := beq_iff_eq.mpr hmaskVal
  unfold rawMetaDispatchStable Cs25Preserved MallocngProcPreserved
  iterate 6 wp_step
  wp_done

/-- Zero available-page count and zero brk sentinel reach the real initial
brk query. No incoming X8 syscall-number premise is needed. -/
theorem raw_meta_dispatch_initial [RlpRawPlaced] (s0 : State) (ctx : BitVec 64)
    (hpc : s0.pc = rawPl25.base + 260#64) (hrun : s0.status = .Running)
    (hx1 : s0.readReg64 .x1 = ctx) (hx2 : s0.readReg64 .x2 = 0#64) :
    SepWP (rawPC25.rebase rawPl25.base (fun _ => none)) (rawPl25.base + 424#64) s0
      ((ctx + 920#64) ↦₆₄ 0#64)
      (sepPost (fun sf => rawMetaDispatchStable s0 sf ∧ sf.readReg64 .x1 = ctx)
        ((ctx + 920#64) ↦₆₄ 0#64)) := by
  unfold rawMetaDispatchStable Cs25Preserved MallocngProcPreserved
  iterate 5 wp_step
  wp_done

/-- The enabled nonzero brk sentinel computes the next actual page request
before the already-proved brk-growth prefix. -/
theorem raw_meta_dispatch_brk [RlpRawPlaced] (s0 : State) (ctx oldBrk : BitVec 64)
    (hnz : oldBrk ≠ 0#64) (henabled : oldBrk ≠ -1#64)
    (hpc : s0.pc = rawPl25.base + 260#64) (hrun : s0.status = .Running)
    (hx1 : s0.readReg64 .x1 = ctx) (hx2 : s0.readReg64 .x2 = 0#64)
    (hx24 : s0.readReg64 .x24 = 4096#64) :
    SepWP (rawPC25.rebase rawPl25.base (fun _ => none)) (rawPl25.base + 284#64) s0
      ((ctx + 920#64) ↦₆₄ oldBrk)
      (sepPost (fun sf => rawMetaDispatchStable s0 sf ∧ sf.readReg64 .x21 = oldBrk ∧
        sf.readReg64 .x22 = oldBrk + 4096#64)
        ((ctx + 920#64) ↦₆₄ oldBrk)) := by
  have hz : (oldBrk == 0#64) = false := beq_false_of_ne hnz
  have hm : (oldBrk + 1#64 == 0#64) = false := by
    apply beq_false_of_ne
    intro he
    apply henabled
    bv_arith
  unfold rawMetaDispatchStable Cs25Preserved MallocngProcPreserved
  iterate 6 wp_step
  wp_done

/-- A disabled brk sentinel takes the real mmap-reserve setup and supplies
its context and two-page multiplier registers from instructions. -/
theorem raw_meta_dispatch_reserve [RlpRawPlaced] (s0 : State) (ctx : BitVec 64)
    (hpc : s0.pc = rawPl25.base + 260#64) (hrun : s0.status = .Running)
    (hx1 : s0.readReg64 .x1 = ctx) (hx2 : s0.readReg64 .x2 = 0#64)
    (hctx : s0.readReg64 .x20 + lo12Of (rawPl25.ρ "__malloc_context") = ctx) :
    SepWP (rawPC25.rebase rawPl25.base (fun _ => none)) (rawPl25.base + 332#64) s0
      ((ctx + 920#64) ↦₆₄ (-1#64))
      (sepPost (fun sf => rawMetaDispatchStable s0 sf ∧ sf.readReg64 .x23 = ctx ∧
        sf.readReg64 .x22 = 2#64)
        ((ctx + 920#64) ↦₆₄ (-1#64))) := by
  have hf324 := raw_meta_add_324_fetch rawPl25.base (fun _ => none)
  unfold rawMetaDispatchStable Cs25Preserved MallocngProcPreserved
  iterate 6 wp_step
  wp_done

end CaseStudies.AlloyRlp.Proofs.Raw
