module

public import CaseStudies.AlloyRlp.Proofs.DecodeAppendGrow

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

def appendFinishSaved (sp : BitVec 64) (entry : State) : SepProp :=
  (sp ↦₆₄ entry.readReg64 .fp) ∗ ((sp + 8#64) ↦₆₄ entry.readReg64 .lr) ∗
    ((sp + 16#64) ↦₆₄ entry.readReg64 .x21) ∗ memRegion (sp + 24#64) 8 ∗
    ((sp + 32#64) ↦₆₄ entry.readReg64 .x20) ∗
    ((sp + 40#64) ↦₆₄ entry.readReg64 .x19)

def appendFinishStable (s0 sf : State) : Prop :=
  sf.readReg64 .x22 = s0.readReg64 .x22 ∧ sf.readReg64 .x23 = s0.readReg64 .x23 ∧
    sf.readReg64 .x24 = s0.readReg64 .x24 ∧ sf.readReg64 .x25 = s0.readReg64 .x25 ∧
    sf.readReg64 .x26 = s0.readReg64 .x26 ∧ sf.readReg64 .x27 = s0.readReg64 .x27 ∧
    sf.readReg64 .x28 = s0.readReg64 .x28 ∧
    calleeSavedVRegs sf = calleeSavedVRegs s0 ∧ MallocngProcPreserved s0 sf

/-- Width-eight finish_grow reaches stock realloc directly: the 8-byte
alignment fits every actual nonempty growth request. The multiplication and
layout overflow checks execute and are discharged, rather than bypassed. -/
theorem append_finish_realloc_enter [RlpTierCHeapPlaced] (s0 : State)
    (out data : BitVec 64) (oldCapacity capacity : Nat)
    (hold : 0 < oldCapacity) (holdb : oldCapacity < 2^64)
    (hmin : 4 ≤ capacity) (hcap : capacity < 2^60)
    (hpc : s0.pc = tchPl8.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx0 : s0.readReg64 .x0 = out)
    (hx1 : s0.readReg64 .x1 = BitVec.ofNat 64 oldCapacity)
    (hx2 : s0.readReg64 .x2 = data) (hx3 : s0.readReg64 .x3 = BitVec.ofNat 64 capacity)
    (hx4 : s0.readReg64 .x4 = 8#64) (hx5 : s0.readReg64 .x5 = 8#64) :
    SepWP (tchPC8.rebase tchPl8.base (fun _ => none)) (tchMpl.base 30) s0
      (memRegion out 24 ∗ memRegion (s0.sp - 48#64) 48)
      (sepPost (fun sf =>
        sf.sp = s0.sp - 48#64 ∧ sf.readReg64 .fp = s0.sp - 48#64 ∧
        sf.readReg64 .lr = tchPl8.base + 176#64 ∧ sf.readReg64 .x0 = data ∧
        sf.readReg64 .x1 = BitVec.ofNat 64 (8 * capacity) ∧
        sf.readReg64 .x19 = out ∧ sf.readReg64 .x20 = BitVec.ofNat 64 (8 * capacity) ∧
        sf.readReg64 .x21 = 8#64 ∧ appendFinishStable s0 sf)
        (memRegion out 24 ∗ appendFinishSaved (s0.sp - 48#64) s0)) := by
  have hnonzero : BitVec.ofNat 64 oldCapacity ≠ 0#64 := by bv_arith
  have hhigh : BitVec.truncate 64
      ((8#128 * BitVec.zeroExtend 128 (BitVec.ofNat 64 capacity)) >>> 64) = 0#64 := by bv_arith
  have hsize : 8#64 * BitVec.ofNat 64 capacity = BitVec.ofNat 64 (8 * capacity) := by bv_arith
  have hvalid : (9223372036854775800#64).ult (BitVec.ofNat 64 (8 * capacity)) = false := by bv_arith
  have halign : (8#64).ule (BitVec.ofNat 64 (8 * capacity)) = true := by bv_arith
  have hcall : tchPl8.base + 172#64 + (tchPl8.ρ "realloc" - tchPl8.base - 172#64) =
      tchMpl.base 30 := by
    have hl : lookupBlockSym "realloc" alloyRlpTierCHeapMultiLib.blocks = some (30, 0) := by decide
    have ha : tchPl8.ρ "realloc" = tchMpl.base 30 := by
      simp [tchPl8, MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, hl]
    rw [ha]; bv_arith
  simp only [Reg.x0, Reg.x1, Reg.x2, Reg.x3, Reg.x4, Reg.x5] at hx0 hx1 hx2 hx3 hx4 hx5
  wp_steps
  repeat' (wp_step; wp_steps)
  unfold appendFinishSaved appendFinishStable MallocngProcPreserved
  wp_done

/-- First-allocation growth executes the pinned compiler marker before malloc. -/
theorem append_finish_alloc_enter [RlpTierCHeapPlaced] (s0 : State)
    (out data : BitVec 64) (capacity : Nat)
    (hmin : 4 ≤ capacity) (hcap : capacity < 2^60)
    (hpc : s0.pc = tchPl8.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx0 : s0.readReg64 .x0 = out)
    (hx1 : s0.readReg64 .x1 = 0#64)
    (hx2 : s0.readReg64 .x2 = data) (hx3 : s0.readReg64 .x3 = BitVec.ofNat 64 capacity)
    (hx4 : s0.readReg64 .x4 = 8#64) (hx5 : s0.readReg64 .x5 = 8#64) :
    SepWP (tchPC8.rebase tchPl8.base (fun _ => none)) (tchMpl.base 40) s0
      (memRegion out 24 ∗ memRegion (s0.sp - 48#64) 48)
      (sepPost (fun sf =>
        sf.sp = s0.sp - 48#64 ∧ sf.readReg64 .fp = s0.sp - 48#64 ∧
        sf.readReg64 .lr = tchPl8.base + 120#64 ∧ sf.readReg64 .x0 = out ∧
        sf.readReg64 .x1 = 0#64 ∧
        sf.readReg64 .x19 = out ∧ sf.readReg64 .x20 = BitVec.ofNat 64 (8 * capacity) ∧
        sf.readReg64 .x21 = 8#64 ∧ appendFinishStable s0 sf)
        (memRegion out 24 ∗ appendFinishSaved (s0.sp - 48#64) s0)) := by
  have hrequest : BitVec.ofNat 64 (8 * capacity) ≠ 0#64 := by bv_arith
  have hhigh : BitVec.truncate 64
      ((8#128 * BitVec.zeroExtend 128 (BitVec.ofNat 64 capacity)) >>> 64) = 0#64 := by bv_arith
  have hsize : 8#64 * BitVec.ofNat 64 capacity = BitVec.ofNat 64 (8 * capacity) := by bv_arith
  have hvalid : (9223372036854775800#64).ult (BitVec.ofNat 64 (8 * capacity)) = false := by bv_arith
  have halign : (8#64).ule (BitVec.ofNat 64 (8 * capacity)) = true := by bv_arith
  have hcall : tchPl8.base + 116#64 + (tchPl8.ρ "__rustc::__rust_no_alloc_shim_is_unstable_v2" - tchPl8.base - 116#64) =
      tchMpl.base 40 := by
    have hl : lookupBlockSym "__rustc::__rust_no_alloc_shim_is_unstable_v2" alloyRlpTierCHeapMultiLib.blocks = some (40, 0) := by decide
    have ha : tchPl8.ρ "__rustc::__rust_no_alloc_shim_is_unstable_v2" = tchMpl.base 40 := by
      simp [tchPl8, MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, hl]
    rw [ha]; bv_arith
  simp only [Reg.x0, Reg.x1, Reg.x2, Reg.x3, Reg.x4, Reg.x5] at hx0 hx1 hx2 hx3 hx4 hx5
  wp_steps
  repeat' (wp_step; wp_steps)
  unfold appendFinishSaved appendFinishStable MallocngProcPreserved
  wp_done

/-- Execute finish_grow's common success tail, restoring all saved words and
returning the byte request alongside the new data pointer. -/
theorem append_finish_return [RlpTierCHeapPlaced] (entry s0 : State)
    (out data : BitVec 64) (request : Nat)
    (hpc : s0.pc = tchPl8.base + 204#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx0 : s0.readReg64 .x0 = data)
    (hx19 : s0.readReg64 .x19 = out)
    (hx20 : s0.readReg64 .x20 = BitVec.ofNat 64 request)
    (hstable : appendFinishStable entry s0) :
    SepWP (tchPC8.rebase tchPl8.base (fun _ => none)) (entry.readReg64 .lr) s0
      (memRegion out 24 ∗ appendFinishSaved s0.sp entry)
      (sepPost (fun sf =>
        sf.sp = s0.sp + 48#64 ∧ CalleeSavedPreserved entry sf ∧
        sf.readReg64 .lr = entry.readReg64 .lr ∧ MallocngProcPreserved entry sf)
        ((out ↦₆₄ 0#64) ∗ ((out + 8#64) ↦₆₄ data) ∗
          ((out + 16#64) ↦₆₄ BitVec.ofNat 64 request) ∗ memRegion s0.sp 48)) := by
  simp only [Reg.x0, Reg.x19, Reg.x20] at hx0 hx19 hx20
  rcases hstable with ⟨h22, h23, h24, h25, h26, h27, h28, hv, hproc⟩
  unfold MallocngProcPreserved at hproc
  rcases hproc with ⟨hfs, htrace, htp, hstart, horacle, hsym, hsignal⟩
  wp_conv_pre => rw [memRegion_split out 8 16 (by decide),
    memRegion_split (out + 8#64) 8 8 (by decide)]
  simp only [memRegion_eight, sepExists_sepConj_left, sepExists_sepConj_right]
  repeat' (apply SepWP.exists_elim; intro)
  unfold appendFinishSaved
  wp_steps
  unfold CalleeSavedPreserved MallocngProcPreserved
  rw [memRegion_split s0.sp 8 40 (by decide),
    memRegion_split (s0.sp + 8#64) 8 32 (by decide),
    memRegion_split (s0.sp + 8#64 + 8#64) 8 24 (by decide),
    memRegion_split (s0.sp + 8#64 + 8#64 + 8#64) 8 16 (by decide),
    memRegion_split (s0.sp + 8#64 + 8#64 + 8#64 + 8#64) 8 8 (by decide)]
  wp_done

open ProofLib.ProgramReflection ProofLib.GenPlacedFetches in
gen_block_fetches tch 40 alloyRlpTierCHeapMultiLib RlpTierCHeapPlaced 1 rebase rho sub [0 → 0]

theorem append_alloc_marker [RlpTierCHeapPlaced] (s0 : State)
    (hpc : s0.pc = tchPl40.base) (hrun : s0.status = .Running) :
    SepWP (tchPC40.rebase tchPl40.base (fun _ => none)) (s0.readReg64 .lr) s0 emp
      (sepPost (fun sf => sf = s0.setPC (s0.readReg64 .lr)) emp) := by
  wp_steps
  wp_done

/-- After the marker, the aligned u64 request takes the direct stock malloc
branch, rather than posix_memalign or the reallocation fallback. -/
theorem append_finish_alloc_request [RlpTierCHeapPlaced] (s0 : State) (request : Nat)
    (hmin : 8 ≤ request) (hb : request < 2^64)
    (hpc : s0.pc = tchPl8.base + 120#64) (hrun : s0.status = .Running)
    (hx20 : s0.readReg64 .x20 = BitVec.ofNat 64 request)
    (hx21 : s0.readReg64 .x21 = 8#64) :
    SepWP (tchPC8.rebase tchPl8.base (fun _ => none)) (tchMpl.base 22) s0 emp
      (sepPost (fun sf =>
        sf.readReg64 .x0 = BitVec.ofNat 64 request ∧
        sf.readReg64 .lr = tchPl8.base + 200#64 ∧ sf.sp = s0.sp ∧
        sf.readReg64 .fp = s0.readReg64 .fp ∧
        sf.readReg64 .x19 = s0.readReg64 .x19 ∧
        sf.readReg64 .x20 = s0.readReg64 .x20 ∧ sf.readReg64 .x21 = s0.readReg64 .x21 ∧
        appendFinishStable s0 sf) emp) := by
  have halign : (8#64).ule (BitVec.ofNat 64 request) = true := by bv_arith
  have hcall : tchPl8.base + 196#64 + (tchPl8.ρ "malloc" - tchPl8.base - 196#64) =
      tchMpl.base 22 := by
    have hl : lookupBlockSym "malloc" alloyRlpTierCHeapMultiLib.blocks = some (22, 0) := by decide
    have ha : tchPl8.ρ "malloc" = tchMpl.base 22 := by
      simp [tchPl8, MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, hl]
    rw [ha]; bv_arith
  simp only [Reg.x20, Reg.x21] at hx20 hx21
  unfold appendFinishStable MallocngProcPreserved
  wp_steps
  wp_done

end CaseStudies.AlloyRlp.Proofs
