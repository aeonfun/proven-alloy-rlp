module

public import CaseStudies.AlloyRlp.Proofs.TierCVecU64Growth
public import CaseStudies.AlloyRlp.Proofs.HeapVecU64Return

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib ProofLib.ProgramReflection ProofLib.GenPlacedFetches
open VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

gen_block_fetches nested 12 alloyRlpTierCHeapMultiLib RlpTierCHeapPlaced 49 rebase rho sub [0 → 192]

def tierCU64WrapperSaved (sp : BitVec 64) (entry : State) : SepProp :=
  ((sp + 64#64) ↦₆₄ entry.readReg64 .fp) ∗
    ((sp + 72#64) ↦₆₄ entry.readReg64 .lr) ∗
    ((sp + 80#64) ↦₆₄ entry.readReg64 .x21) ∗ memRegion (sp + 88#64) 8 ∗
    ((sp + 96#64) ↦₆₄ entry.readReg64 .x20) ∗
    ((sp + 104#64) ↦₆₄ entry.readReg64 .x19)

@[simp, arm64_norm, wp_norm] theorem tierCU64Wrapper_append_call [RlpTierCHeapPlaced] :
    nestedPl12.base + 56#64 +
      (nestedPl12.ρ "alloy_rlp::decode::decode_append::<u64>" -
        nestedPl12.base - 56#64) = nestedMpl.base 0 := by
  have hl : lookupBlockSym "alloy_rlp::decode::decode_append::<u64>"
      alloyRlpTierCHeapMultiLib.blocks = some (0, 0) := by decide
  have ha : nestedPl12.ρ "alloy_rlp::decode::decode_append::<u64>" = nestedMpl.base 0 := by
    simp [nestedPl12, MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, hl]
  rw [ha]
  bv_arith

/-- Actual Tier C Vec<u64> wrapper entry to its decode_append callee. The
wrapper initializes the empty typed RawVec and borrowed input cursor inside
its real 112-byte frame; it is not the Tier B inlined decoder. -/
theorem tierCVecU64_wrapper_enter [RlpTierCHeapPlaced] (s0 : State)
    (p out : BitVec 64) (n : Nat)
    (hpc : s0.pc = nestedPl12.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hx0 : s0.readReg64 .x0 = p) (hx1 : s0.readReg64 .x1 = BitVec.ofNat 64 n)
    (hx2 : s0.readReg64 .x2 = out) :
    SepWP (nestedPC12.rebase nestedPl12.base (fun _ => none)) (nestedMpl.base 0) s0
      (memRegion (s0.sp - 112#64) 112)
      (sepPost (fun sf =>
        sf.sp = s0.sp - 112#64 ∧ sf.readReg64 .fp = s0.sp - 48#64 ∧
        sf.readReg64 .lr = nestedPl12.base + 60#64 ∧
        sf.readReg64 .x0 = s0.sp - 72#64 ∧ sf.readReg64 .x1 = s0.sp - 112#64 ∧
        sf.readReg64 .x2 = s0.sp - 96#64 ∧ sf.readReg64 .x19 = out ∧
        sf.readReg64 .x20 = BitVec.ofNat 64 n ∧ heapU64FinishStable s0 sf)
        (((s0.sp - 112#64) ↦₆₄ p) ∗ ((s0.sp - 104#64) ↦₆₄ BitVec.ofNat 64 n) ∗
          ((s0.sp - 96#64) ↦₆₄ 0#64) ∗ ((s0.sp - 88#64) ↦₆₄ 8#64) ∗
          ((s0.sp - 80#64) ↦₆₄ 0#64) ∗ memRegion (s0.sp - 72#64) 24 ∗
          tierCU64WrapperSaved (s0.sp - 112#64) s0)) := by
  simp only [Reg.x0, Reg.x1, Reg.x2] at hx0 hx1 hx2
  wp_conv_pre =>
    rw [memRegion_split_sub s0.sp 112 8 104, memRegion_split_sub s0.sp 104 8 96,
      memRegion_split_sub s0.sp 96 8 88, memRegion_split_sub s0.sp 88 8 80,
      memRegion_split_sub s0.sp 80 8 72, memRegion_split_sub s0.sp 72 24 48,
      memRegion_split_sub s0.sp 48 8 40, memRegion_split_sub s0.sp 40 8 32,
      memRegion_split_sub s0.sp 32 8 24, memRegion_split_sub s0.sp 24 8 16,
      memRegion_split_sub s0.sp 16 8 8]
  simp only [memRegion_eight, sepExists_sepConj_left, sepExists_sepConj_right]
  repeat' (apply SepWP.exists_elim; intro)
  unfold tierCU64WrapperSaved heapU64FinishStable MallocngProcPreserved
  wp_steps
  wp_done

/-- The actual wrapper success continuation reads the returned Vec and
remaining input length, writes every HeapOut field, restores its full frame
and ABI and RETs. The append callee's behavior is a separate proof obligation. -/
theorem tierCVecU64_wrapper_return [RlpTierCHeapPlaced] (entry s0 : State)
    (p out data : BitVec 64) (capacity length total suffix : Nat) (payload : List UInt8)
    (hcap : capacity < 2^63) (hcount : suffix ≤ total)
    (hpc : s0.pc = nestedPl12.base + 60#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hx19 : s0.readReg64 .x19 = out) (hx20 : s0.readReg64 .x20 = BitVec.ofNat 64 total)
    (hfp : s0.readReg64 .fp = s0.sp + 64#64)
    (hstable : heapU64FinishStable entry s0) :
    SepWP (nestedPC12.rebase nestedPl12.base (fun _ => none)) (entry.readReg64 .lr) s0
      ((s0.sp ↦₆₄ p) ∗ ((s0.sp + 8#64) ↦₆₄ BitVec.ofNat 64 suffix) ∗
        ((s0.sp + 16#64) ↦₆₄ BitVec.ofNat 64 capacity) ∗ ((s0.sp + 24#64) ↦₆₄ data) ∗
        ((s0.sp + 32#64) ↦₆₄ BitVec.ofNat 64 length) ∗ ((s0.sp + 40#64) ↦₆₄ (-1#64)) ∗
        memRegion (s0.sp + 48#64) 16 ∗ tierCU64WrapperSaved s0.sp entry ∗ memRegion out 40)
      (sepPost (fun sf =>
        sf.readReg64 .x0 = 0#64 ∧ sf.sp = s0.sp + 112#64 ∧
        CalleeSavedPreserved entry sf ∧ MallocngProcPreserved s0 sf)
        (memRegion s0.sp 112 ∗ pointsToBytes out ((heapRecord data.toNat capacity
          ⟨payload, length, total - suffix, 0⟩).map UInt8.toBitVec))) := by
  have hsentinel : BitVec.ofNat 64 capacity + 1#64 ≠ 0#64 := by bv_arith
  have hconsumed : BitVec.ofNat 64 total - BitVec.ofNat 64 suffix =
      BitVec.ofNat 64 (total - suffix) := by bv_arith
  simp only [Reg.x19, Reg.x20, Reg.fp] at hx19 hx20 hfp
  rcases hstable with ⟨h22, h23, h24, h25, h26, h27, h28, hv, hproc⟩
  unfold MallocngProcPreserved at hproc
  rcases hproc with ⟨hfs, htrace, htp, hstart, horacle, hsym, hsignal⟩
  wp_conv_pre =>
    rw [memRegion_split out 8 32 (by decide), memRegion_split (out + 8#64) 8 24 (by decide),
      memRegion_split (out + 8#64 + 8#64) 8 16 (by decide),
      memRegion_split (out + 8#64 + 8#64 + 8#64) 8 8 (by decide)]
  simp only [memRegion_eight, sepExists_sepConj_left, sepExists_sepConj_right]
  repeat' (apply SepWP.exists_elim; intro)
  unfold tierCU64WrapperSaved
  wp_steps
  rw [heap_record_success,
    memRegion_split s0.sp 8 104 (by decide),
    memRegion_split (s0.sp + 8#64) 8 96 (by decide),
    memRegion_split (s0.sp + 8#64 + 8#64) 8 88 (by decide),
    memRegion_split (s0.sp + 8#64 + 8#64 + 8#64) 8 80 (by decide),
    memRegion_split (s0.sp + 8#64 + 8#64 + 8#64 + 8#64) 8 72 (by decide),
    memRegion_split (s0.sp + 8#64 + 8#64 + 8#64 + 8#64 + 8#64) 8 64 (by decide)]
  unfold CalleeSavedPreserved MallocngProcPreserved
  wp_done

end CaseStudies.AlloyRlp.Proofs
