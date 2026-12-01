module

public import CaseStudies.AlloyRlp.Proofs.NestedChildItem
public import CaseStudies.AlloyRlp.Proofs.NestedByteGrow

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- A canonical item when the current vector is full. Decode the item and
advance the bounded list cursor, but do not write past capacity: execution
stops at the real grow_one call setup. This includes capacity=length=0,
the first-allocation case, and every repeated growth boundary. -/
theorem nestedChild_item_grow [RlpTierCHeapPlaced] (value : UInt8) (rest : List UInt8)
    (p data : BitVec 64) (capacity : Nat) (s0 : State)
    (hb : (heapU8Wire value ++ rest).length < 2^64)
    (hpc : s0.pc = nestedChildPl10.base + 400#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hx8 : s0.readReg64 .x8 = BitVec.ofNat 64 (heapU8Wire value ++ rest).length)
    (hx22 : s0.readReg64 .x22 = BitVec.ofNat 64 capacity) :
    SepWP (nestedChildPC10.rebase nestedChildPl10.base (fun _ => none)) (nestedChildPl10.base + 364#64) s0
      (heapU8LoopLocals s0.sp p data capacity capacity (heapU8Wire value ++ rest).length ∗
        pointsToBytesRO p ((heapU8Wire value ++ rest).map UInt8.toBitVec))
      (sepPost (fun sf =>
        sf.readReg64 .x8 = BitVec.ofNat 64 capacity ∧
        sf.readReg64 .x22 = BitVec.ofNat 64 capacity ∧
        sf.readReg64 .x20 = BitVec.ofNat 64 value.toNat ∧ nestedChildItemStable s0 sf)
        (heapU8LoopLocals s0.sp (p + BitVec.ofNat 64 (heapU8Wire value).length)
          data capacity capacity rest.length ∗
          pointsToBytesRO p ((heapU8Wire value ++ rest).map UInt8.toBitVec))) := by
  have hv : value.toBitVec.toNat = value.toNat := rfl
  have hvb : value.toNat < 256 := value.toBitVec.isLt
  simp only [Reg.x8, Reg.x22] at hx8 hx22
  unfold heapU8LoopLocals nestedChildItemStable MallocngProcPreserved
  by_cases hz : value.toNat = 0
  · simp only [heapU8Wire, hz, ↓reduceIte, List.cons_append, List.nil_append,
      List.length_cons, List.length_nil, List.map_cons]
    simp only [heapU8Wire, hz, ↓reduceIte, List.cons_append, List.nil_append,
      List.length_cons] at hx8
    have hcount : BitVec.ofNat 64 (rest.length + 1) - 1#64 =
        BitVec.ofNat 64 rest.length := by bv_arith
    simp only [pointsToBytesRO_cons]
    wp_steps 16
    wp_done
  · by_cases hs : value.toNat < 128
    · have hsign : (BitVec.signExtend 32 value.toBitVec).getLsbD 31 = false := by bv_bits
      have hnonzero : BitVec.zeroExtend 32 value.toBitVec ≠ 0#32 := by bv_arith
      have hbyte : BitVec.zeroExtend 64 (BitVec.signExtend 32 value.toBitVec) &&& 255#64 =
          BitVec.ofNat 64 value.toNat := by bv_bits
      simp only [heapU8Wire, hz, hs, ↓reduceIte, List.cons_append, List.nil_append,
        List.length_cons, List.length_nil, List.map_cons]
      simp only [heapU8Wire, hz, hs, ↓reduceIte, List.cons_append, List.nil_append,
        List.length_cons] at hx8
      have hcount : BitVec.ofNat 64 (rest.length + 1) - 1#64 =
          BitVec.ofNat 64 rest.length := by bv_arith
      simp only [pointsToBytesRO_cons]
      wp_steps 13
      wp_done
    · have hsign : (BitVec.signExtend 32 value.toBitVec).getLsbD 31 = true := by bv_bits
      have hbyte : BitVec.zeroExtend 64 (BitVec.signExtend 32 value.toBitVec) &&& 255#64 =
          BitVec.ofNat 64 value.toNat := by bv_bits
      simp only [heapU8Wire, hz, hs, ↓reduceIte, List.cons_append, List.nil_append,
        List.length_cons, List.length_nil, List.map_cons]
      simp only [heapU8Wire, hz, hs, ↓reduceIte, List.cons_append, List.nil_append,
        List.length_cons] at hx8
      have hcount : BitVec.ofNat 64 (rest.length + 1 + 1) - 2#64 =
          BitVec.ofNat 64 rest.length := by bv_arith
      have htwo : BitVec.ofNat 64 (rest.length + 1 + 1) ≠ 1#64 := by
        simp only [heapU8Wire, hz, hs, ↓reduceIte, List.length_append,
          List.length_cons, List.length_nil] at hb
        bv_arith
      simp only [pointsToBytesRO_cons]
      wp_steps 20
      wp_done

@[simp, arm64_norm, wp_norm] theorem nestedChildGrow_call [RlpTierCHeapPlaced] :
    nestedChildPl10.base + 368#64 +
      (nestedChildPl10.ρ "<alloc::raw_vec::RawVec<u8>>::grow_one" -
        nestedChildPl10.base - 368#64) = nestedBytePl41.base := by
  have hl : lookupBlockSym "<alloc::raw_vec::RawVec<u8>>::grow_one"
      alloyRlpTierCHeapMultiLib.blocks = some (41, 0) := by decide
  have ha : nestedChildPl10.ρ "<alloc::raw_vec::RawVec<u8>>::grow_one" = nestedBytePl41.base := by
    simp [nestedChildPl10, MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, hl, nestedBytePl41]
  rw [ha]
  bv_arith

/-- Exact two-instruction call setup: the RawVec object is the actual first
word of this decoder's frame, not a synthetic allocation carrier. -/
theorem nestedChild_grow_call [RlpTierCHeapPlaced] (s0 : State)
    (hpc : s0.pc = nestedChildPl10.base + 364#64) (hrun : s0.status = .Running) :
    SepWP (nestedChildPC10.rebase nestedChildPl10.base (fun _ => none)) nestedBytePl41.base s0 emp
      (sepPost (fun sf =>
        sf = ((s0.writeReg64 .x0 s0.sp).writeReg64 .lr
          (nestedChildPl10.base + 372#64)).setPC nestedBytePl41.base) emp) := by
  wp_steps
  wp_done

/-- After grow_one returns with the updated raw parts, the decoder restores
its original input/output argument registers and writes the pending item.
There is no second decode or accidental extra cursor advance at this boundary. -/
theorem nestedChild_grow_push [RlpTierCHeapPlaced] (s0 : State) (value : UInt8)
    (cursor data : BitVec 64) (capacity length remaining : Nat)
    (hb : remaining < 2^64)
    (hpc : s0.pc = nestedChildPl10.base + 372#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hx22 : s0.readReg64 .x22 = BitVec.ofNat 64 length)
    (hx20 : s0.readReg64 .x20 = BitVec.ofNat 64 value.toNat) :
    SepWP (nestedChildPC10.rebase nestedChildPl10.base (fun _ => none))
      (nestedChildPl10.base + (if remaining = 0 then 596#64 else 400#64)) s0
      (heapU8LoopLocals s0.sp cursor data capacity length remaining ∗
        memRegion (data + BitVec.ofNat 64 length) 1)
      (sepPost (fun sf =>
        sf.readReg64 .x8 = BitVec.ofNat 64 remaining ∧
        sf.readReg64 .x22 = BitVec.ofNat 64 (length + 1) ∧
        nestedChildItemStable (s0.writeReg64 .x0 (s0.readReg64 .x21)) sf)
        (heapU8LoopLocals s0.sp cursor data capacity (length + 1) remaining ∗
          pointsToBytes (data + BitVec.ofNat 64 length) [value.toBitVec])) := by
  have hinc : BitVec.ofNat 64 length + 1#64 = BitVec.ofNat 64 (length + 1) := by bv_arith
  have hv : value.toBitVec.toNat = value.toNat := rfl
  have hbv : value.toNat < 256 := value.toBitVec.isLt
  have hbyte : BitVec.ofNat 8 value.toNat = value.toBitVec := by bv_arith
  wp_conv_pre => rw [memRegion_one]
  simp only [sepExists_sepConj_right]
  apply SepWP.exists_elim
  intro oldByte
  by_cases hr : remaining = 0
  all_goals
    simp only [hr, ↓reduceIte]
    have hguard : (BitVec.ofNat 64 remaining == 0#64) = decide (remaining = 0) := by
      by_cases hz : remaining = 0
      · simp [hz]
      · have hne : BitVec.ofNat 64 remaining ≠ 0#64 := by bv_arith
        simp [hz, hne]
    simp only [hr, decide_true, decide_false] at hguard
    simp only [Reg.x22, Reg.x20] at hx22 hx20
    unfold heapU8LoopLocals nestedChildItemStable MallocngProcPreserved
    wp_steps 7
    wp_done

end CaseStudies.AlloyRlp.Proofs
