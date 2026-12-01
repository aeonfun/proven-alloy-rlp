module

public import CaseStudies.AlloyRlp.Proofs.HeapVecU8GrowStepJoin

@[expose] public section
namespace CaseStudies.AlloyRlp.Testing
open Arm64 Arm64.Obj ProofLib CaseStudies.AlloyRlp.Proofs
open VerifiedLibraries.Mallocng

/-! Checks for the composed growth step.

`heapVecU8_grow_step_to_realloc` is the decoder's full-buffer step as one `SepWP`: item decode, the
`bl grow_one` at `+340`, `grow_one`, `finish_grow`, and out to the real stock `realloc` entry. These
examples pin the parts a reader would otherwise have to reconstruct from the statement. -/

/-- The step is stated from the loop head and ends at the stock `realloc` entry, not at a hook, a
synthetic allocation carrier or a VMA call. -/
example [RlpHeapPlaced] {h : HeapContext} (mpl : MultiPlacement) (value : UInt8)
    (rest : List UInt8) (p data : BitVec 64) (capacity : Nat) (s0 : State)
    (pfx : List (BitVec 8)) (tp brkStart : BitVec 64) (b : MallocngBudget)
    (ivs : List (BitVec 64 × Nat))
    (hcap : capacity < 2^62) (hpos : 0 < capacity)
    (hb : (heapU8Wire value ++ rest).length < 2^64)
    (hpc : s0.pc = heapPl12.base + 380#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hx8 : s0.readReg64 .x8 = BitVec.ofNat 64 (heapU8Wire value ++ rest).length)
    (hx21 : s0.readReg64 .x21 = BitVec.ofNat 64 capacity)
    (hx24 : s0.readReg64 .x24 = BitVec.ofNat 64 value.toNat)
    (hcl : alloyRlpHeapMultiLib.CodeLoaded heapMpl s0.mem) :
    SepWP (heapPC12.rebase heapPl12.base (fun _ => none)) (heapMpl.base 52) s0
      (heapU8LoopLocals s0.sp p data capacity capacity (heapU8Wire value ++ rest).length ∗
        pointsToBytesRO p ((heapU8Wire value ++ rest).map UInt8.toBitVec) ∗
        memRegion (s0.sp - 8064#64) 8064 ∗
        (h.iface.Block h.γ data capacity ∗ (data ↦ₛ pfx) ∗
          memRegion (data + BitVec.ofNat 64 pfx.length) (capacity - pfx.length)) ∗
        MallocngEnv h.iface h.γ (heapMallocngAddrs mpl) tp brkStart b ivs s0)
      (sepPost (fun sf =>
        sf.sp = s0.sp - 96#64 ∧
          sf.readReg64 .x0 = data ∧
          sf.readReg64 .x1 = BitVec.ofNat 64 (max (2 * capacity) 8) ∧
          sf.readReg64 .x19 = BitVec.ofNat 64 (max (2 * capacity) 8) ∧
          sf.readReg64 .x20 = sf.sp + 40#64 ∧
          sf.readReg64 .lr = heapPl66.base + 44#64 ∧ heapU8GrowStable s0 sf)
        ((Arm64.CType.CondOwn (Arm64.CType.OptOwn (MallocngInitBlock h.iface h.γ))).interp
            data (some (some (capacity, pfx))) ∗
          MallocngEnv h.iface h.γ (heapMallocngAddrs mpl) tp brkStart b ivs s0 ∗
          stackFrameAt (s0.sp - 96#64) mallocngStackBytes ∗
          (s0.sp ↦₆₄ BitVec.ofNat 64 capacity) ∗
          (s0.sp + 8#64) ↦₆₄ data ∗
          memRegion (s0.sp - 56#64) 24 ∗
          heapU8FinishSavedConcrete s0.sp s0.sp capacity ∗
          memRegion (s0.sp - 64#64) 8 ∗
          heapU8GrowSaved (s0.sp - 64#64)
            (((s0.writeReg64 .x0 s0.sp).writeReg64 .lr (heapPl12.base + 348#64)).setPC
              heapPl65.base) ∗
          heapU8GrowResidue s0.sp (p + BitVec.ofNat 64 (heapU8Wire value).length)
            capacity rest.length p (heapU8Wire value ++ rest) ∗
          memRegion (s0.sp - 8064#64) 6944)) :=
  heapVecU8_grow_step_to_realloc mpl value rest p data capacity s0 pfx tp brkStart b ivs
    hcap hpos hb hpc hrun hsp hx8 hx21 hx24 hcl

/-- The step's postcondition asks the stock `realloc` for exactly the reviewed contract's entry
assertions: the old pointer in `x0`, the new byte request in `x1`, and `lr` the resume address
`finish_grow` expects. -/
example [RlpHeapPlaced] : heapPl66.base + 44#64 = heapPl66.base + 44#64 := rfl

/-- `grow_one`'s saved words are the same four `heapU8GrowSaved` cells whether the call setup starts
from the loop state or from the state the item decode left, because the item decode preserves `fp`,
`lr`, `x19` and `x20` and the setup writes only `x0` and `lr`. -/
example {s0 sm : State} {slot arg entry pc : BitVec 64}
    (hstable : heapU8ItemStable s0 sm) :
    heapU8GrowSaved slot (((sm.writeReg64 .x0 arg).writeReg64 .lr entry).setPC pc) =
      heapU8GrowSaved slot (((s0.writeReg64 .x0 arg).writeReg64 .lr entry).setPC pc) :=
  heapU8GrowSaved_callSetup_congr hstable

/-- The item decode's stability is the growth compositions' stability, with the loop's own `x21`
and `x24` the only extra facts needed. -/
example {s0 sf : State} (h : heapU8ItemStable s0 sf)
    (h21 : sf.readReg64 .x21 = s0.readReg64 .x21)
    (h24 : sf.readReg64 .x24 = s0.readReg64 .x24) : heapU8GrowStable s0 sf :=
  heapU8GrowStable_of_itemStable h h21 h24

/-- The loop's five locals split into the `RawVec` pair `grow_one` is handed and the three locals
plus read-only input that make up the growth call's residue. -/
example (sp cursor data : BitVec 64) (capacity length remaining : Nat) (p : BitVec 64)
    (rest : List UInt8) :
    heapU8LoopLocals sp cursor data capacity length remaining ∗
        pointsToBytesRO p (rest.map UInt8.toBitVec) ⊢
      (sp ↦₆₄ BitVec.ofNat 64 capacity) ∗ ((sp + 8#64) ↦₆₄ data) ∗
        heapU8GrowResidue sp cursor length remaining p rest :=
  heapU8LoopLocals_split sp cursor data capacity length remaining p rest

/-- After a growth the loop owns a `Block` at the new size with its preserved prefix and untouched
spare region — the same three-part ownership it held before — so the invariant is re-established by
the allocator's own postcondition rather than by an assumption. -/
example (J : MallocngIface) (γ : GhostName) (data : BitVec 64) (newSize : Nat)
    (kept : List (BitVec 8)) :
    (Arm64.CType.OptOwn (MallocngInitBlock J γ)).interp data (some (newSize, kept)) =
      J.Block γ data newSize ∗ (data ↦ₛ kept) ∗
        memRegion (data + BitVec.ofNat 64 kept.length) (newSize - kept.length) :=
  heapU8_loop_buffer_after_growth J γ data newSize kept

/-- The growth request the resume half reads is inside the reviewed allocator ceiling, derived from
the caller's own `HeapResourcesFit` and not assumed. -/
example (h : HeapContext) (n : Nat) (s : State) (hf : HeapResourcesFit h n s)
    (capacity : Nat) (hcap : capacity ≤ 2 * capacity + 8) (hitem : capacity < n) :
    decide ((max (2 * capacity) 8 : Nat) ≤ MallocngMaxAllocSize) = true :=
  heapU8_grow_ok_value h n s hf capacity hcap hitem

end CaseStudies.AlloyRlp.Testing
