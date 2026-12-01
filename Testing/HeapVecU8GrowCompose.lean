module

public import CaseStudies.AlloyRlp.Proofs.HeapVecU8GrowCompose

@[expose] public section
namespace CaseStudies.AlloyRlp.Testing
open Arm64 Arm64.Obj ProofLib CaseStudies.AlloyRlp.Proofs

/-! Contract checks for the decoder-to-stock-entry growth composition. -/

/-- The decoder's growth call reaches the real stock musl `realloc` entry with the exact old
pointer and new byte request, and no allocator hook or extra stack premise. -/
example [RlpHeapPlaced] (s0 : State) (cursor data p : BitVec 64)
    (capacity length remaining : Nat) (rest : List UInt8)
    (hcap : capacity < 2 ^ 62) (hpos : 0 < capacity)
    (hpc : s0.pc = heapPl12.base + 340#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hcl : alloyRlpHeapMultiLib.CodeLoaded heapMpl s0.mem) :
    SepWP (heapPC12.rebase heapPl12.base (fun _ => none)) (heapMpl.base 52) s0
      ((s0.sp ↦₆₄ BitVec.ofNat 64 capacity) ∗ ((s0.sp + 8#64) ↦₆₄ data) ∗
        memRegion (s0.sp - 96#64) 32 ∗ memRegion (s0.sp - 64#64) 64 ∗
        heapU8GrowResidue s0.sp cursor length remaining p rest)
      (sepPost (fun sf =>
        sf.sp = s0.sp - 96#64 ∧
          sf.readReg64 .x0 = data ∧
          sf.readReg64 .x1 = BitVec.ofNat 64 (max (2 * capacity) 8) ∧
          sf.readReg64 .x19 = BitVec.ofNat 64 (max (2 * capacity) 8) ∧
          sf.readReg64 .x20 = s0.sp - 56#64 ∧
          sf.readReg64 .lr = heapPl66.base + 44#64 ∧ heapU8GrowStable s0 sf)
        ((s0.sp ↦₆₄ BitVec.ofNat 64 capacity) ∗
            ((s0.sp + 8#64) ↦₆₄ data ∗
              memRegion (s0.sp - 56#64) 24 ∗
                heapU8FinishSavedConcrete s0.sp s0.sp capacity ∗
                  memRegion (s0.sp - 64#64) 8 ∗ heapU8GrowSaved (s0.sp - 64#64)
                    (((s0.writeReg64 .x0 s0.sp).writeReg64 .lr
                      (heapPl12.base + 348#64)).setPC heapPl65.base)) ∗
          heapU8GrowResidue s0.sp cursor length remaining p rest)) :=
  heapVecU8_growCall_to_realloc s0 cursor data p capacity length remaining rest
    hcap hpos hpc hrun hsp hcl

/-- `grow_one`'s `RawVec` really is the decoder frame's own first two words, so the growth call
does not need a separate allocation carrier. -/
example (sp cursor data : BitVec 64) (capacity length remaining : Nat) :
    heapU8LoopLocals sp cursor data capacity length remaining ⊢
      (sp ↦₆₄ BitVec.ofNat 64 capacity) ∗ ((sp + 8#64) ↦₆₄ data) ∗
        (((sp + 16#64) ↦₆₄ BitVec.ofNat 64 length) ∗ ((sp + 24#64) ↦₆₄ cursor) ∗
          ((sp + 32#64) ↦₆₄ BitVec.ofNat 64 remaining)) :=
  heapU8LoopLocals_rawVec sp cursor data capacity length remaining

/-- The call setup writes only `x0` and `lr`, so growth stability about the setup state is
stability about the decoder state that issued the call. -/
example (s0 sf : State) (entry pc arg : BitVec 64) :
    heapU8GrowStable (((s0.writeReg64 .x0 arg).writeReg64 .lr entry).setPC pc) sf →
      heapU8GrowStable s0 sf :=
  heapU8GrowStable_of_callSetup s0 sf entry pc arg

end CaseStudies.AlloyRlp.Testing
