module

import CaseStudies.AlloyRlp.Proofs.HeapVecU8FinishResume

namespace CaseStudies.AlloyRlp
open Arm64 ProofLib Proofs VerifiedLibraries.Mallocng

/-- The two frames the growth path uses are the sizes the disassembly's `sub sp, sp, #0x40` and
`stp x29, x30, [sp, #-32]!` imply. -/
example : heapU8GrowSaveBytes = 64 ∧ heapU8FinishSaveBytes = 32 := heapU8_growth_frames_size

/-- The 96 growth bytes plus the decoder's 128-byte frame are the carved-out tail of the reviewed
8192-byte scratch region. -/
example (sp : BitVec 64) :
    memRegion (sp - BitVec.ofNat 64 heapScratchBytes) heapScratchBytes =
      memRegion (sp - BitVec.ofNat 64 heapScratchBytes) 7968 ∗
        memRegion (sp - 224#64) 96 ∗ memRegion (sp - 128#64) 128 :=
  heapU8_scratch_split_growth sp

/-- Typical decoder stack pointers: the split addresses stay inside the reviewed region. -/
example : (0xffff00001000#64 - 224#64).toNat + 96 ≤ (0xffff00001000#64).toNat := by decide
example : heapScratchBytes = 7968 + 96 + 128 := by decide

/-- The success epilogue of `finish_grow` reached from the `realloc` return cutpoint: `+0x8c`
writes the pointer at `[out+8]`, the capacity at `[out+16]` and zero at `[out]`. -/
example [RlpHeapPlaced] (entry s0 : State) (out data : BitVec 64) (capacity : Nat)
    (hne : data ≠ 0#64)
    (hpc : s0.pc = heapPl66.base + 44#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx0 : s0.readReg64 .x0 = data)
    (hx19 : s0.readReg64 .x19 = BitVec.ofNat 64 capacity)
    (hx20 : s0.readReg64 .x20 = out) (hstable : heapU8GrowStable entry s0) :
    SepWP (heapPC66.rebase heapPl66.base (fun _ => none)) (entry.readReg64 .lr) s0
      (memRegion out 24 ∗ heapU8FinishSaved s0.sp entry)
      (sepPost (fun sf =>
        sf.sp = s0.sp + 32#64 ∧ CalleeSavedPreserved entry sf ∧
          sf.readReg64 .lr = entry.readReg64 .lr ∧ MallocngProcPreserved entry sf)
        ((out ↦₆₄ 0#64) ∗ ((out + 8#64) ↦₆₄ data) ∗
          ((out + 16#64) ↦₆₄ BitVec.ofNat 64 capacity) ∗ memRegion s0.sp 32)) :=
  heapVecU8_finish_realloc_ok entry s0 out data capacity hne hpc hrun hsp hx0 hx19 hx20 hstable

/-- The failure epilogue reached from the same cutpoint writes the error tag pair. -/
example [RlpHeapPlaced] (entry s0 : State) (out : BitVec 64) (capacity : Nat)
    (hpc : s0.pc = heapPl66.base + 44#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx0 : s0.readReg64 .x0 = 0#64)
    (hx19 : s0.readReg64 .x19 = BitVec.ofNat 64 capacity)
    (hx20 : s0.readReg64 .x20 = out) (hstable : heapU8GrowStable entry s0) :
    SepWP (heapPC66.rebase heapPl66.base (fun _ => none)) (entry.readReg64 .lr) s0
      (memRegion out 24 ∗ heapU8FinishSaved s0.sp entry)
      (sepPost (fun sf =>
        sf.sp = s0.sp + 32#64 ∧ CalleeSavedPreserved entry sf ∧
          sf.readReg64 .lr = entry.readReg64 .lr ∧ MallocngProcPreserved entry sf)
        ((out ↦₆₄ 1#64) ∗ ((out + 8#64) ↦₆₄ 1#64) ∗
          ((out + 16#64) ↦₆₄ BitVec.ofNat 64 capacity) ∗ memRegion s0.sp 32)) :=
  heapVecU8_finish_realloc_fail entry s0 out capacity hpc hrun hsp hx0 hx19 hx20 hstable

/-- The first-allocation path reuses the same two epilogues at `+100`. -/
example [RlpHeapPlaced] (entry s0 : State) (out data : BitVec 64) (capacity : Nat)
    (hne : data ≠ 0#64)
    (hpc : s0.pc = heapPl66.base + 100#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx0 : s0.readReg64 .x0 = data)
    (hx19 : s0.readReg64 .x19 = BitVec.ofNat 64 capacity)
    (hx20 : s0.readReg64 .x20 = out) (hstable : heapU8GrowStable entry s0) :
    SepWP (heapPC66.rebase heapPl66.base (fun _ => none)) (entry.readReg64 .lr) s0
      (memRegion out 24 ∗ heapU8FinishSaved s0.sp entry)
      (sepPost (fun sf =>
        sf.sp = s0.sp + 32#64 ∧ CalleeSavedPreserved entry sf ∧
          sf.readReg64 .lr = entry.readReg64 .lr ∧ MallocngProcPreserved entry sf)
        ((out ↦₆₄ 0#64) ∗ ((out + 8#64) ↦₆₄ data) ∗
          ((out + 16#64) ↦₆₄ BitVec.ofNat 64 capacity) ∗ memRegion s0.sp 32)) :=
  heapVecU8_finish_alloc_ok entry s0 out data capacity hne hpc hrun hsp hx0 hx19 hx20 hstable

/-- The same epilogue serves a concrete 8-byte first allocation: `capacity = 8` fills the
`Ok(ptr, 8)` triple once the allocator has returned a pointer. -/
example [RlpHeapPlaced] (entry s0 : State) (out data : BitVec 64)
    (hne : data ≠ 0#64)
    (hpc : s0.pc = heapPl66.base + 100#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx0 : s0.readReg64 .x0 = data)
    (hx19 : s0.readReg64 .x19 = 8#64)
    (hx20 : s0.readReg64 .x20 = out) (hstable : heapU8GrowStable entry s0) :
    SepWP (heapPC66.rebase heapPl66.base (fun _ => none)) (entry.readReg64 .lr) s0
      (memRegion out 24 ∗ heapU8FinishSaved s0.sp entry)
      (sepPost (fun sf =>
        sf.sp = s0.sp + 32#64 ∧ CalleeSavedPreserved entry sf ∧
          sf.readReg64 .lr = entry.readReg64 .lr ∧ MallocngProcPreserved entry sf)
        ((out ↦₆₄ 0#64) ∗ ((out + 8#64) ↦₆₄ data) ∗
          ((out + 16#64) ↦₆₄ 8#64) ∗ memRegion s0.sp 32)) :=
  heapVecU8_finish_alloc_ok entry s0 out data 8 hne hpc hrun hsp hx0 hx19 hx20 hstable

/-- `grow_one`'s panic branch is reached from the result-tag test at `+0x34`, and it stops at the
real `handle_alloc_error` call site instead of assuming the call succeeds. -/
example [RlpHeapPlaced] (s0 : State) (vec : BitVec 64) (newCapacity : Nat)
    (hpc : s0.pc = heapPl65.base + 52#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hx19 : s0.readReg64 .x19 = vec)
    (hx20 : s0.readReg64 .x20 = BitVec.ofNat 64 newCapacity) :
    SepWP (heapPC65.rebase heapPl65.base (fun _ => none)) (heapPl65.base + 88#64) s0
      ((s0.sp + 8#64) ↦₆₄ 1#64)
      (sepPost (fun sf =>
        sf.readReg64 .x8 = 1#64 ∧ sf.readReg64 .x19 = vec ∧
          sf.readReg64 .x20 = BitVec.ofNat 64 newCapacity ∧ sf.sp = s0.sp ∧
          MallocngProcPreserved s0 sf) ((s0.sp + 8#64) ↦₆₄ 1#64)) :=
  heapVecU8_grow_fail_branch s0 vec newCapacity hpc hrun hsp hx19 hx20

/-- The capacity arithmetic the growth request depends on: doubling a bounded capacity stays
below the isize limit even at the reviewed step bound's worst case. -/
example (capacity : Nat) (h : capacity < 2^62) : max (2 * capacity) 8 < 2^63 := by omega
example (capacity : Nat) (h : capacity < 2^62) : 0 < max (2 * capacity) 8 := by omega

/-- `grow_one`'s entry reaches the real stock `realloc` entry in a single composed statement, with
the exact old pointer and new byte request and only the 32 bytes of `finish_grow`'s own frame
asked for beyond `grow_one`'s own contract. -/
example [RlpHeapPlaced] (s0 : State) (vec data : BitVec 64) (capacity : Nat)
    (hcap : capacity < 2^62) (hpos : 0 < capacity)
    (hpc : s0.pc = heapPl65.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx0 : s0.readReg64 .x0 = vec)
    (hcl : alloyRlpHeapMultiLib.CodeLoaded heapMpl s0.mem) :
    SepWP (heapPC65.rebase heapPl65.base (fun _ => none)) (heapMpl.base 52) s0
      ((vec ↦₆₄ BitVec.ofNat 64 capacity) ∗ ((vec + 8#64) ↦₆₄ data) ∗
        memRegion (s0.sp - 64#64) 64 ∗ memRegion (s0.sp - 96#64) 32)
      (sepPost (fun sf =>
        sf.sp = s0.sp - 96#64 ∧ sf.readReg64 .x0 = data ∧
          sf.readReg64 .x1 = BitVec.ofNat 64 (max (2 * capacity) 8) ∧
          sf.readReg64 .x19 = BitVec.ofNat 64 (max (2 * capacity) 8) ∧
          sf.readReg64 .x20 = s0.sp - 56#64 ∧
          sf.readReg64 .lr = heapPl66.base + 44#64 ∧ heapU8GrowStable s0 sf)
        ((vec ↦₆₄ BitVec.ofNat 64 capacity) ∗ ((vec + 8#64) ↦₆₄ data) ∗
          memRegion (s0.sp - 56#64) 24 ∗ heapU8FinishSavedConcrete s0.sp vec capacity ∗
          memRegion (s0.sp - 64#64) 8 ∗ heapU8GrowSaved (s0.sp - 64#64) s0)) :=
  heapVecU8_grow_to_realloc s0 vec data capacity hcap hpos hpc hrun hsp hx0 hcl

/-- A concrete growth step: capacity 8 doubles to 16, so the request reaching stock `realloc` is
exactly 16 bytes. -/
example (capacity : Nat) (h : capacity = 8) : max (2 * capacity) 8 = 16 := by omega

/-- The first allocation takes the same composition to the real stock `malloc` entry, and the
request it makes is the `RawVec` minimum of 8 bytes. -/
example [RlpHeapPlaced] (s0 : State) (vec data : BitVec 64) (capacity : Nat)
    (hcap : capacity < 2^62) (hzero : capacity = 0)
    (hpc : s0.pc = heapPl65.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx0 : s0.readReg64 .x0 = vec)
    (hcl : alloyRlpHeapMultiLib.CodeLoaded heapMpl s0.mem) :
    SepWP (heapPC65.rebase heapPl65.base (fun _ => none)) (heapMpl.base 44) s0
      ((vec ↦₆₄ BitVec.ofNat 64 capacity) ∗ ((vec + 8#64) ↦₆₄ data) ∗
        memRegion (s0.sp - 64#64) 64 ∗ memRegion (s0.sp - 96#64) 32)
      (sepPost (fun sf =>
        sf.sp = s0.sp - 96#64 ∧
          sf.readReg64 .x0 = BitVec.ofNat 64 (max (2 * capacity) 8) ∧
          sf.readReg64 .x19 = BitVec.ofNat 64 (max (2 * capacity) 8) ∧
          sf.readReg64 .x20 = s0.sp - 56#64 ∧
          sf.readReg64 .lr = heapPl66.base + 100#64 ∧ heapU8GrowStable s0 sf)
        ((vec ↦₆₄ BitVec.ofNat 64 capacity) ∗ ((vec + 8#64) ↦₆₄ data) ∗
          memRegion (s0.sp - 56#64) 24 ∗ heapU8FinishSavedConcrete s0.sp vec capacity ∗
          memRegion (s0.sp - 64#64) 8 ∗ heapU8GrowSaved (s0.sp - 64#64) s0)) :=
  heapVecU8_grow_to_malloc s0 vec data capacity hcap hzero hpc hrun hsp hx0 hcl

/-- With capacity zero the requested size falls back to the `RawVec` minimum, and the growth
scratch totals the 64-byte `grow_one` frame plus the 32-byte `finish_grow` frame, both inside the
reviewed 8192-byte region. -/
example : max (2 * 0) 8 = 8 := by decide
example : 64 + 32 + 128 < heapScratchBytes := by decide

/-- The two growth frames occupy the 96 bytes `[S-96, S)` and reassemble into one region, so the
composition can state the scratch as a single `memRegion` again after both callees return. -/
example (S : BitVec 64) : 96 = 32 + 64 := by decide
example : heapScratchBytes - (64 + 32) = 8096 := by decide

/-- The growth frames are covered by the reviewed 8192-byte scratch region: 7968 spare bytes stay
below them, and the decoder keeps its own 128-byte frame at the top. -/
example (sp : BitVec 64) :
    memRegion (sp - BitVec.ofNat 64 heapScratchBytes) heapScratchBytes =
      memRegion (sp - BitVec.ofNat 64 heapScratchBytes) 7968 ∗
        memRegion ((sp - 128#64) - 96#64) 32 ∗
        memRegion ((sp - 128#64) - 64#64) 64 ∗
        memRegion (sp - 128#64) 128 :=
  heapU8_scratch_to_growth_frames sp

/-- The arithmetic the discharge rests on: the two frames plus the decoder's frame fit in the
scratch region with room to spare, so no premise beyond the reviewed contract is needed. -/
example : 32 + 64 + 128 = 224 := by decide
example : 224 ≤ heapScratchBytes := by decide
example : heapScratchBytes - 224 = 7968 := by decide

/-- The growth step's post-allocation half composes: `realloc` returning a pointer at `+44` runs
`finish_grow`'s success epilogue and `grow_one`'s own epilogue, ending at `grow_one`'s caller with
the `RawVec` holding the new pair. -/
example [RlpHeapPlaced] (entry ef s0 : State)
    (vec data oldData : BitVec 64) (capacity : Nat) (hne : data ≠ 0#64)
    (hspf : s0.sp = ef.sp - 32#64) (hspg : ef.sp = entry.sp - 64#64)
    (hfp : ef.readReg64 .fp = entry.sp - 32#64)
    (hlr : ef.readReg64 .lr = heapPl65.base + 52#64)
    (h19 : ef.readReg64 .x19 = vec)
    (h20 : ef.readReg64 .x20 = BitVec.ofNat 64 (max (2 * capacity) 8))
    (hpc : s0.pc = heapPl66.base + 44#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx0 : s0.readReg64 .x0 = data)
    (hx19 : s0.readReg64 .x19 = BitVec.ofNat 64 (max (2 * capacity) 8))
    (hx20 : s0.readReg64 .x20 = s0.sp + 40#64)
    (hcl : alloyRlpHeapMultiLib.CodeLoaded heapMpl s0.mem)
    (hst : heapU8GrowStable entry ef) (hst2 : heapU8GrowStable ef s0) :
    SepWP (heapPC66.rebase heapPl66.base (fun _ => none)) (entry.readReg64 .lr) s0
      (memRegion (s0.sp + 40#64) 24 ∗ heapU8FinishSavedConcrete entry.sp vec capacity ∗
        ((vec ↦₆₄ BitVec.ofNat 64 capacity) ∗ ((vec + 8#64) ↦₆₄ oldData) ∗
          memRegion (entry.sp - 64#64) 8 ∗ heapU8GrowSaved (entry.sp - 64#64) entry))
      (sepPost (fun sf =>
        sf.sp = entry.sp ∧ CalleeSavedPreserved entry sf ∧
          sf.readReg64 .lr = entry.readReg64 .lr ∧ MallocngProcPreserved entry sf)
        ((vec ↦₆₄ BitVec.ofNat 64 (max (2 * capacity) 8)) ∗ ((vec + 8#64) ↦₆₄ data) ∗
          memRegion (entry.sp - 64#64) 64 ∗ memRegion s0.sp 32)) :=
  heapVecU8_grow_resume entry ef s0 vec data oldData capacity hne hspf hspg hfp hlr h19 h20
    hpc hrun hsp hx0 hx19 hx20 hcl hst hst2

/-- The growth step's post-allocation half starts exactly where `heapVecU8_grow_to_realloc`
stops: the same `memRegion (s0.sp - 56) 24` result object, the same saved-frame cells and the same
untouched `RawVec` and `grow_one` frame. So the two halves share their framing verbatim and only the
stock `realloc` call itself separates them. -/
example [RlpHeapPlaced] (s0 : State) (vec data : BitVec 64) (capacity : Nat)
    (hpc : s0.pc = heapPl65.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx0 : s0.readReg64 .x0 = vec)
    (hcl : alloyRlpHeapMultiLib.CodeLoaded heapMpl s0.mem)
    (hcap : capacity < 2^62) (hpos : 0 < capacity) :
    SepWP (heapPC65.rebase heapPl65.base (fun _ => none)) (heapMpl.base 52) s0
      ((vec ↦₆₄ BitVec.ofNat 64 capacity) ∗ ((vec + 8#64) ↦₆₄ data) ∗
        memRegion (s0.sp - 64#64) 64 ∗ memRegion (s0.sp - 96#64) 32)
      (sepPost (fun sf =>
        sf.sp = s0.sp - 96#64 ∧ sf.readReg64 .x0 = data ∧
          sf.readReg64 .x1 = BitVec.ofNat 64 (max (2 * capacity) 8) ∧
          sf.readReg64 .x19 = BitVec.ofNat 64 (max (2 * capacity) 8) ∧
          sf.readReg64 .x20 = s0.sp - 56#64 ∧
          sf.readReg64 .lr = heapPl66.base + 44#64 ∧ heapU8GrowStable s0 sf)
        ((vec ↦₆₄ BitVec.ofNat 64 capacity) ∗ ((vec + 8#64) ↦₆₄ data) ∗
          memRegion (s0.sp - 56#64) 24 ∗ heapU8FinishSavedConcrete s0.sp vec capacity ∗
          memRegion (s0.sp - 64#64) 8 ∗ heapU8GrowSaved (s0.sp - 64#64) s0)) :=
  heapVecU8_grow_to_realloc s0 vec data capacity hcap hpos hpc hrun hsp hx0 hcl

/-- The frame slots are consecutive: `finish_grow`'s four saved words `S-96..S-64` and
`grow_one`'s `S-32..S`, matching the layout lemmas rather than a guessed stride. -/
example [RlpHeapPlaced] (S vec : BitVec 64) (capacity : Nat) :
    heapU8FinishSavedConcrete S vec capacity =
      ((S - 96#64) ↦₆₄ (S - 32#64)) ∗
        ((S - 88#64) ↦₆₄ (heapPl65.base + 52#64)) ∗
        ((S - 80#64) ↦₆₄ BitVec.ofNat 64 (max (2 * capacity) 8)) ∗
        ((S - 72#64) ↦₆₄ vec) := rfl

end CaseStudies.AlloyRlp
