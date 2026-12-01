module

public import CaseStudies.AlloyRlp.Proofs.HeapVecU8SuccessPost
public import CaseStudies.AlloyRlp.Proofs.HeapVecU8GrowCompose
public import CaseStudies.AlloyRlp.Proofs.HeapVecU8FreeToLibc

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

/-! ## The three allocator callee shapes, stated once

`HeapVecU8GrowCompose` names the `realloc` half of the growth call's gap as
`heapU8ReallocCallee`. The `malloc` half (the first allocation) and the `free` half of the
error-cleanup path had no such name, so the remaining obligation looked larger than it is.

This module states all three as the exact predicates the proved caller-side statements need, and
shows what each implies about the machine state. Every definition is a `Prop`: nothing here assumes
allocator behaviour, and no theorem in the package consumes these predicates as hypotheses. They
make the gap checkable and separate rather than implicit.

The significant new content is `heapU8Callee_trans`: the decoder can call the allocator more than
once (one `malloc` or `realloc` per growth, then a `free` during cleanup), and each proved
caller-side statement only fixes the register subset it reads. The conjunction of the three shapes
composes transitively, so a single entry contract can serve the whole decoder, including repeated
growth.

`heapVecU8_grow_fail_excluded` records why the non-null conclusions matter: `grow_one` branches to
`handle_alloc_error` on the error tag, so a callee that returned null would reach a panic the
reviewed contract forbids. -/

/-- The first-allocation half of the growth call: stock `malloc` returns a non-null pointer in
`x0`, restores `lr` and `sp`, and leaves the callee-saved registers and the non-allocator process
state as it found them. `heapVecU8_growCall_to_malloc` stops at that entry with
`x0 = max (2 * capacity) 8` as the request, so this is exactly the shape needed back. -/
def heapU8MallocCallee (s0 sf : State) : Prop :=
  sf.readReg64 .x0 ≠ 0#64 ∧
    sf.readReg64 .lr = s0.readReg64 .lr ∧ sf.sp = s0.sp ∧
    CalleeSavedPreserved s0 sf ∧ MallocngProcPreserved s0 sf

/-- The `free` half of the error-cleanup path: stock `free` returns no value (the decoder ignores
`x0`), restores `lr` and `sp`, and preserves the callee-saved registers and non-allocator process
state. `heapVecU8_free_request_cutpoint` and `heapAllocator_free_shim_state` reach the real
`__libc_free` entry this way; no non-null condition applies, which is why it is not the same
predicate as the allocating case. -/
def heapU8FreeCallee (s0 sf : State) : Prop :=
  sf.readReg64 .lr = s0.readReg64 .lr ∧ sf.sp = s0.sp ∧
    CalleeSavedPreserved s0 sf ∧ MallocngProcPreserved s0 sf

/-- `free` is the allocating shape minus the non-null conclusion: the decoder's cleanup path reads
no value, so requiring a non-null `x0` there would be an unfounded extra premise. -/
theorem heapU8FreeCallee_of_mallocCallee {s0 sf : State}
    (h : heapU8MallocCallee s0 sf) : heapU8FreeCallee s0 sf :=
  ⟨h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

/-- `realloc` and `malloc` differ only in which request the caller sets up; the returned state
shape is identical, so the two names share one statement set. -/
theorem heapU8MallocCallee_of_reallocCallee {s0 sf : State}
    (h : heapU8ReallocCallee s0 sf) : heapU8MallocCallee s0 sf := h

/-- The reflexivity each shape has at a state that has not moved: useful when a caller composes an
allocator call with an already-proved machine step and needs the shape at the identity state. -/
theorem heapU8FreeCallee_refl (s : State) : heapU8FreeCallee s s :=
  ⟨rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩

/-- The two shapes compose: a caller that makes an allocating call and then a `free` (the decoder's
growth-then-cleanup order) keeps `sp`, `lr`, the callee-saved registers and the process state
across both. Only the non-null conclusion of the first is dropped, which is what makes the
composition total rather than conditional on the second call succeeding. -/
theorem heapU8Callee_trans {s0 sm sf : State}
    (h1 : heapU8MallocCallee s0 sm) (h2 : heapU8FreeCallee sm sf) :
    heapU8FreeCallee s0 sf := by
  obtain ⟨h0m, hlrm, hspm, ⟨hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9, hc10, hc11, hc12⟩,
    hpm⟩ := h1
  obtain ⟨hlrf, hspf, ⟨hd1, hd2, hd3, hd4, hd5, hd6, hd7, hd8, hd9, hd10, hd11, hd12⟩,
    hpf⟩ := h2
  refine ⟨hlrf.trans hlrm, hspf.trans hspm,
    ⟨hd1.trans hc1, hd2.trans hc2, hd3.trans hc3, hd4.trans hc4, hd5.trans hc5,
      hd6.trans hc6, hd7.trans hc7, hd8.trans hc8, hd9.trans hc9, hd10.trans hc10,
      hd11.trans hc11, hd12.trans hc12⟩, ?_⟩
  unfold MallocngProcPreserved at *
  exact ⟨hpf.1.trans hpm.1, hpf.2.1.trans hpm.2.1, hpf.2.2.1.trans hpm.2.2.1,
    hpf.2.2.2.1.trans hpm.2.2.2.1, hpf.2.2.2.2.1.trans hpm.2.2.2.2.1,
    hpf.2.2.2.2.2.1.trans hpm.2.2.2.2.2.1, hpf.2.2.2.2.2.2.trans hpm.2.2.2.2.2.2⟩

/-- Two allocating calls (repeated growth) also compose, keeping the non-null conclusion of the
second, which is the one `grow_one` checks. -/
theorem heapU8MallocCallee_trans {s0 sm sf : State}
    (h1 : heapU8MallocCallee s0 sm) (h2 : heapU8MallocCallee sm sf) :
    heapU8MallocCallee s0 sf := by
  have hf := heapU8Callee_trans h1 (heapU8FreeCallee_of_mallocCallee h2)
  exact ⟨h2.1, hf.1, hf.2.1, hf.2.2.1, hf.2.2.2⟩

/-- **Why the non-null conclusions are not cosmetic.** `grow_one` reads `finish_grow`'s result tag
and branches to `handle_alloc_error` when it is the error tag; `heapVecU8_grow_fail_branch` proves
that branch reaches the panic call. `heapCallSpec` forbids panics, so an unrestricted proof needs
the allocating callee to have returned a pointer, which is exactly `heapU8MallocCallee`'s first
conjunct. -/
theorem heapVecU8_grow_fail_excluded {s0 sf : State} (h : heapU8MallocCallee s0 sf) :
    sf.readReg64 .x0 ≠ 0#64 ∧
      sf.readReg64 .x19 = s0.readReg64 .x19 ∧ sf.sp = s0.sp :=
  ⟨h.1, h.2.2.2.1.1, h.2.2.1⟩

/-- The shapes at the exact cutpoints the decoder's proved statements leave, stated so a future
entry contract can be checked against them directly: after `heapVecU8_grow_to_realloc`'s post the
allocator is entered with `x0` the old data pointer and `x1 = max (2 * capacity) 8`, and after
`heapVecU8_free_request_cutpoint` with `x0` the allocation pointer and `lr` the resume
address. -/
theorem heapVecU8_callee_entry_values (capacity : Nat) (hcap : capacity < 2^63) :
    BitVec.ofNat 64 (max (2 * capacity) 8) ≠ 0#64 := by
  have h := Nat.le_max_right (2 * capacity) 8
  have h2 : max (2 * capacity) 8 < 2^64 := by omega
  have hpos : 0 < max (2 * capacity) 8 := by omega
  intro hz
  have htoNat : (BitVec.ofNat 64 (max (2 * capacity) 8)).toNat = max (2 * capacity) 8 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h2]
  have hzero : (0#64 : BitVec 64).toNat = 0 := rfl
  rw [hz, hzero] at htoNat
  omega

end CaseStudies.AlloyRlp.Proofs
