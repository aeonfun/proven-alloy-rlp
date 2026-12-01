module

public import CaseStudies.AlloyRlp.Proofs.HeapVecU8GrowStep

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries VerifiedLibraries.Mallocng
open VerifiedLibraries.Mallocng.Proofs

/-! ## The stock allocator call, inside the growth step

`heapVecU8_growCall_to_realloc` runs the decoder and `grow_one`'s own code up to the real stock
`realloc` entry; `heapVecU8_grow_resume` runs the return path back through `finish_grow` and
`grow_one`'s `ret`. Between them sits one call whose body this development does not prove: the stock
`mallocng` `realloc`, which is exactly what `hAlloc` supplies.

`heapVecU8_realloc_call` below is that call as one `SepWP`, at the real entry, with the reviewed
contract's own precondition, postcondition and `oom`. It is proved with
`SepWP.call_subroutine_frame_other` against `heapU8Allocator_realloc_ok`.

What the statement deliberately excludes:

* no success assumption: the non-null pointer follows from the contract's own `pureWf`
  (`heapU8Allocator_realloc_return_nonnull`) once the caller's resource domain supplies `ok`
  (`heapU8Grow_ok`);
* no `lr` conclusion: `lr` is caller-saved and `finish_grow`'s proved epilogue restores it;
* no `oom = False`: the reviewed `MallocngOomCond` is propagated, because upstream does not promise
  that terminal OOM leaves the machine unchanged or returns null. Discharging it is a separate
  obligation on the actual run (`HeapExecution`'s `heap_oom_false_of_execution`), not a promise the
  allocator makes. -/

/-- **The stock `realloc` call.** From the real entry at `heapPl52.base` to the caller's resume
address, with the reviewed contract's own precondition, postcondition and `oom`.

`p` is the old data pointer, `newSize` the byte request, `oldBlk` the ownership the contract consumes
and hands back truncated to `newSize`; `sp` and `ret_pc` are the caller's stack pointer and resume
address. The `ok` flag is the contract's own test, parameterised because whether it holds is a
caller-side resource fact, not a promise. `hwf` supplies the old block's `pureWf` when it exists,
which `heap_block_pureWf` derives from the live token.

The postcondition is a `sepPost`: its pure part is the machine state the resume half reads (`sp`
restored, callee-saved preserved), and its spatial part is the contract's own post at `ok` — the old
ownership consumed or preserved according to `ok`, the returned pointer's ownership, the recovered
environment at the contract's own post-call budget, and the allocator's stack frame returned. -/
theorem heapVecU8GrowChain_realloc_call [RlpHeapPlaced]
    (hAlloc : AllocatorContract heapAllocIface heapMpl) (γ : GhostName)
    (p newSize : BitVec 64) (sp : BitVec 64) (oldBlk : Option (Nat × List (BitVec 8)))
    (tp brkStart : BitVec 64) (b : MallocngBudget) (ivs0 : List (BitVec 64 × Nat))
    (ret_pc : BitVec 64) (ok : Bool)
    (hok : ok = decide (newSize.toNat ≤ MallocngMaxAllocSize))
    (hwf : ∀ (sz : Nat) (pfx : List (BitVec 8)), oldBlk = some (sz, pfx) →
      heapOldBlockWf heapAllocIface γ p sz pfx)
    (s0 : State) (hpc : s0.pc = heapPl52.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx0 : s0.readReg64 .x0 = p) (hx1 : s0.readReg64 .x1 = newSize)
    (hsparg : s0.sp = sp) (hlr : s0.readReg64 .lr = ret_pc)
    (hcl : alloyRlpHeapMultiLib.CodeLoaded heapMpl s0.mem) :
    SepWP (alloyRlpHeapMultiLib.blockProgram heapMpl 12) ret_pc s0
      ((Arm64.CType.CondOwn (Arm64.CType.OptOwn (MallocngInitBlock heapAllocIface γ))).interp
          p (some oldBlk) ∗
        MallocngEnv heapAllocIface γ (heapMallocngAddrs heapMpl) tp brkStart b ivs0 s0 ∗
        stackFrameAt sp mallocngStackBytes)
      (sepPostState
        (fun sf => sf.pc = ret_pc ∧ sf.status = .Running ∧ sf.sp = s0.sp ∧
          CalleeSavedPreserved s0 sf)
        (fun sf =>
        ((Arm64.CType.CondOwn (Arm64.CType.OptOwn (MallocngInitBlock heapAllocIface γ))).interp
            p (if ok then none else some oldBlk) ∗
          (Arm64.CType.OptOwn (MallocngInitBlock heapAllocIface γ)).interp
            (sf.readReg64 .x0)
            (if ok then some (newSize.toNat, ((oldBlk.map Prod.snd).getD []).take newSize.toNat)
              else none) ∗
          MallocngPostEnv heapAllocIface γ (heapMallocngAddrs heapMpl) tp brkStart
            (mallocngReallocBudget ok oldBlk newSize.toNat b) ivs0 s0 sf ∗
          stackFrameAt sp mallocngStackBytes)))
      (fun sf => ⌜MallocngOomCond Syscall.standard
        (if ok then newSize.toNat + MaxAlignedAllocAlign else 0) b.peakCount s0 sf⌝) := by
  subst hok
  have hcall := heapU8Allocator_realloc_ok hAlloc γ
  have hpf : (Arm64.CType.CondOwn (Arm64.CType.OptOwn
      (MallocngInitBlock heapAllocIface γ))).pureWf p (some oldBlk) := by
    cases oldBlk with
    | none => trivial
    | some pr =>
      obtain ⟨sz, pfx⟩ := pr
      exact hwf sz pfx rfl
  refine SepWP.call_subroutine_frame_other
    (P := alloyRlpHeapMultiLib.blockProgram heapMpl 12)
    (Q := alloyRlpHeapMultiLib.blockProgram heapMpl 52)
    (entry := heapPl52.base) (target_pc := ret_pc) (ret_pc := ret_pc)
    (x := (p, newSize, sp, oldBlk, tp, brkStart, b, ivs0))
    (spec := alloyRlpHeapMultiLib.withCodeLoaded heapMpl
      (allocatorReallocSpec heapAllocIface Syscall.standard γ
        (heapMallocngAddrs heapMpl) heapPl52.base))
    (F := emp)
    hcall
    (by intro pc; simp)
    rfl
    ((hcl 52 (by decide)).of_base_code rfl rfl)
    hpc hrun hsp hlr
    ?_ ?_ ?_ ?_ ?_
  · -- the contract's precondition, at the caller's state
    intro R hm
    have hpure : s0.readReg64 .x0 = p ∧ s0.readReg64 .x1 = newSize ∧ s0.sp = sp ∧
        (Arm64.CType.CondOwn (Arm64.CType.OptOwn (MallocngInitBlock heapAllocIface γ))).pureWf
          p (some oldBlk) ∧ Arm64.CType.SizeT.valWf newSize :=
      ⟨hx0, hx1, hsparg, hpf, trivial⟩
    refine Satisfies.mono ?_ hm
    simp only [MultiPlacedLib.withCodeLoaded, allocatorReallocSpec, emp_sepConj]
    simp only [pure_sepConj_of_true hpure, pure_sepConj_of_true hcl, sepConj_assoc]
    exact Entails.refl _
  · -- no panic: the reviewed contract forbids it
    intro R' sf _ h
    simp only [MultiPlacedLib.withCodeLoaded, allocatorReallocSpec] at h
    exact not_satisfies_false_sepConj h
  · -- no exit: likewise
    intro R' code sf _ h
    simp only [MultiPlacedLib.withCodeLoaded, allocatorReallocSpec] at h
    exact not_satisfies_false_sepConj h
  · -- the continuation: the contract's spatial post is the `sepPost` claimed
    intro sf hpcm hrunm hspm hcsm hclm
    refine SepWP.done hpcm hrunm ⟨⟨hpcm, hrunm, hspm, hcsm⟩, ?_⟩
    simp only [MultiPlacedLib.withCodeLoaded, allocatorReallocSpec, emp_sepConj]
    refine Entails.trans (sepConj_mono_left (Entails.pure_left fun _ => Entails.refl _)) ?_
    simp only [sepConj_assoc, sepConj_emp]
    exact Entails.refl _
  · -- `oom`: the contract's own, with the `emp` frame dropped
    intro R' sf _ ho
    refine Satisfies.mono ?_ ho
    simp only [MultiPlacedLib.withCodeLoaded, allocatorReallocSpec, emp_sepConj]
    exact Entails.refl _

end CaseStudies.AlloyRlp.Proofs
