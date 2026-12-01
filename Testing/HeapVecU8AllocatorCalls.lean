module

import CaseStudies.AlloyRlp.Proofs.HeapVecU8AllocatorGrowCall
import CaseStudies.AlloyRlp.Proofs.HeapVecU8Budget

namespace CaseStudies.AlloyRlp.Testing
open Arm64 Arm64.Obj Arm64.CType ProofLib VerifiedLibraries VerifiedLibraries.Mallocng
open CaseStudies.AlloyRlp.Proofs

/- These checks cover intermediate allocating states, not an unrestricted
decode_vec_u8 correctness claim. The real call/epilogue theorems are audited
separately from the public export barrels. -/

/-- The largest permitted request still yields the exact owned malloc post.
There is no extra allocation-success premise at the ceiling. -/
example (J : MallocngIface) (γ : GhostName)
    (A : VerifiedLibraries.Mallocng.MallocngAddrs) (entry tp brkStart : BitVec 64)
    (b : MallocngBudget) (ivs : List (BitVec 64 × Nat)) (s0 sf : State) :
    (allocatorMallocSpec J Syscall.standard γ A entry).post
      (BitVec.ofNat 64 MallocngMaxAllocSize, s0.sp, tp, brkStart, b, ivs) s0 sf =
    (⌜(sf.readReg64 .x0 ≠ 0#64 ∧ 16 ∣ (sf.readReg64 .x0).toNat ∧
        (sf.readReg64 .x0).toNat + MallocngMaxAllocSize < 2^64) ∧
      MallocngCallAccounting 16 (MallocngStepBound MallocngMaxAllocSize b.peakCount) s0 sf⌝ ∗
      (J.Block γ (sf.readReg64 .x0) MallocngMaxAllocSize ∗
        memRegion (sf.readReg64 .x0) MallocngMaxAllocSize) ∗
      MallocngPostEnv J γ A tp brkStart (mallocngAllocBudget true MallocngMaxAllocSize b)
        ivs s0 sf ∗ stackFrameAt s0.sp mallocngStackBytes) := by
  simpa only [show (BitVec.ofNat 64 MallocngMaxAllocSize).toNat =
    MallocngMaxAllocSize by decide] using
    heapVecU8_malloc_post J Syscall.standard γ A entry (BitVec.ofNat 64 MallocngMaxAllocSize)
      s0.sp tp brkStart b ivs s0 sf (by decide)

/-- Realloc's effective OOM request is not just the vector byte capacity. -/
example : (16#64).toNat + MaxAlignedAllocAlign = 2147483664 := by decide
example : MallocngStepBound (16 + MaxAlignedAllocAlign) 1 >
    MallocngStepBound 16 1 := by decide
example (b : MallocngBudget) :
    (mallocngReallocBudget true (some (8, [1#8, 2#8])) 16 b).liveCount = b.liveCount := rfl
example : ([1#8, 2#8].take 16) = [1#8, 2#8] := by decide

/- The largest doubling request admitted by the new growth contracts is
checked at the actual allocator ceiling, not just at a typical small capacity. -/
example : max (2 * (MallocngMaxAllocSize / 2)) 8 = MallocngMaxAllocSize := by decide
example : MallocngMaxAllocSize / 2 < 2^62 := by decide
example (bs : List (BitVec 8)) (capacity : Nat) (hlen : bs.length ≤ capacity) :
    bs.take (max (2 * capacity) 8) = bs := by
  exact List.take_of_length_le (by omega)

/- This is a limitation check, not a proof of an execution failure. On a
ten-byte list input, the reviewed reserve does not dominate the upstream
realloc OOM overapproximation for the first 8-to-16 growth. The final proof
must refine actual execution; it cannot silently use heap_stepBound_le on
the byte capacity alone or change the reviewed resource contract. -/
example : heapMaxRequest 10 = 288 := by decide
example : MallocngStepBound (16 + MaxAlignedAllocAlign) 1 = 2181054464 := by decide
example (h : HeapContext) :
    heapStepReserve {h with budget := mallocngZeroBudget} 10 = 33583104 := rfl
example (h : HeapContext) :
    heapMappedReserve {h with budget := mallocngZeroBudget} 10 +
      heapStepReserve {h with budget := mallocngZeroBudget} 10 = 113303552 := by
  have hp : heapPeakCost {h with budget := mallocngZeroBudget} 10 = 262144 := by
    change max 0 (0 + 4 * max 288 65536) = 262144
    decide
  rw [heapMappedReserve, hp,
    show heapStepReserve {h with budget := mallocngZeroBudget} 10 = 33583104 from rfl]
  decide

/-- A legal ABI return shape need not preserve LR itself. The restored LR in
the new composed theorems comes from the real saved frame, not from hAlloc. -/
example (s0 : State) :
    let sf := ((s0.writeReg64 .lr (s0.readReg64 .lr + 4#64)).setPC
      (s0.readReg64 .lr)).setStatus .Running
    sf.pc = s0.readReg64 .lr ∧ sf.sp = s0.sp ∧ sf.status = .Running ∧
      CalleeSavedPreserved s0 sf ∧ MallocngProcPreserved s0 sf ∧
      sf.readReg64 .lr ≠ s0.readReg64 .lr := by
  simp [CalleeSavedPreserved, MallocngProcPreserved, Reg.lr]

/-- Pure tails preserve exact no-orphan witnesses for arbitrary interfaces,
without opening the concrete mallocng invariant. -/
example (J : MallocngIface) (γ : GhostName)
    (A : VerifiedLibraries.Mallocng.MallocngAddrs) (tp brkStart : BitVec 64)
    (b : MallocngBudget) (ivs : List (BitVec 64 × Nat)) (s0 sm sf : State)
    (hproc : MallocngProcPreserved sm sf) (hbrk : sf.brk = sm.brk)
    (hperm : sf.mem.perm = sm.mem.perm) :
    MallocngPostEnv J γ A tp brkStart b ivs s0 sm ⊢
      MallocngPostEnv J γ A tp brkStart b ivs s0 sf :=
  heapVecU8_postEnv_resume J γ A tp brkStart b ivs s0 sm sf hproc hbrk hperm

/- Repeated calls consume the intermediate environment once, and carry only
its pure no-orphan witness forward. This also permits unmap/remap transitions. -/
example (J : MallocngIface) (γ : GhostName)
    (A : VerifiedLibraries.Mallocng.MallocngAddrs) (tp brkStart : BitVec 64)
    (b : MallocngBudget) (ivs0 ivs1 ivs2 : List (BitVec 64 × Nat))
    (s0 s1 s2 s3 : State)
    (h01 : MallocngNoOrphanMappings ivs0 ivs1 s0.mem s1.mem)
    (h12 : MallocngNoOrphanMappings ivs1 ivs2 s1.mem s2.mem) :
    MallocngPostEnv J γ A tp brkStart b ivs2 s2 s3 ⊢
      MallocngPostEnv J γ A tp brkStart b ivs0 s0 s3 :=
  heapVecU8_postEnv_trans J γ A tp brkStart b ivs0 ivs2 s0 s2 s3
    (heapVecU8_noOrphan_trans h01 h12)

/- A malloc, two growing reallocs, and malformed-item cleanup leave no live
allocation. The upstream budget charges both old and new buffers at realloc's
transient peak; cleanup must retain that count-two/cost-sum history. -/
example :
    let b := mallocngFreeBudget false 32
      (heapU8GrowthBudget (mallocngAllocBudget true 8 mallocngZeroBudget) 8 [16, 32])
    b.liveCount = 0 ∧ b.liveCost = 0 ∧ b.peakCount = 2 ∧
      b.peakCost = max 16 VerifiedLibraries.Mallocng.MallocngMinBlockCost +
        max 32 VerifiedLibraries.Mallocng.MallocngMinBlockCost := by
  decide

/- Guard the premise boundary of every new machine composition. -/
open Lean Meta Elab Command in
run_cmd do
  for name in [``heapVecU8_malloc_call, ``heapVecU8_realloc_call, ``heapVecU8_free_call,
      ``heapVecU8_malloc_finish_return, ``heapVecU8_realloc_finish_return,
      ``heapVecU8_finish_malloc, ``heapVecU8_finish_realloc,
      ``heapVecU8_grow_malloc, ``heapVecU8_grow_realloc,
      ``heapVecU8_growCall_malloc, ``heapVecU8_growCall_realloc] do
    let ci ← getConstInfo name
    liftTermElabM do
      forallTelescope ci.type fun xs _ => do
        let mut count : Nat := 0
        for x in xs do
          if (← inferType x).isAppOf ``AllocatorContract then
            let decl ← x.fvarId!.getDecl
            unless decl.userName == `hAlloc do
              throwError "{name}: allocator premise is not named hAlloc"
            count := count + 1
        unless count == 1 do
          throwError "{name}: expected exactly one AllocatorContract premise, found {count}"

end CaseStudies.AlloyRlp.Testing
