module

import CaseStudies.AlloyRlp.Proofs.HeapAllocatorSyscallRet

namespace CaseStudies.AlloyRlp.Testing
open Arm64 Arm64.Obj ProofLib
open CaseStudies.AlloyRlp.Proofs

/- Original musl object: MRS TPIDR_EL0 / SUB #0xa4 / RET, aliased at entry;
the syscall-return helper branches at0x14 and writes errno at0x34. -/
example : heapLib42.text.code.length = 12 ∧
    heapLib42.text.wordAt 0 = 0xd53bd040#32 ∧
    heapLib42.text.wordAt 4 = 0xd1029000#32 ∧
    heapLib42.text.wordAt 8 = 0xd65f03c0#32 := by decide
example : lookupBlockSym "__errno_location" alloyRlpHeapMultiLib.blocks = some (42, 0) ∧
    lookupBlockSym "___errno_location" alloyRlpHeapMultiLib.blocks = some (42, 0) := by decide
example : heapLib56.text.wordAt 4 = 0xb140041f#32 ∧
    heapLib56.text.wordAt 20 = 0x54000088#32 ∧
    heapLib56.text.wordAt 52 = 0xb9000033#32 ∧
    heapLib56.text.wordAt 56 = 0x17fffff8#32 := by decide
example : heapLib56.text.relocs =
    [{ off := 36, kind := .call26, sym := "__errno_location" }] := by decide

/- Independent Linux/musl errno boundary: exactly -4095 through -1.
Negative signed values outside that interval are not normalized. -/
example : heapAllocatorSyscallResult 0 = 0 ∧ heapAllocatorErrnoResult 0 91 = 91 := by decide
example : heapAllocatorSyscallResult 0xffffffffffff = 0xffffffffffff ∧
    heapAllocatorErrnoResult 0xffffffffffff 91 = 91 := by decide
example : heapAllocatorSyscallResult (-4097) = -4097 ∧
    heapAllocatorSyscallResult (-4096) = -4096 ∧
    heapAllocatorErrnoResult (-4096) 91 = 91 := by decide
example : heapAllocatorSyscallResult 0x8000000000000000 = 0x8000000000000000 ∧
    heapAllocatorErrnoResult 0x8000000000000000 91 = 91 := by decide
example : heapAllocatorSyscallResult (-4095) = BitVec.allOnes 64 ∧
    heapAllocatorErrnoResult (-4095) 91 = 4095 := by decide
example : heapAllocatorSyscallResult (-12) = BitVec.allOnes 64 ∧
    heapAllocatorErrnoResult (-12) 91 = 12 ∧
    heapAllocatorErrnoResult (-1) 91 = 1 := by decide
example : ((List.range 4095).all fun i =>
    heapAllocatorSyscallResult (-BitVec.ofNat 64 (i + 1)) == BitVec.allOnes 64 &&
    heapAllocatorErrnoResult (-BitVec.ofNat 64 (i + 1)) 0xdeadbeef ==
      BitVec.ofNat 32 (i + 1)) = true := by decide

example : ConditionHolds .HI (addsPState64 (-4096#64) 4096#64) = false ∧
    ConditionHolds .HI (addsPState64 (-4095#64) 4096#64) = true := by decide +kernel

/- Entire real helper contracts, transported to actual allocating callers. -/
example [RlpHeapPlaced] (tp r : BitVec 64) (oldErrno : BitVec 32) :
    subroutine_ok (alloyRlpHeapMultiLib.blockProgram heapMpl 58) heapPl56.base
      (alloyRlpHeapMultiLib.withCodeLoaded heapMpl
        (heapAllocatorSyscallRetSpec tp r oldErrno)) :=
  alloyRlpHeapMultiLib.subroutine_ok_of_block (j := 56) (by decide)
    (heapAllocator_syscallRet_ok tp r oldErrno)

example [RlpHeapPlaced] :
    subroutine_ok (alloyRlpHeapMultiLib.blockProgram heapMpl 56) heapPl42.base
      (alloyRlpHeapMultiLib.withCodeLoaded heapMpl heapAllocatorErrnoSpec) :=
  alloyRlpHeapMultiLib.subroutine_ok_of_block (j := 42) (by decide)
    heapAllocator_errno_ok

example (r : BitVec 64) :
    ConditionHolds .HI (addsPState64 r 4096#64) = true ↔
      ¬ (r.toNat ≤ 2^64 - 4096) := heapAllocator_syscallRet_error_iff r

end CaseStudies.AlloyRlp.Testing
