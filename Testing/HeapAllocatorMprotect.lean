module

import CaseStudies.AlloyRlp.Proofs.HeapAllocatorMprotect

namespace CaseStudies.AlloyRlp.Testing
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng
open CaseStudies.AlloyRlp.Proofs

/- Independent original-object fixtures: .text.__mprotect has its SVC at
0x38, BL at 0x3c, LDP at 0x40 and RET at 0x44. -/
example : heapLib56.text.code.length = 60 ∧ heapLib57.text.code.length = 72 := by decide
example : heapLib57.text.wordAt 56 = 0xd4000001#32 ∧
    heapLib57.text.wordAt 64 = 0xa8c17bfd#32 ∧
    heapLib57.text.wordAt 68 = 0xd65f03c0#32 := by decide
example : heapLib57.text.wordAt 20 = 0xd2801c48#32 ∧
    heapLib57.text.wordAt 24 = 0x93407c42#32 := by decide
example : heapLib57.text.relocs =
    [{ off := 4, kind := .adrpHi21, sym := "__libc", addend := 48 },
     { off := 16, kind := .ldst64Lo12, sym := "__libc", addend := 48 },
     { off := 60, kind := .call26, sym := "__syscall_ret" }] := by decide
example : lookupBlockSym "__mprotect" alloyRlpHeapMultiLib.blocks = some (57, 0) ∧
    lookupBlockSym "mprotect" alloyRlpHeapMultiLib.blocks = some (57, 0) ∧
    lookupBlockSym "__syscall_ret" alloyRlpHeapMultiLib.blocks = some (56, 0) := by decide

/- W2, not incoming X2, is the wrapper argument. High bits need not be zero. -/
example : (0xdeadbeef00000003#64).truncate 32 = 3#32 ∧
    ((0xdeadbeef00000003#64).truncate 32).signExtend 64 = 3#64 := by decide
example : ((0xdeadbeef00000000#64).truncate 32).signExtend 64 = 0#64 ∧
    ((0xdeadbeef00000001#64).truncate 32).signExtend 64 ≠ 3#64 := by decide
example : ((0x0000000080000003#64).truncate 32).signExtend 64 ≠ 3#64 := by decide

/- Real page boundaries, including the largest admissible final page. -/
example : 4096 ∣ (0x10000#64).toNat ∧ 4096 ∣ (4096 : Nat) ∧
    (0x10000#64).toNat + 4096 ≤ 2^48 := by decide
example : 4096 ∣ (0xffffffffe000#64).toNat ∧ 4096 ∣ (8192 : Nat) ∧
    (0xffffffffe000#64).toNat + 8192 = 2^48 := by decide
example : ¬ 4096 ∣ (0x10001#64).toNat ∧ ¬ 4096 ∣ (4097 : Nat) := by decide
example : ¬ ((0xfffffffff000#64).toNat + 8192 ≤ 2^48) := by decide

/- The whole real wrapper is usable by existing callers on other RLP
blocks, not only on its own block program. No full-stock loading is needed. -/
example [RlpHeapPlaced] (addr : BitVec 64) (bs : List (BitVec 8)) (len : Nat)
    (hb : bs.length = len) (hp : 0 < len) (hl : 4096 ∣ len)
    (ha : 4096 ∣ addr.toNat) (hf : addr.toNat + len ≤ 2^48) :
    subroutine_ok (alloyRlpHeapMultiLib.blockProgram heapMpl 44) heapPl57.base
      (alloyRlpHeapMultiLib.withCodeLoaded heapMpl
        (heapAllocatorMprotectSpec heapMpl addr bs len)) :=
  alloyRlpHeapMultiLib.subroutine_ok_of_block (j := 57) (by decide)
    (heapAllocator_mprotectRw_ok addr bs len hb hp hl ha hf)

example [RlpHeapPlaced] (addr : BitVec 64) (bs : List (BitVec 8))
    (hb : bs.length = 8192) (ha : 4096 ∣ addr.toNat)
    (hf : addr.toNat + 8192 ≤ 2^48) :
    subroutine_ok (heapPC57.rebase heapPl57.base (fun _ => none)) heapPl57.base
      (alloyRlpHeapMultiLib.withCodeLoaded heapMpl
        (heapAllocatorMprotectSpec heapMpl addr bs 8192)) :=
  heapAllocator_mprotectRw_ok addr bs 8192 hb (by decide) (by decide) ha hf

example [RlpHeapPlaced] :
    subroutine_ok (alloyRlpHeapMultiLib.blockProgram heapMpl 57) heapPl56.base
      (alloyRlpHeapMultiLib.withCodeLoaded heapMpl heapAllocatorSyscallZeroSpec) :=
  alloyRlpHeapMultiLib.subroutine_ok_of_block (j := 56) (by decide)
    heapAllocator_syscallZero_ok

example (mpl : MultiPlacement) (addr : BitVec 64) (bs : List (BitVec 8))
    (len : Nat) (s0 : State) :
    (heapAllocatorMprotectSpec mpl addr bs len).onOom () s0 s0 =
      ⌜s0.fs = s0.fs ∧ s0.trace = s0.trace ∧ s0.sigActions = s0.sigActions ∧
        s0.mem.perm = s0.mem.perm ∧ MallocngMappedDelta 0 0 s0.mem s0.mem ∧
        s0.physMemAvail < len⌝ := rfl

/- Upgrade ownership must be supplied for the actual range. A singleton
cover is enough, including modular addresses; no false static-cover inference. -/
example (s0 sf : State) (addr : BitVec 64) (len : Nat)
    (hp : sf.mem.perm = (s0.mem.setPermNonFrozen addr len Perm.rw).perm) :
    HeapRwUpgrade s0.mem sf.mem [(addr, len)] := by
  apply heapAllocator_mprotect_upgrade hp
  intro a ha
  exact ⟨(addr, len), by simp, ha⟩

example [RlpHeapPlaced] (s0 : State) (len : Nat)
    (hp : s0.pc = heapPl57.base) (hr : s0.status = .Running)
    (hs : s0.spAligned = true) (hl : (s0.readReg64 .x1).toNat = len)
    (hprot : s0.readReg32 .x2 = 3#32) (hla : 4096 ∣ len)
    (haa : 4096 ∣ (s0.readReg64 .x0).toNat)
    (hf : (s0.readReg64 .x0).toNat + len ≤ 2^48) :
    SepWP (heapPC57.rebase heapPl57.base (fun _ => none)) (heapPl57.base + 56#64)
      s0 (stackFrame s0 16 ∗ ((heapMpl.ρ "__libc" + 48#64) ↦₆₄ 4096#64))
      (sepPost (fun sf =>
        HeapAllocSvcState sf ∧ sf.readReg64 .x0 = s0.readReg64 .x0 ∧
        (sf.readReg64 .x1).toNat = len ∧ sf.physMemAvail = s0.physMemAvail ∧
        sf.sp = s0.sp - 16#64)
        (((s0.sp - 16#64) ↦₆₄ s0.readReg64 .fp) ∗
          ((s0.sp - 8#64) ↦₆₄ s0.readReg64 .lr) ∗
          ((heapMpl.ρ "__libc" + 48#64) ↦₆₄ 4096#64))) :=
  heapAllocator_mprotect_toSvc s0 (s0.readReg64 .x0) len hp hr hs rfl hl hprot hla haa hf

end CaseStudies.AlloyRlp.Testing
