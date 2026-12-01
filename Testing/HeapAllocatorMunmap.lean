module

import CaseStudies.AlloyRlp.Proofs.HeapAllocatorMunmap

namespace CaseStudies.AlloyRlp.Testing
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng
open CaseStudies.AlloyRlp.Proofs

/- Independent original-object evidence: the munmap wrapper is 14
instructions, with two BLs, a 32-byte saved frame and SVC at 0x24. The
__vm_wait alias in .text.dummy consists of the first RET. -/
example : heapLib59.text.code.length = 56 ∧ heapLib54.text.code.length = 4 := by decide
example : heapLib54.text.wordAt 0 = 0xd65f03c0#32 ∧
    heapLib59.text.wordAt 0 = 0xa9be7bfd#32 ∧
    heapLib59.text.wordAt 8 = 0xa90153f3#32 := by decide
example : heapLib59.text.wordAt 32 = 0xd2801ae8#32 ∧
    heapLib59.text.wordAt 36 = 0xd4000001#32 := by decide
example : heapLib59.text.wordAt 44 = 0xa94153f3#32 ∧
    heapLib59.text.wordAt 48 = 0xa8c27bfd#32 ∧
    heapLib59.text.wordAt 52 = 0xd65f03c0#32 := by decide
example : heapLib59.text.relocs =
    [{ off := 20, kind := .call26, sym := "__vm_wait" },
     { off := 40, kind := .call26, sym := "__syscall_ret" }] := by decide
example : lookupBlockSym "__munmap" alloyRlpHeapMultiLib.blocks = some (59, 0) ∧
    lookupBlockSym "munmap" alloyRlpHeapMultiLib.blocks = some (59, 0) ∧
    lookupBlockSym "__vm_wait" alloyRlpHeapMultiLib.blocks = some (54, 0) := by decide

/- The wrapper passes the raw length, while the kernel releases whole pages.
The top admissible page is included; crossing the VA frontier is not. -/
example : pageAlignUp 1 = 4096 ∧ pageAlignUp 4095 = 4096 ∧
    pageAlignUp 4096 = 4096 ∧ pageAlignUp 4097 = 8192 := by decide
example : (0xfffffffff000#64).toNat + pageAlignUp 1 = 2^48 ∧
    ¬ ((0xfffffffff000#64).toNat + pageAlignUp 4097 ≤ 2^48) := by decide
example : ¬4096 ∣ (0x10001#64).toNat ∧ ¬ (0 < (0 : Nat)) := by decide

private def releaseRequest (base : BitVec 64) (rawLen physical : Nat) : State :=
  { ((({} : State).writeReg64 .x8 215).writeReg64 .x0 base).writeReg64 .x1
      (BitVec.ofNat 64 rawLen) with
    mem := Memory.empty.mapZero base 4096
    physMemAvail := physical }

/- Real standard-handler checks, not a substituted allocator. No physical
reserve is needed to release an owned page, even with an unrounded length. -/
set_option maxRecDepth 1000000 in
example : (Syscall.standard (releaseRequest 65536 1 0)).status = .Running ∧
    (Syscall.standard (releaseRequest 65536 1 0)).readReg64 .x0 = 0 ∧
    (Syscall.standard (releaseRequest 65536 1 0)).physMemAvail = 4096 ∧
    (Syscall.standard (releaseRequest 65536 1 0)).mem.perm 65536 = none ∧
    (Syscall.standard (releaseRequest 65536 1 0)).mem.perm 69631 = none := by decide

set_option maxRecDepth 1000000 in
example : (Syscall.standard (releaseRequest 0xfffffffff000 4095 17)).status = .Running ∧
    (Syscall.standard (releaseRequest 0xfffffffff000 4095 17)).physMemAvail = 4113 ∧
    (Syscall.standard (releaseRequest 0xfffffffff000 4095 17)).mem.perm
      0xffffffffffff = none := by decide

example : (Syscall.standard (releaseRequest 65536 0 17)).readReg64 .x0 = -22#64 ∧
    (Syscall.standard (releaseRequest 65536 0 17)).physMemAvail = 17 ∧
    (Syscall.standard (releaseRequest 65536 0 17)).mem.perm 65536 = some Perm.rw := by decide
example : (Syscall.standard (releaseRequest 65537 1 17)).readReg64 .x0 = -22#64 ∧
    (Syscall.standard (releaseRequest 65537 1 17)).physMemAvail = 17 := by decide
example : (Syscall.standard (releaseRequest 0xfffffffff000 4097 17)).readReg64 .x0 =
      -22#64 ∧
    (Syscall.standard (releaseRequest 0xfffffffff000 4097 17)).physMemAvail = 17 := by decide

/- A repeated release must not refund physical bytes twice. This fixture
exercises two real handler calls on the same memory, not two fresh pages. -/
private def releaseTwice : State :=
  let first := Syscall.standard (releaseRequest 65536 1 17)
  Syscall.standard ((first.writeReg64 .x0 65536).writeReg64 .x1 1)

set_option maxRecDepth 1000000 in
example : releaseTwice.status = .Running ∧ releaseTwice.physMemAvail = 4113 ∧
    releaseTwice.readReg64 .x0 = 0 := by decide

/- Cross-block use at the real free caller. Neither an errno token nor full
24-block stock loading is present in the contract. -/
example [RlpHeapPlaced] (addr : BitVec 64) (rawLen : Nat)
    (hp : 0 < rawLen) (ha : 4096 ∣ addr.toNat)
    (hf : addr.toNat + pageAlignUp rawLen ≤ 2^48) :
    subroutine_ok (alloyRlpHeapMultiLib.blockProgram heapMpl 45) heapPl59.base
      (alloyRlpHeapMultiLib.withCodeLoaded heapMpl
        (heapAllocatorMunmapSpec addr rawLen)) :=
  alloyRlpHeapMultiLib.subroutine_ok_of_block (j := 59) (by decide)
    (heapAllocator_munmap_ok addr rawLen hp ha hf)

example [RlpHeapPlaced] (addr : BitVec 64) (ha : 4096 ∣ addr.toNat)
    (hf : addr.toNat + 8192 ≤ 2^48) :
    subroutine_ok (heapPC59.rebase heapPl59.base (fun _ => none)) heapPl59.base
      (alloyRlpHeapMultiLib.withCodeLoaded heapMpl
        (heapAllocatorMunmapSpec addr 4097)) :=
  heapAllocator_munmap_ok addr 4097 (by decide) ha hf

example [RlpHeapPlaced] :
    subroutine_ok (alloyRlpHeapMultiLib.blockProgram heapMpl 59) heapPl54.base
      (alloyRlpHeapMultiLib.withCodeLoaded heapMpl heapAllocatorVmWaitSpec) :=
  alloyRlpHeapMultiLib.subroutine_ok_of_block (j := 54) (by decide)
    heapAllocator_vmWait_ok

example (addr : BitVec 64) (rawLen : Nat) (s0 sf : State) :
    (heapAllocatorMunmapSpec addr rawLen).onOom () s0 sf = ⌜False⌝ := rfl

/- The exact wrapper post retires the released interval without retaining
historical covers, including overlaps and unrelated caller allocations. -/
example (s0 sf : State) (addr : BitVec 64) (rawLen : Nat)
    (ivs : List (BitVec 64 × Nat))
    (hp : sf.mem.perm = (s0.mem.unmapNonFrozen addr (pageAlignUp rawLen)).perm)
    (hu : ∀ a, (a - addr).toNat < pageAlignUp rawLen → sf.mem.perm a = none) :
    HeapRwUpgrade s0.mem sf.mem ((addr, pageAlignUp rawLen) :: ivs) ∧
    MallocngNoOrphanMappings ((addr, pageAlignUp rawLen) :: ivs) ivs s0.mem sf.mem :=
  ⟨heapAllocator_munmap_upgrade hp _, heapAllocator_munmap_retire hp hu ivs⟩

example (sInit s0 sf : State) (addr : BitVec 64) (rawLen : Nat)
    (ivs : List (BitVec 64 × Nat))
    (hc : HeapRwCover sInit.mem s0.mem ((addr, pageAlignUp rawLen) :: ivs))
    (hp : sf.mem.perm = (s0.mem.unmapNonFrozen addr (pageAlignUp rawLen)).perm)
    (hu : ∀ a, (a - addr).toNat < pageAlignUp rawLen → sf.mem.perm a = none) :
    HeapRwCover sInit.mem sf.mem ivs :=
  heapRwCover_post sInit.mem s0.mem sf.mem _ ivs hc
    (heapAllocator_munmap_upgrade hp _) (heapAllocator_munmap_retire hp hu ivs)

/- No address/length validity or ownership premise is needed merely to
reach this SVC. Those are separate requirements of the total-return leaf. -/
example [RlpHeapPlaced] (s0 : State) (rawLen : Nat)
    (hp : s0.pc = heapPl59.base) (hr : s0.status = .Running)
    (hs : s0.spAligned = true)
    (hcl : alloyRlpHeapMultiLib.CodeLoaded heapMpl s0.mem)
    (hl : (s0.readReg64 .x1).toNat = rawLen) :
    SepWP (heapPC59.rebase heapPl59.base (fun _ => none)) (heapPl59.base + 36#64)
      s0 (stackFrame s0 32)
      (sepPost (fun sf =>
        HeapAllocSvcState sf ∧ sf.readReg64 .x0 = s0.readReg64 .x0 ∧
        (sf.readReg64 .x1).toNat = rawLen ∧
        sf.mem.perm = s0.mem.perm ∧ sf.physMemAvail = s0.physMemAvail ∧
        sf.sp = s0.sp - 32#64 ∧ MallocngProcPreserved s0 sf)
        (((s0.sp - 32#64) ↦₆₄ s0.readReg64 .fp) ∗
          ((s0.sp - 24#64) ↦₆₄ s0.readReg64 .lr) ∗
          ((s0.sp - 16#64) ↦₆₄ s0.readReg64 .x19) ∗
          ((s0.sp - 8#64) ↦₆₄ s0.readReg64 .x20))) :=
  heapAllocator_munmap_toSvc s0 (s0.readReg64 .x0) rawLen hp hr hs hcl rfl hl

end CaseStudies.AlloyRlp.Testing
