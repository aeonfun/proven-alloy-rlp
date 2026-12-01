module

import CaseStudies.AlloyRlp.Proofs.HeapAllocatorMmap

namespace CaseStudies.AlloyRlp.Testing
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng
open CaseStudies.AlloyRlp.Proofs

/- Independent original musl_heap.o disassembly: 64-byte frame, offset
and signed-size guards, SXTW arguments, SVC, fixed-path wait and tail call. -/
example : heapLib55.text.code.length = 184 ∧
    heapLib55.text.wordAt 0 = 0xa9bc7bfd#32 ∧
    heapLib55.text.wordAt 4 = 0xf2402cbf#32 ∧
    heapLib55.text.wordAt 12 = 0x54000381#32 ∧
    heapLib55.text.wordAt 32 = 0x540003a8#32 := by decide
example : heapLib55.text.wordAt 52 = 0x372003b3#32 ∧
    heapLib55.text.wordAt 56 = 0x93407ec2#32 ∧
    heapLib55.text.wordAt 60 = 0x93407ea4#32 ∧
    heapLib55.text.wordAt 68 = 0x93407e63#32 ∧
    heapLib55.text.wordAt 72 = 0xd2801bc8#32 ∧
    heapLib55.text.wordAt 76 = 0xd4000001#32 := by decide
example : heapLib55.text.wordAt 80 = 0xf100029f#32 ∧
    heapLib55.text.wordAt 84 = 0xba410800#32 ∧
    heapLib55.text.wordAt 116 = 0xa8c47bfd#32 ∧
    heapLib55.text.wordAt 144 = 0xd65f03c0#32 ∧
    heapLib55.text.wordAt 168 = 0xa90317e1#32 ∧
    heapLib55.text.wordAt 176 = 0xa94317e1#32 := by decide
example : heapLib55.text.relocs =
    [{ off := 120, kind := .jump26, sym := "__syscall_ret" },
     { off := 124, kind := .call26, sym := "__errno_location" },
     { off := 148, kind := .call26, sym := "__errno_location" },
     { off := 172, kind := .call26, sym := "__vm_wait" }] := by decide
example : lookupBlockSym "__mmap" alloyRlpHeapMultiLib.blocks = some (55, 0) ∧
    lookupBlockSym "mmap" alloyRlpHeapMultiLib.blocks = some (55, 0) := by decide

/- Register widths and musl's exact inclusive request ceiling. -/
example : ((0xdeadbeef00000003#64).truncate 32).signExtend 64 = 3#64 ∧
    ((0xdeadbeef00000022#64).truncate 32).signExtend 64 = 34#64 ∧
    ((0x12345678ffffffff#64).truncate 32).signExtend 64 = BitVec.allOnes 64 := by decide
example : (0x7ffffffffffffffe#64).ult 0x7ffffffffffffffe#64 = false ∧
    (0x7ffffffffffffffe#64).ult 0x7fffffffffffffff#64 = true ∧
    (0x7ffffffffffffffe#64).ult (BitVec.allOnes 64) = true := by decide
example : (4095#64 &&& 4095#64) ≠ 0#64 ∧
    (4096#64 &&& 4095#64) = 0#64 ∧
    (4097#64 &&& 4095#64) ≠ 0#64 := by decide
example : ([1, 4095, 4096, 4097] : List Nat).map pageAlignUp =
    [4096, 4096, 4096, 8192] := by decide
example : (if 4095#64 &&& 4095#64 = 0#64 then 12#32 else 22#32) = 22#32 ∧
    (if 4096#64 &&& 4095#64 = 0#64 then 12#32 else 22#32) = 12#32 := by decide

private def mmapRequest (prot : BitVec 64) (rawLen physical : Nat)
    (hint : BitVec 64 := 65536) : State :=
  { (((((({} : State).writeReg64 .x8 222).writeReg64 .x1
      (BitVec.ofNat 64 rawLen)).writeReg64 .x2 prot).writeReg64 .x3 34).writeReg64
      .x4 (BitVec.allOnes 64)).writeReg64 .x5 0 with
    oracle := { ({} : Oracle) with mmap := fun _ => hint }
    physMemAvail := physical }

/- The actual standard handler at the exact one- and two-page physical
frontiers, not a model of a successful allocation that assumes its result. -/
set_option maxRecDepth 1000000 in
example : (Syscall.standard (mmapRequest 3 1 4096)).status = .Running ∧
    (Syscall.standard (mmapRequest 3 1 4096)).readReg64 .x0 = 65536 ∧
    (Syscall.standard (mmapRequest 3 1 4096)).physMemAvail = 0 ∧
    (Syscall.standard (mmapRequest 3 1 4096)).mem.read64 65536 = 0 ∧
    (Syscall.standard (mmapRequest 3 1 4096)).mem.perm 69631 = some Perm.rw ∧
    (Syscall.standard (mmapRequest 3 1 4096)).mem.perm 69632 = none ∧
    (Syscall.standard (mmapRequest 3 1 4096)).oracleIdx = 1 := by decide
set_option maxRecDepth 1000000 in
example : (Syscall.standard (mmapRequest 3 1 4095)).status = .OutOfMemory ∧
    (Syscall.standard (mmapRequest 3 1 4095)).physMemAvail = 4095 ∧
    (Syscall.standard (mmapRequest 3 1 4095)).mem.perm 65536 = none ∧
    (Syscall.standard (mmapRequest 3 1 4095)).oracleIdx = 0 := by decide
set_option maxRecDepth 1000000 in
example : (Syscall.standard (mmapRequest 3 4097 8192)).status = .Running ∧
    (Syscall.standard (mmapRequest 3 4097 8192)).physMemAvail = 0 ∧
    (Syscall.standard (mmapRequest 3 4097 8192)).mem.perm 73727 = some Perm.rw ∧
    (Syscall.standard (mmapRequest 3 4097 8192)).mem.perm 73728 = none := by decide
set_option maxRecDepth 1000000 in
example : (Syscall.standard (mmapRequest 3 4097 8191)).status = .OutOfMemory ∧
    (Syscall.standard (mmapRequest 3 4097 8191)).physMemAvail = 8191 := by decide

/- PROT_NONE consumes VA but no physical bytes, even for a rounded two-page
reservation. A valid hint at the final user page is also accepted. -/
set_option maxRecDepth 1000000 in
example : (Syscall.standard (mmapRequest 0 4097 0)).status = .Running ∧
    (Syscall.standard (mmapRequest 0 4097 0)).physMemAvail = 0 ∧
    (Syscall.standard (mmapRequest 0 4097 0)).mem.perm 65536 = some Perm.protNone ∧
    (Syscall.standard (mmapRequest 0 4097 0)).mem.perm 73727 = some Perm.protNone ∧
    (Syscall.standard (mmapRequest 0 4097 0)).mem.perm 73728 = none := by decide
set_option maxRecDepth 1000000 in
example : (Syscall.standard (mmapRequest 3 1 4096 0x0000fffffffff000)).status = .Running ∧
    (Syscall.standard (mmapRequest 3 1 4096 0x0000fffffffff000)).readReg64 .x0 =
      0x0000fffffffff000 ∧
    (Syscall.standard (mmapRequest 3 1 4096 0x0000fffffffff000)).mem.perm
      0x0000ffffffffffff = some Perm.rw := by decide
example : (Syscall.standard (mmapRequest 0 (2^48 + 1) 0)).status = .OutOfMemory ∧
    (Syscall.standard (mmapRequest 0 (2^48 + 1) 0)).oracleIdx = 0 := by decide

private def decommitRequest : State :=
  { ((mmapRequest 0 4096 0).writeReg64 .x0 65536).writeReg64 .x3 50 with
    mem := ((Memory.empty.mapZero 65536 4096).write64 65536 0x12345678).mapZero 131072 1 }

/- Fixed decommit returns exactly the released physical bytes, clears the
payload, retains a PROT_NONE reservation, and never consults the oracle.
A repeated decommit does not refund the same physical bytes twice. -/
set_option maxRecDepth 1000000 in
example : (Syscall.standard decommitRequest).status = .Running ∧
    (Syscall.standard decommitRequest).readReg64 .x0 = 65536 ∧
    (Syscall.standard decommitRequest).physMemAvail = 4096 ∧
    (Syscall.standard decommitRequest).mem.read64 65536 = 0 ∧
    (Syscall.standard decommitRequest).mem.perm 65536 = some Perm.protNone ∧
    (Syscall.standard decommitRequest).mem.perm 69631 = some Perm.protNone ∧
    (Syscall.standard decommitRequest).mem.perm 131072 = some Perm.rw ∧
    (Syscall.standard decommitRequest).oracleIdx = 0 := by decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 800000 in
example : (Syscall.standard (Syscall.standard decommitRequest)).status = .Running ∧
    (Syscall.standard (Syscall.standard decommitRequest)).physMemAvail = 4096 ∧
    (Syscall.standard (Syscall.standard decommitRequest)).mem.perm 65536 =
      some Perm.protNone := by decide

/- Real extracted wrappers compose on their actual allocator caller's
program under only original RLP CodeLoaded, not full stock loading. -/
example [RlpHeapPlaced] (tp : BitVec 64) (e : BitVec 32) (len : Nat)
    (hp : 0 < len) (hm : len ≤ 2^63 - 2) :
    subroutine_ok (alloyRlpHeapMultiLib.blockProgram heapMpl 51) heapPl55.base
      (alloyRlpHeapMultiLib.withCodeLoaded heapMpl (heapAllocatorMmapRwSpec tp e len)) :=
  alloyRlpHeapMultiLib.subroutine_ok_of_block (j := 55) (by decide)
    (heapAllocator_mmapRw_ok tp e len hp hm)
example [RlpHeapPlaced] (tp : BitVec 64) (e : BitVec 32) (len : Nat)
    (hp : 0 < len) (hm : len ≤ 2^63 - 2) :
    subroutine_ok (alloyRlpHeapMultiLib.blockProgram heapMpl 49) heapPl55.base
      (alloyRlpHeapMultiLib.withCodeLoaded heapMpl (heapAllocatorMmapReserveSpec tp e len)) :=
  alloyRlpHeapMultiLib.subroutine_ok_of_block (j := 55) (by decide)
    (heapAllocator_mmapReserve_ok tp e len hp hm)
example [RlpHeapPlaced] (tp addr : BitVec 64) (e : BitVec 32)
    (bs : List (BitVec 8)) (len : Nat) (hb : bs.length = len) (hp : 0 < len)
    (hl : 4096 ∣ len) (hm : 65536 ≤ addr.toNat) (ha : 4096 ∣ addr.toNat)
    (hf : addr.toNat + len ≤ 2^48) :
    subroutine_ok (alloyRlpHeapMultiLib.blockProgram heapMpl 47) heapPl55.base
      (alloyRlpHeapMultiLib.withCodeLoaded heapMpl
        (heapAllocatorMmapDecommitSpec tp addr e bs len)) :=
  alloyRlpHeapMultiLib.subroutine_ok_of_block (j := 55) (by decide)
    (heapAllocator_mmapDecommit_ok tp addr e bs len hb hp hl hm ha hf)
example [RlpHeapPlaced] (tp off : BitVec 64) (e : BitVec 32) (len : Nat)
    (hb : off &&& 4095#64 ≠ 0#64 ∨ 2^63 - 2 < len) :
    subroutine_ok (alloyRlpHeapMultiLib.blockProgram heapMpl 51) heapPl55.base
      (alloyRlpHeapMultiLib.withCodeLoaded heapMpl (heapAllocatorMmapRejectSpec tp off e len)) :=
  alloyRlpHeapMultiLib.subroutine_ok_of_block (j := 55) (by decide)
    (heapAllocator_mmapReject_ok tp off e len hb)

example (tp : BitVec 64) (e : BitVec 32) (len : Nat) (s0 sf : State) :
    (heapAllocatorMmapReserveSpec tp e len).onOom () s0 sf =
      ⌜sf.fs = s0.fs ∧ sf.trace = s0.trace ∧ sf.sigActions = s0.sigActions ∧
        sf.mem.perm = s0.mem.perm ∧ sf.physMemAvail = s0.physMemAvail ∧
        MallocngMappedDelta 0 0 s0.mem sf.mem ∧
        ¬ MallocngHasGap sf.mem (pageAlignUp len)⌝ := rfl
example (tp addr : BitVec 64) (e : BitVec 32) (bs : List (BitVec 8))
    (len : Nat) (s0 sf : State) :
    (heapAllocatorMmapDecommitSpec tp addr e bs len).onOom () s0 sf = ⌜False⌝ := rfl

example [RlpHeapPlaced] (s : State) (hint : BitVec 64) (prot : BitVec 32)
    (len : Nat) (hc : alloyRlpHeapMultiLib.CodeLoaded heapMpl s.mem)
    (hp : s.pc = heapPl55.base) (hr : s.status = .Running) (hs : s.spAligned = true)
    (h0 : s.readReg64 .x0 = hint) (h1 : (s.readReg64 .x1).toNat = len)
    (h2 : s.readReg32 .x2 = prot) (h3 : s.readReg32 .x3 = 0x22#32)
    (h5 : s.readReg64 .x5 = 0#64) (hm : len ≤ 2^63 - 2) :
    SepWP (heapPC55.rebase heapPl55.base (fun _ => none)) (heapPl55.base + 76#64)
      s (stackFrame s 64)
      (sepPost (fun sf =>
        HeapAllocSvcState sf ∧ sf.readReg64 .x0 = hint ∧
        (sf.readReg64 .x1).toNat = len ∧ sf.readReg64 .x2 = prot.signExtend 64 ∧
        sf.readReg64 .x3 = 0x22#64 ∧
        sf.readReg64 .x4 = (s.readReg32 .x4).signExtend 64 ∧
        sf.readReg64 .x5 = 0#64 ∧ sf.sp = s.sp - 64#64 ∧
        sf.mem.perm = s.mem.perm ∧ sf.physMemAvail = s.physMemAvail)
        (((s.sp - 64#64) ↦₆₄ s.readReg64 .fp) ∗
          ((s.sp - 56#64) ↦₆₄ s.readReg64 .lr) ∗
          ((s.sp - 48#64) ↦₆₄ s.readReg64 .x19) ∗
          ((s.sp - 40#64) ↦₆₄ s.readReg64 .x20) ∗
          ((s.sp - 32#64) ↦₆₄ s.readReg64 .x21) ∗
          ((s.sp - 24#64) ↦₆₄ s.readReg64 .x22) ∗ memRegion (s.sp - 16#64) 16)) :=
  heapAllocator_mmap_toSvc s hint prot len hc hp hr hs h0 h1 h2 h3 h5 hm

example (s0 sf : State) (base : BitVec 64) (len : Nat)
    (hp : sf.mem.perm = (((s0.mem.unmapNonFrozen base len).mapZero base len).setPermNonFrozen
      base len Perm.protNone).perm) :
    HeapRwUpgrade s0.mem sf.mem [] := heapAllocator_mmapDecommit_upgrade hp []

end CaseStudies.AlloyRlp.Testing
