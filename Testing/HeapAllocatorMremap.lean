module

import CaseStudies.AlloyRlp.Proofs.HeapAllocatorMremap

namespace CaseStudies.AlloyRlp.Testing
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng
open CaseStudies.AlloyRlp.Proofs

/- Independent original-object offsets:112-byte wrapper frame, saved X19
and vararg X4, size guard, SVC, both real BLs and common epilogue. -/
example : heapLib58.text.code.length = 144 ∧
    heapLib58.text.wordAt 0 = 0xa9b97bfd#32 ∧
    heapLib58.text.wordAt 8 = 0xf9000bf3#32 ∧
    heapLib58.text.wordAt 16 = 0xf90037e4#32 := by decide
example : heapLib58.text.wordAt 20 = 0xb27ff7e3#32 ∧
    heapLib58.text.wordAt 28 = 0x54000148#32 ∧
    heapLib58.text.wordAt 40 = 0x93407e63#32 ∧
    heapLib58.text.wordAt 44 = 0xd2801b08#32 ∧
    heapLib58.text.wordAt 48 = 0xd4000001#32 := by decide
example : heapLib58.text.wordAt 56 = 0xf9400bf3#32 ∧
    heapLib58.text.wordAt 60 = 0xa8c77bfd#32 ∧
    heapLib58.text.wordAt 64 = 0xd65f03c0#32 := by decide
example : heapLib58.text.relocs =
    [{ off := 52, kind := .call26, sym := "__syscall_ret" },
     { off := 68, kind := .call26, sym := "__errno_location" },
     { off := 100, kind := .call26, sym := "__vm_wait" }] := by decide
example : lookupBlockSym "__mremap" alloyRlpHeapMultiLib.blocks = some (58, 0) ∧
    lookupBlockSym "mremap" alloyRlpHeapMultiLib.blocks = some (58, 0) := by decide

/- W3=1 is sufficient: incoming upper flag bits do not survive SXTW.
Oversized requests are rejected before the syscall, at the real signed limit. -/
example : ((0xdeadbeef00000001#64).truncate 32).signExtend 64 = 1#64 ∧
    ((0xdeadbeef80000001#64).truncate 32).signExtend 64 ≠ 1#64 := by decide
example : (0x7ffffffffffffffe#64).ult 0x7fffffffffffffff#64 = true ∧
    (0x7ffffffffffffffe#64).ult 0x7ffffffffffffffe#64 = false := by decide

private def remapRequest (fail : Bool) (oldLen newRaw physical : Nat) : State :=
  { ((((({} : State).writeReg64 .x8 216).writeReg64 .x0 65536).writeReg64 .x1
        (BitVec.ofNat 64 oldLen)).writeReg64 .x2 (BitVec.ofNat 64 newRaw)).writeReg64 .x3 1 with
    mem := (Memory.empty.mapZero 65536 oldLen).write32 65536 0x78563412
    oracle := { ({} : Oracle) with mmap := fun _ => 131072, mremapFail := fun _ => fail }
    physMemAvail := physical }

/- Real standard-handler move at the tight physical frontier: reclamation of
the old page makes exactly8192 bytes available, not merely the initial4096.
Payload preservation, zero extension, source release and oracle use checked. -/
set_option maxRecDepth 1000000 in
example : (Syscall.standard (remapRequest false 4096 4097 4096)).status = .Running ∧
    (Syscall.standard (remapRequest false 4096 4097 4096)).readReg64 .x0 = 131072 ∧
    (Syscall.standard (remapRequest false 4096 4097 4096)).physMemAvail = 0 ∧
    (Syscall.standard (remapRequest false 4096 4097 4096)).mem.read32 131072 = 0x78563412 ∧
    (Syscall.standard (remapRequest false 4096 4097 4096)).mem.read8 135168 = 0 ∧
    (Syscall.standard (remapRequest false 4096 4097 4096)).mem.perm 139263 = some Perm.rw ∧
    (Syscall.standard (remapRequest false 4096 4097 4096)).mem.perm 65536 = none ∧
    (Syscall.standard (remapRequest false 4096 4097 4096)).oracleIdx = 1 := by decide

set_option maxRecDepth 1000000 in
example : (Syscall.standard (remapRequest false 4096 4097 4095)).status = .OutOfMemory ∧
    (Syscall.standard (remapRequest false 4096 4097 4095)).physMemAvail = 4095 ∧
    (Syscall.standard (remapRequest false 4096 4097 4095)).mem.read32 65536 = 0x78563412 ∧
    (Syscall.standard (remapRequest false 4096 4097 4095)).oracleIdx = 0 := by decide

/- Recoverable -ENOMEM is not a physical OOM and retains the original bytes,
even when available physical memory would not suffice for the move. -/
set_option maxRecDepth 1000000 in
example : (Syscall.standard (remapRequest true 4096 4097 0)).status = .Running ∧
    (Syscall.standard (remapRequest true 4096 4097 0)).readReg64 .x0 = -12#64 ∧
    (Syscall.standard (remapRequest true 4096 4097 0)).physMemAvail = 0 ∧
    (Syscall.standard (remapRequest true 4096 4097 0)).mem.read32 65536 = 0x78563412 ∧
    (Syscall.standard (remapRequest true 4096 4097 0)).oracleIdx = 1 := by decide

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 800000 in
example : (Syscall.standard (remapRequest false 8192 1 0)).status = .Running ∧
    (Syscall.standard (remapRequest false 8192 1 0)).physMemAvail = 4096 ∧
    (Syscall.standard (remapRequest false 8192 1 0)).mem.read32 131072 = 0x78563412 ∧
    (Syscall.standard (remapRequest false 8192 1 0)).mem.perm 135168 = none ∧
    (Syscall.standard (remapRequest false 8192 1 0)).mem.perm 73727 = none := by decide

/- The whole real wrapper, not just an oracle or syscall model, composes on
the actual libc-realloc caller program under the original loading premise. -/
example [RlpHeapPlaced] (tp addr : BitVec 64) (errnoVal : BitVec 32)
    (bs : List (BitVec 8)) (oldLen newLen : Nat)
    (hb : bs.length = oldLen) (hp : 0 < oldLen) (hl : 4096 ∣ oldLen)
    (ha : 4096 ∣ addr.toNat) (hf : addr.toNat + oldLen ≤ 2^48)
    (hn : 0 < newLen) :
    subroutine_ok (alloyRlpHeapMultiLib.blockProgram heapMpl 53) heapPl58.base
      (alloyRlpHeapMultiLib.withCodeLoaded heapMpl
        (heapAllocatorMremapSpec tp addr errnoVal bs oldLen newLen)) :=
  alloyRlpHeapMultiLib.subroutine_ok_of_block (j := 58) (by decide)
    (heapAllocator_mremap_ok tp addr errnoVal bs oldLen newLen hb hp hl ha hf hn)

/- The OOM result counts reclaimed old bytes. No weakened physical limit or
new allocator-interface resource assumption is smuggled into the contract. -/
example (tp addr : BitVec 64) (errnoVal : BitVec 32) (bs : List (BitVec 8))
    (oldLen newRaw : Nat) (s0 sf : State) :
    (heapAllocatorMremapSpec tp addr errnoVal bs oldLen newRaw).onOom () s0 sf =
      ⌜sf.fs = s0.fs ∧ sf.trace = s0.trace ∧ sf.sigActions = s0.sigActions ∧
        sf.mem.perm = s0.mem.perm ∧ MallocngMappedDelta 0 0 s0.mem sf.mem ∧
        sf.physMemAvail + oldLen < pageAlignUp newRaw⌝ := rfl

end CaseStudies.AlloyRlp.Testing
