module

public import CaseStudies.AlloyRlp.Proofs.HeapAllocatorCarriedFetch

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries VerifiedLibraries.Mallocng
open VerifiedLibraries.Mallocng.Proofs

/-! ## The carried table's symbol resolution, under the carried class

The upstream `PlacedCode` derives `resolve_bXX`/`fnAddr_bXX` simp lemmas from the ambient class so
that the body proofs' `wp_norm` can turn a relocation target into `mbase bXX` without unfolding the
symbol tables. The carried mirror needs the same lemma family at the carried indices; each is a
`lookupBlockSym` computation on the real carried table, so every one is a kernel-decided fact.

`calloc` (2), `__malloc_allzerop` (10) and `memset` (21) are deliberately absent: those three are
the blocks the extraction does not carry, and the carried table stores them as empty placeholders,
so they resolve through the external map `ρ` rather than to a block base. They are not used by the
decoder's reachable set, and no lemma here pretends otherwise. -/


/-- The carried table resolves `__errno_location` to stock block `0`'s base. -/
@[simp, arm64_norm, wp_norm] theorem heapCarried_resolve___errno_location [HeapAllocatorCarriedPlacement] :
    heapAllocatorCarried.resolve cmpl "__errno_location" = cbase 0 := by
  have hlook : lookupBlockSym "__errno_location" heapAllocatorCarried.blocks = some (0, 0) := by decide
  simp only [MultiPlacedLib.resolve, hlook]
  exact BitVec.add_zero _

/-- The carried table resolves `___errno_location` to stock block `0`'s base. -/
@[simp, arm64_norm, wp_norm] theorem heapCarried_resolve____errno_location [HeapAllocatorCarriedPlacement] :
    heapAllocatorCarried.resolve cmpl "___errno_location" = cbase 0 := by
  have hlook : lookupBlockSym "___errno_location" heapAllocatorCarried.blocks = some (0, 0) := by decide
  simp only [MultiPlacedLib.resolve, hlook]
  exact BitVec.add_zero _

/-- The carried table resolves `__syscall_ret` to stock block `1`'s base. -/
@[simp, arm64_norm, wp_norm] theorem heapCarried_resolve___syscall_ret [HeapAllocatorCarriedPlacement] :
    heapAllocatorCarried.resolve cmpl "__syscall_ret" = cbase 1 := by
  have hlook : lookupBlockSym "__syscall_ret" heapAllocatorCarried.blocks = some (1, 0) := by decide
  simp only [MultiPlacedLib.resolve, hlook]
  exact BitVec.add_zero _

/-- The carried table resolves `free` to stock block `3`'s base. -/
@[simp, arm64_norm, wp_norm] theorem heapCarried_resolve_free [HeapAllocatorCarriedPlacement] :
    heapAllocatorCarried.resolve cmpl "free" = cbase 3 := by
  have hlook : lookupBlockSym "free" heapAllocatorCarried.blocks = some (3, 0) := by decide
  simp only [MultiPlacedLib.resolve, hlook]
  exact BitVec.add_zero _

/-- The carried table resolves `default_malloc` to stock block `4`'s base. -/
@[simp, arm64_norm, wp_norm] theorem heapCarried_resolve_default_malloc [HeapAllocatorCarriedPlacement] :
    heapAllocatorCarried.resolve cmpl "default_malloc" = cbase 4 := by
  have hlook : lookupBlockSym "default_malloc" heapAllocatorCarried.blocks = some (4, 0) := by decide
  simp only [MultiPlacedLib.resolve, hlook]
  exact BitVec.add_zero _

/-- The carried table resolves `malloc` to stock block `4`'s base. -/
@[simp, arm64_norm, wp_norm] theorem heapCarried_resolve_malloc [HeapAllocatorCarriedPlacement] :
    heapAllocatorCarried.resolve cmpl "malloc" = cbase 4 := by
  have hlook : lookupBlockSym "malloc" heapAllocatorCarried.blocks = some (4, 0) := by decide
  simp only [MultiPlacedLib.resolve, hlook]
  exact BitVec.add_zero _

/-- The carried table resolves `__libc_malloc` to stock block `4`'s base. -/
@[simp, arm64_norm, wp_norm] theorem heapCarried_resolve___libc_malloc [HeapAllocatorCarriedPlacement] :
    heapAllocatorCarried.resolve cmpl "__libc_malloc" = cbase 4 := by
  have hlook : lookupBlockSym "__libc_malloc" heapAllocatorCarried.blocks = some (4, 0) := by decide
  simp only [MultiPlacedLib.resolve, hlook]
  exact BitVec.add_zero _

/-- The carried table resolves `nontrivial_free` to stock block `5`'s base. -/
@[simp, arm64_norm, wp_norm] theorem heapCarried_resolve_nontrivial_free [HeapAllocatorCarriedPlacement] :
    heapAllocatorCarried.resolve cmpl "nontrivial_free" = cbase 5 := by
  have hlook : lookupBlockSym "nontrivial_free" heapAllocatorCarried.blocks = some (5, 0) := by decide
  simp only [MultiPlacedLib.resolve, hlook]
  exact BitVec.add_zero _

/-- The carried table resolves `__libc_free` to stock block `6`'s base. -/
@[simp, arm64_norm, wp_norm] theorem heapCarried_resolve___libc_free [HeapAllocatorCarriedPlacement] :
    heapAllocatorCarried.resolve cmpl "__libc_free" = cbase 6 := by
  have hlook : lookupBlockSym "__libc_free" heapAllocatorCarried.blocks = some (6, 0) := by decide
  simp only [MultiPlacedLib.resolve, hlook]
  exact BitVec.add_zero _

/-- The carried table resolves `__malloc_alloc_meta` to stock block `7`'s base. -/
@[simp, arm64_norm, wp_norm] theorem heapCarried_resolve___malloc_alloc_meta [HeapAllocatorCarriedPlacement] :
    heapAllocatorCarried.resolve cmpl "__malloc_alloc_meta" = cbase 7 := by
  have hlook : lookupBlockSym "__malloc_alloc_meta" heapAllocatorCarried.blocks = some (7, 0) := by decide
  simp only [MultiPlacedLib.resolve, hlook]
  exact BitVec.add_zero _

/-- The carried table resolves `alloc_slot` to stock block `8`'s base. -/
@[simp, arm64_norm, wp_norm] theorem heapCarried_resolve_alloc_slot [HeapAllocatorCarriedPlacement] :
    heapAllocatorCarried.resolve cmpl "alloc_slot" = cbase 8 := by
  have hlook : lookupBlockSym "alloc_slot" heapAllocatorCarried.blocks = some (8, 0) := by decide
  simp only [MultiPlacedLib.resolve, hlook]
  exact BitVec.add_zero _

/-- The carried table resolves `__libc_malloc_impl` to stock block `9`'s base. -/
@[simp, arm64_norm, wp_norm] theorem heapCarried_resolve___libc_malloc_impl [HeapAllocatorCarriedPlacement] :
    heapAllocatorCarried.resolve cmpl "__libc_malloc_impl" = cbase 9 := by
  have hlook : lookupBlockSym "__libc_malloc_impl" heapAllocatorCarried.blocks = some (9, 0) := by decide
  simp only [MultiPlacedLib.resolve, hlook]
  exact BitVec.add_zero _

/-- The carried table resolves `posix_memalign` to stock block `11`'s base. -/
@[simp, arm64_norm, wp_norm] theorem heapCarried_resolve_posix_memalign [HeapAllocatorCarriedPlacement] :
    heapAllocatorCarried.resolve cmpl "posix_memalign" = cbase 11 := by
  have hlook : lookupBlockSym "posix_memalign" heapAllocatorCarried.blocks = some (11, 0) := by decide
  simp only [MultiPlacedLib.resolve, hlook]
  exact BitVec.add_zero _

/-- The carried table resolves `aligned_alloc` to stock block `12`'s base. -/
@[simp, arm64_norm, wp_norm] theorem heapCarried_resolve_aligned_alloc [HeapAllocatorCarriedPlacement] :
    heapAllocatorCarried.resolve cmpl "aligned_alloc" = cbase 12 := by
  have hlook : lookupBlockSym "aligned_alloc" heapAllocatorCarried.blocks = some (12, 0) := by decide
  simp only [MultiPlacedLib.resolve, hlook]
  exact BitVec.add_zero _

/-- The carried table resolves `realloc` to stock block `13`'s base. -/
@[simp, arm64_norm, wp_norm] theorem heapCarried_resolve_realloc [HeapAllocatorCarriedPlacement] :
    heapAllocatorCarried.resolve cmpl "realloc" = cbase 13 := by
  have hlook : lookupBlockSym "realloc" heapAllocatorCarried.blocks = some (13, 0) := by decide
  simp only [MultiPlacedLib.resolve, hlook]
  exact BitVec.add_zero _

/-- The carried table resolves `__libc_realloc` to stock block `14`'s base. -/
@[simp, arm64_norm, wp_norm] theorem heapCarried_resolve___libc_realloc [HeapAllocatorCarriedPlacement] :
    heapAllocatorCarried.resolve cmpl "__libc_realloc" = cbase 14 := by
  have hlook : lookupBlockSym "__libc_realloc" heapAllocatorCarried.blocks = some (14, 0) := by decide
  simp only [MultiPlacedLib.resolve, hlook]
  exact BitVec.add_zero _

/-- The carried table resolves `__vm_wait` to stock block `15`'s base. -/
@[simp, arm64_norm, wp_norm] theorem heapCarried_resolve___vm_wait [HeapAllocatorCarriedPlacement] :
    heapAllocatorCarried.resolve cmpl "__vm_wait" = cbase 15 := by
  have hlook : lookupBlockSym "__vm_wait" heapAllocatorCarried.blocks = some (15, 0) := by decide
  simp only [MultiPlacedLib.resolve, hlook]
  exact BitVec.add_zero _

/-- The carried table resolves `__mmap` to stock block `16`'s base. -/
@[simp, arm64_norm, wp_norm] theorem heapCarried_resolve___mmap [HeapAllocatorCarriedPlacement] :
    heapAllocatorCarried.resolve cmpl "__mmap" = cbase 16 := by
  have hlook : lookupBlockSym "__mmap" heapAllocatorCarried.blocks = some (16, 0) := by decide
  simp only [MultiPlacedLib.resolve, hlook]
  exact BitVec.add_zero _

/-- The carried table resolves `mmap` to stock block `16`'s base. -/
@[simp, arm64_norm, wp_norm] theorem heapCarried_resolve_mmap [HeapAllocatorCarriedPlacement] :
    heapAllocatorCarried.resolve cmpl "mmap" = cbase 16 := by
  have hlook : lookupBlockSym "mmap" heapAllocatorCarried.blocks = some (16, 0) := by decide
  simp only [MultiPlacedLib.resolve, hlook]
  exact BitVec.add_zero _

/-- The carried table resolves `mmap64` to stock block `16`'s base. -/
@[simp, arm64_norm, wp_norm] theorem heapCarried_resolve_mmap64 [HeapAllocatorCarriedPlacement] :
    heapAllocatorCarried.resolve cmpl "mmap64" = cbase 16 := by
  have hlook : lookupBlockSym "mmap64" heapAllocatorCarried.blocks = some (16, 0) := by decide
  simp only [MultiPlacedLib.resolve, hlook]
  exact BitVec.add_zero _

/-- The carried table resolves `__mprotect` to stock block `17`'s base. -/
@[simp, arm64_norm, wp_norm] theorem heapCarried_resolve___mprotect [HeapAllocatorCarriedPlacement] :
    heapAllocatorCarried.resolve cmpl "__mprotect" = cbase 17 := by
  have hlook : lookupBlockSym "__mprotect" heapAllocatorCarried.blocks = some (17, 0) := by decide
  simp only [MultiPlacedLib.resolve, hlook]
  exact BitVec.add_zero _

/-- The carried table resolves `mprotect` to stock block `17`'s base. -/
@[simp, arm64_norm, wp_norm] theorem heapCarried_resolve_mprotect [HeapAllocatorCarriedPlacement] :
    heapAllocatorCarried.resolve cmpl "mprotect" = cbase 17 := by
  have hlook : lookupBlockSym "mprotect" heapAllocatorCarried.blocks = some (17, 0) := by decide
  simp only [MultiPlacedLib.resolve, hlook]
  exact BitVec.add_zero _

/-- The carried table resolves `__mremap` to stock block `18`'s base. -/
@[simp, arm64_norm, wp_norm] theorem heapCarried_resolve___mremap [HeapAllocatorCarriedPlacement] :
    heapAllocatorCarried.resolve cmpl "__mremap" = cbase 18 := by
  have hlook : lookupBlockSym "__mremap" heapAllocatorCarried.blocks = some (18, 0) := by decide
  simp only [MultiPlacedLib.resolve, hlook]
  exact BitVec.add_zero _

/-- The carried table resolves `mremap` to stock block `18`'s base. -/
@[simp, arm64_norm, wp_norm] theorem heapCarried_resolve_mremap [HeapAllocatorCarriedPlacement] :
    heapAllocatorCarried.resolve cmpl "mremap" = cbase 18 := by
  have hlook : lookupBlockSym "mremap" heapAllocatorCarried.blocks = some (18, 0) := by decide
  simp only [MultiPlacedLib.resolve, hlook]
  exact BitVec.add_zero _

/-- The carried table resolves `__munmap` to stock block `19`'s base. -/
@[simp, arm64_norm, wp_norm] theorem heapCarried_resolve___munmap [HeapAllocatorCarriedPlacement] :
    heapAllocatorCarried.resolve cmpl "__munmap" = cbase 19 := by
  have hlook : lookupBlockSym "__munmap" heapAllocatorCarried.blocks = some (19, 0) := by decide
  simp only [MultiPlacedLib.resolve, hlook]
  exact BitVec.add_zero _

/-- The carried table resolves `munmap` to stock block `19`'s base. -/
@[simp, arm64_norm, wp_norm] theorem heapCarried_resolve_munmap [HeapAllocatorCarriedPlacement] :
    heapAllocatorCarried.resolve cmpl "munmap" = cbase 19 := by
  have hlook : lookupBlockSym "munmap" heapAllocatorCarried.blocks = some (19, 0) := by decide
  simp only [MultiPlacedLib.resolve, hlook]
  exact BitVec.add_zero _

/-- The carried table resolves `memcpy` to stock block `20`'s base. -/
@[simp, arm64_norm, wp_norm] theorem heapCarried_resolve_memcpy [HeapAllocatorCarriedPlacement] :
    heapAllocatorCarried.resolve cmpl "memcpy" = cbase 20 := by
  have hlook : lookupBlockSym "memcpy" heapAllocatorCarried.blocks = some (20, 0) := by decide
  simp only [MultiPlacedLib.resolve, hlook]
  exact BitVec.add_zero _

/-- The carried table resolves `__lock` to stock block `22`'s base. -/
@[simp, arm64_norm, wp_norm] theorem heapCarried_resolve___lock [HeapAllocatorCarriedPlacement] :
    heapAllocatorCarried.resolve cmpl "__lock" = cbase 22 := by
  have hlook : lookupBlockSym "__lock" heapAllocatorCarried.blocks = some (22, 0) := by decide
  simp only [MultiPlacedLib.resolve, hlook]
  exact BitVec.add_zero _

/-- The carried table resolves `__unlock` to stock block `23`'s base. -/
@[simp, arm64_norm, wp_norm] theorem heapCarried_resolve___unlock [HeapAllocatorCarriedPlacement] :
    heapAllocatorCarried.resolve cmpl "__unlock" = cbase 23 := by
  have hlook : lookupBlockSym "__unlock" heapAllocatorCarried.blocks = some (23, 0) := by decide
  simp only [MultiPlacedLib.resolve, hlook]
  exact BitVec.add_zero _

/-- The carried `fnAddr` of `__errno_location`. -/
@[simp, arm64_norm, wp_norm] theorem heapCarried_fnAddr___errno_location (mpl : MultiPlacement) :
    heapAllocatorCarried.fnAddr mpl "__errno_location" = mpl.base 0 := by
  have hlook : lookupBlockSym "__errno_location" heapAllocatorCarried.blocks = some (0, 0) := by decide
  simp only [MultiPlacedLib.fnAddr, hlook, BitVec.add_zero]

/-- The carried `fnAddr` of `__syscall_ret`. -/
@[simp, arm64_norm, wp_norm] theorem heapCarried_fnAddr___syscall_ret (mpl : MultiPlacement) :
    heapAllocatorCarried.fnAddr mpl "__syscall_ret" = mpl.base 1 := by
  have hlook : lookupBlockSym "__syscall_ret" heapAllocatorCarried.blocks = some (1, 0) := by decide
  simp only [MultiPlacedLib.fnAddr, hlook, BitVec.add_zero]

/-- The carried `fnAddr` of `free`. -/
@[simp, arm64_norm, wp_norm] theorem heapCarried_fnAddr_free (mpl : MultiPlacement) :
    heapAllocatorCarried.fnAddr mpl "free" = mpl.base 3 := by
  have hlook : lookupBlockSym "free" heapAllocatorCarried.blocks = some (3, 0) := by decide
  simp only [MultiPlacedLib.fnAddr, hlook, BitVec.add_zero]

/-- The carried `fnAddr` of `default_malloc`. -/
@[simp, arm64_norm, wp_norm] theorem heapCarried_fnAddr_default_malloc (mpl : MultiPlacement) :
    heapAllocatorCarried.fnAddr mpl "default_malloc" = mpl.base 4 := by
  have hlook : lookupBlockSym "default_malloc" heapAllocatorCarried.blocks = some (4, 0) := by decide
  simp only [MultiPlacedLib.fnAddr, hlook, BitVec.add_zero]

/-- The carried `fnAddr` of `nontrivial_free`. -/
@[simp, arm64_norm, wp_norm] theorem heapCarried_fnAddr_nontrivial_free (mpl : MultiPlacement) :
    heapAllocatorCarried.fnAddr mpl "nontrivial_free" = mpl.base 5 := by
  have hlook : lookupBlockSym "nontrivial_free" heapAllocatorCarried.blocks = some (5, 0) := by decide
  simp only [MultiPlacedLib.fnAddr, hlook, BitVec.add_zero]

/-- The carried `fnAddr` of `__libc_free`. -/
@[simp, arm64_norm, wp_norm] theorem heapCarried_fnAddr___libc_free (mpl : MultiPlacement) :
    heapAllocatorCarried.fnAddr mpl "__libc_free" = mpl.base 6 := by
  have hlook : lookupBlockSym "__libc_free" heapAllocatorCarried.blocks = some (6, 0) := by decide
  simp only [MultiPlacedLib.fnAddr, hlook, BitVec.add_zero]

/-- The carried `fnAddr` of `__malloc_alloc_meta`. -/
@[simp, arm64_norm, wp_norm] theorem heapCarried_fnAddr___malloc_alloc_meta (mpl : MultiPlacement) :
    heapAllocatorCarried.fnAddr mpl "__malloc_alloc_meta" = mpl.base 7 := by
  have hlook : lookupBlockSym "__malloc_alloc_meta" heapAllocatorCarried.blocks = some (7, 0) := by decide
  simp only [MultiPlacedLib.fnAddr, hlook, BitVec.add_zero]

/-- The carried `fnAddr` of `alloc_slot`. -/
@[simp, arm64_norm, wp_norm] theorem heapCarried_fnAddr_alloc_slot (mpl : MultiPlacement) :
    heapAllocatorCarried.fnAddr mpl "alloc_slot" = mpl.base 8 := by
  have hlook : lookupBlockSym "alloc_slot" heapAllocatorCarried.blocks = some (8, 0) := by decide
  simp only [MultiPlacedLib.fnAddr, hlook, BitVec.add_zero]

/-- The carried `fnAddr` of `__libc_malloc_impl`. -/
@[simp, arm64_norm, wp_norm] theorem heapCarried_fnAddr___libc_malloc_impl (mpl : MultiPlacement) :
    heapAllocatorCarried.fnAddr mpl "__libc_malloc_impl" = mpl.base 9 := by
  have hlook : lookupBlockSym "__libc_malloc_impl" heapAllocatorCarried.blocks = some (9, 0) := by decide
  simp only [MultiPlacedLib.fnAddr, hlook, BitVec.add_zero]

/-- The carried `fnAddr` of `posix_memalign`. -/
@[simp, arm64_norm, wp_norm] theorem heapCarried_fnAddr_posix_memalign (mpl : MultiPlacement) :
    heapAllocatorCarried.fnAddr mpl "posix_memalign" = mpl.base 11 := by
  have hlook : lookupBlockSym "posix_memalign" heapAllocatorCarried.blocks = some (11, 0) := by decide
  simp only [MultiPlacedLib.fnAddr, hlook, BitVec.add_zero]

/-- The carried `fnAddr` of `aligned_alloc`. -/
@[simp, arm64_norm, wp_norm] theorem heapCarried_fnAddr_aligned_alloc (mpl : MultiPlacement) :
    heapAllocatorCarried.fnAddr mpl "aligned_alloc" = mpl.base 12 := by
  have hlook : lookupBlockSym "aligned_alloc" heapAllocatorCarried.blocks = some (12, 0) := by decide
  simp only [MultiPlacedLib.fnAddr, hlook, BitVec.add_zero]

/-- The carried `fnAddr` of `realloc`. -/
@[simp, arm64_norm, wp_norm] theorem heapCarried_fnAddr_realloc (mpl : MultiPlacement) :
    heapAllocatorCarried.fnAddr mpl "realloc" = mpl.base 13 := by
  have hlook : lookupBlockSym "realloc" heapAllocatorCarried.blocks = some (13, 0) := by decide
  simp only [MultiPlacedLib.fnAddr, hlook, BitVec.add_zero]

/-- The carried `fnAddr` of `__libc_realloc`. -/
@[simp, arm64_norm, wp_norm] theorem heapCarried_fnAddr___libc_realloc (mpl : MultiPlacement) :
    heapAllocatorCarried.fnAddr mpl "__libc_realloc" = mpl.base 14 := by
  have hlook : lookupBlockSym "__libc_realloc" heapAllocatorCarried.blocks = some (14, 0) := by decide
  simp only [MultiPlacedLib.fnAddr, hlook, BitVec.add_zero]

/-- The carried `fnAddr` of `__vm_wait`. -/
@[simp, arm64_norm, wp_norm] theorem heapCarried_fnAddr___vm_wait (mpl : MultiPlacement) :
    heapAllocatorCarried.fnAddr mpl "__vm_wait" = mpl.base 15 := by
  have hlook : lookupBlockSym "__vm_wait" heapAllocatorCarried.blocks = some (15, 0) := by decide
  simp only [MultiPlacedLib.fnAddr, hlook, BitVec.add_zero]

/-- The carried `fnAddr` of `__mmap`. -/
@[simp, arm64_norm, wp_norm] theorem heapCarried_fnAddr___mmap (mpl : MultiPlacement) :
    heapAllocatorCarried.fnAddr mpl "__mmap" = mpl.base 16 := by
  have hlook : lookupBlockSym "__mmap" heapAllocatorCarried.blocks = some (16, 0) := by decide
  simp only [MultiPlacedLib.fnAddr, hlook, BitVec.add_zero]

/-- The carried `fnAddr` of `__mprotect`. -/
@[simp, arm64_norm, wp_norm] theorem heapCarried_fnAddr___mprotect (mpl : MultiPlacement) :
    heapAllocatorCarried.fnAddr mpl "__mprotect" = mpl.base 17 := by
  have hlook : lookupBlockSym "__mprotect" heapAllocatorCarried.blocks = some (17, 0) := by decide
  simp only [MultiPlacedLib.fnAddr, hlook, BitVec.add_zero]

/-- The carried `fnAddr` of `__mremap`. -/
@[simp, arm64_norm, wp_norm] theorem heapCarried_fnAddr___mremap (mpl : MultiPlacement) :
    heapAllocatorCarried.fnAddr mpl "__mremap" = mpl.base 18 := by
  have hlook : lookupBlockSym "__mremap" heapAllocatorCarried.blocks = some (18, 0) := by decide
  simp only [MultiPlacedLib.fnAddr, hlook, BitVec.add_zero]

/-- The carried `fnAddr` of `__munmap`. -/
@[simp, arm64_norm, wp_norm] theorem heapCarried_fnAddr___munmap (mpl : MultiPlacement) :
    heapAllocatorCarried.fnAddr mpl "__munmap" = mpl.base 19 := by
  have hlook : lookupBlockSym "__munmap" heapAllocatorCarried.blocks = some (19, 0) := by decide
  simp only [MultiPlacedLib.fnAddr, hlook, BitVec.add_zero]

/-- The carried `fnAddr` of `memcpy`. -/
@[simp, arm64_norm, wp_norm] theorem heapCarried_fnAddr_memcpy (mpl : MultiPlacement) :
    heapAllocatorCarried.fnAddr mpl "memcpy" = mpl.base 20 := by
  have hlook : lookupBlockSym "memcpy" heapAllocatorCarried.blocks = some (20, 0) := by decide
  simp only [MultiPlacedLib.fnAddr, hlook, BitVec.add_zero]

/-- The carried `fnAddr` of `__lock`. -/
@[simp, arm64_norm, wp_norm] theorem heapCarried_fnAddr___lock (mpl : MultiPlacement) :
    heapAllocatorCarried.fnAddr mpl "__lock" = mpl.base 22 := by
  have hlook : lookupBlockSym "__lock" heapAllocatorCarried.blocks = some (22, 0) := by decide
  simp only [MultiPlacedLib.fnAddr, hlook, BitVec.add_zero]

/-- The carried `fnAddr` of `__unlock`. -/
@[simp, arm64_norm, wp_norm] theorem heapCarried_fnAddr___unlock (mpl : MultiPlacement) :
    heapAllocatorCarried.fnAddr mpl "__unlock" = mpl.base 23 := by
  have hlook : lookupBlockSym "__unlock" heapAllocatorCarried.blocks = some (23, 0) := by decide
  simp only [MultiPlacedLib.fnAddr, hlook, BitVec.add_zero]

/-- The `resolve`/`ρ` bridges for the data symbols are declared in `HeapAllocatorCarriedPlaced`,
next to `caddrs`, so that every carried module sees them; see `heapCarried_resolve_ctx` there. -/

@[simp, arm64_norm, wp_norm] theorem heapCarried_ρ_libc [HeapAllocatorCarriedPlacement] :
    cmpl.ρ "__libc" = caddrs.libc := rfl

@[simp, arm64_norm, wp_norm] theorem heapCarried_ρ_lock [HeapAllocatorCarriedPlacement] :
    cmpl.ρ "__malloc_lock" = caddrs.lock := rfl

@[simp, arm64_norm, wp_norm] theorem heapCarried_ρ_size_classes
    [HeapAllocatorCarriedPlacement] :
    cmpl.ρ "__malloc_size_classes" = caddrs.sizeClasses := rfl

@[simp, arm64_norm, wp_norm] theorem heapCarried_ρ_debruijn4681
    [HeapAllocatorCarriedPlacement] :
    cmpl.ρ "debruijn32.4681" = caddrs.debruijnFree := rfl

@[simp, arm64_norm, wp_norm] theorem heapCarried_ρ_med_cnt_tab
    [HeapAllocatorCarriedPlacement] :
    cmpl.ρ "med_cnt_tab" = caddrs.medCntTab := rfl

@[simp, arm64_norm, wp_norm] theorem heapCarried_ρ_small_cnt_tab
    [HeapAllocatorCarriedPlacement] :
    cmpl.ρ "small_cnt_tab" = caddrs.smallCntTab := rfl

@[simp, arm64_norm, wp_norm] theorem heapCarried_ρ_debruijn5048
    [HeapAllocatorCarriedPlacement] :
    cmpl.ρ "debruijn32.5048" = caddrs.debruijnAlloc := rfl

@[simp, arm64_norm, wp_norm] theorem heapCarried_ρ_replaced
    [HeapAllocatorCarriedPlacement] :
    cmpl.ρ "__malloc_replaced" = caddrs.replaced := rfl

@[simp, arm64_norm, wp_norm] theorem heapCarried_ρ_aaReplaced
    [HeapAllocatorCarriedPlacement] :
    cmpl.ρ "__aligned_alloc_replaced" = caddrs.aaReplaced := rfl

/-- The three absent stock blocks resolve through the external map, not to a block base: the
carried table stores them as empty placeholders with no symbol table. -/
theorem heapCarried_resolve_absent [HeapAllocatorCarriedPlacement] (s : String)
    (h : s = "calloc" ∨ s = "__malloc_allzerop" ∨ s = "memset") :
    heapAllocatorCarried.resolve cmpl s = cmpl.ρ s := by
  rcases h with rfl | rfl | rfl
  · have hlook : lookupBlockSym "calloc" heapAllocatorCarried.blocks = none := by decide
    simp only [MultiPlacedLib.resolve, hlook]
  · have hlook : lookupBlockSym "__malloc_allzerop" heapAllocatorCarried.blocks = none := by
      decide
    simp only [MultiPlacedLib.resolve, hlook]
  · have hlook : lookupBlockSym "memset" heapAllocatorCarried.blocks = none := by decide
    simp only [MultiPlacedLib.resolve, hlook]

end CaseStudies.AlloyRlp.Proofs
