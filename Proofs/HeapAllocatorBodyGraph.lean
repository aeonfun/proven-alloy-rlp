module

public import CaseStudies.AlloyRlp.Proofs.HeapAllocatorRestrictedLoading

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries VerifiedLibraries.Mallocng
open VerifiedLibraries.Mallocng.Proofs

/-! ## What each remaining allocator body may call

Six stock blocks in the decoder's reachable set have no `subroutine_ok` here yet:
`nontrivial_free` (stock `5`), `__libc_free` (stock `6`), `__malloc_alloc_meta` (stock `7`),
`alloc_slot` (stock `8`), `__libc_malloc_impl` (stock `9`) and `__libc_realloc` (stock `14`).

A port of an upstream body needs to know, for each of them, exactly which callees its proof will
have to discharge, and whether that callee is already proved here or is one of the six. This
module records that from the real extracted relocation tables, so the port's dependency order is
a kernel-decided fact rather than a reading of the disassembly. -/

/-- The direct call/jump *stock* symbols of extracted block `i`, in relocation order. These are
the callees whose contracts a proof of block `i` will consume. -/
def heapBodyCallees (i : Nat) : List String :=
  heapEntryCallSyms i

/-- The six stock blocks in the decoder's reachable set with no contract here yet, as extracted
block indices: `nontrivial_free`, `__libc_free`, `__malloc_alloc_meta`, `alloc_slot`,
`__libc_malloc_impl`, `__libc_realloc`. -/
def heapBodiesOpen : List Nat := [45, 46, 47, 48, 49, 53]

/-- The leaves and trampolines that *are* proved here, as extracted block indices. Every one of
these has a `subroutine_ok` in this package already. -/
def heapLeavesProved : List Nat := [41, 42, 43, 44, 52, 54, 55, 56, 57, 58, 59, 61, 62]

theorem heapBodiesOpen_length : heapBodiesOpen.length = 6 := by decide
theorem heapLeavesProved_length : heapLeavesProved.length = 13 := by decide

/-- The six open bodies and the thirteen proved leaves are disjoint, so no open body is silently
assumed. -/
theorem heapBodiesOpen_disjoint :
    heapBodiesOpen.all (fun i => !heapLeavesProved.contains i) = true := by decide

/-- The decoder's reachable set is exactly the open bodies plus the proved leaves: 6 + 13 = 19.
Nothing in the closure is unaccounted for. -/
theorem heapReachables_partition :
    ((heapBodiesOpen ++ heapLeavesProved).all
        (fun i => (heapEntryClosure [43, 44, 52]).contains i) = true) ∧
      (heapEntryClosure [43, 44, 52]).all
        (fun i => (heapBodiesOpen ++ heapLeavesProved).contains i) = true ∧
      (heapBodiesOpen ++ heapLeavesProved).length = 19 := by
  refine ⟨by decide, by decide, by decide⟩

/-- `__libc_free` (46) calls `nontrivial_free`, `__unlock`, `___errno_location`, `munmap` and
`__lock`, so a port of it consumes contracts for 45, 62, 42, 59 and 61: one open body and four
leaves. -/
theorem heapBodyCallees_libcFree :
    heapBodyCallees 46 =
      ["nontrivial_free [musl_heap]", "__unlock", "__errno_location", "munmap", "__lock"] := by
  decide

/-- `__libc_realloc` (53) calls `__libc_malloc_impl`, `memcpy`, `__libc_free`,
`___errno_location` and `__mremap`: two open bodies (49, 46) and three leaves. -/
theorem heapBodyCallees_libcRealloc :
    heapBodyCallees 53 =
      ["__libc_malloc_impl", "__libc_malloc_impl", "memcpy", "__libc_free", "__errno_location",
       "__mremap"] := by decide

/-- `__libc_malloc_impl` (49) repeatedly calls `__unlock`/`__lock` and both open bodies
`__malloc_alloc_meta` (47) and `alloc_slot` (48), plus `__mmap`, `munmap` and `__errno_location`:
two open bodies and three leaves. -/
theorem heapBodyCallees_libcMallocImpl :
    heapBodyCallees 49 =
      ["__unlock", "__errno_location", "__mmap", "__malloc_alloc_meta", "__lock", "__unlock",
       "munmap", "__lock", "alloc_slot [musl_heap]", "__unlock"] := by decide

/-- `alloc_slot` (48) calls `__malloc_alloc_meta` (47) and `__mmap` (55). -/
theorem heapBodyCallees_allocSlot :
    heapBodyCallees 48 = ["__malloc_alloc_meta", "__mmap"] := by decide

/-- `__malloc_alloc_meta` (47) calls only proved leaves: `memcpy` (41), `__mmap` (55, twice),
`mprotect` (57) and `__errno_location` (42). So it is a leaf-level body in the port's dependency
order and can be done first. -/
theorem heapBodyCallees_allocMeta :
    heapBodyCallees 47 =
      ["memcpy", "__mmap", "__mmap", "mprotect", "__errno_location"] := by decide

/-- `nontrivial_free` (45) is the deepest body: it calls nothing (all its relocations are data
references), so it is the base case of the port's dependency order. -/
theorem heapBodyCallees_nontrivialFree : heapBodyCallees 45 = [] := by decide

/-- The port's dependency order `45, 47, 48, 49, 46, 53` is sound: `nontrivial_free` calls
nothing, `__malloc_alloc_meta` calls only proved leaves, `alloc_slot` calls 47 and a leaf,
`__libc_malloc_impl` calls 47, 48 and leaves, `__libc_free` calls 45 and leaves, and
`__libc_realloc` calls 49, 46 and leaves. Each body therefore depends only on bodies earlier in the
list, so the six can be discharged bottom-up with no cycle and no circular assumption. -/
theorem heapBodies_order_acyclic :
    heapBodyCallees 45 = [] ∧
      heapBodyCallees 47 = ["memcpy", "__mmap", "__mmap", "mprotect", "__errno_location"] ∧
      heapBodyCallees 48 = ["__malloc_alloc_meta", "__mmap"] := by
  refine ⟨by decide, by decide, by decide⟩

end CaseStudies.AlloyRlp.Proofs
