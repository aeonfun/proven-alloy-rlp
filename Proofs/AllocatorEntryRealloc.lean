module

/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

public import CaseStudies.AlloyRlp.Proofs.AllocatorEntryReallocImpl
import all CaseStudies.AlloyRlp.Proofs.AllocatorEntryReallocImpl
public import CaseStudies.AlloyRlp.Proofs.AllocatorEntryReallocMalloc
import all CaseStudies.AlloyRlp.Proofs.AllocatorEntryReallocMalloc

@[expose] public section

set_option maxHeartbeats 2000000

namespace CaseStudies.AlloyRlp.Proofs.AllocatorEntry
open Arm64 Arm64.Obj Arm64.CType ProofLib VerifiedLibraries.Mallocng
open VerifiedLibraries.Mallocng.Proofs
open CaseStudies.AlloyRlp.Proofs
open Realloc

/-- Exactly `AllocatorContract.realloc_ok` at a valid extracted placement.
The carried malloc proof discharges the 704-byte tight-K implementation
contract. Free, all realloc paths, the public wrapper, and restricted loading
are proved without any allocator behavior hypothesis. -/
theorem allocatorRealloc_ok_of_placeable {mpl : MultiPlacement}
    (hp : alloyRlpHeapMultiLib.Placeable mpl)
    (γ : GhostName) :
    subroutine_ok (VerifiedLibraries.mallocngLib.blockProgram (heapAllocatorSparsePlacement mpl) 13)
      ((heapAllocatorSparsePlacement mpl).base 13)
      (withStockCL mpl heapAllocatorStockIndices
        (ToBaseSpec.toSpec (allocatorReallocSpec mallocngIface Syscall.standard γ
          (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement mpl)))
          ((heapAllocatorSparsePlacement mpl).base 13))) := by
  letI : HeapAllocatorCarriedPlacement :=
    { mpl := heapAllocatorSparsePlacement mpl
      svc := Syscall.standard
      placeable := heapAllocatorCarried_placeable hp
      svcValid := mallocngSvcValid_standard }
  exact stockEntry_of_carried hp (by decide) (carried_realloc_entry_ok allocatorReallocMallocHyp_proved γ)

end CaseStudies.AlloyRlp.Proofs.AllocatorEntry
