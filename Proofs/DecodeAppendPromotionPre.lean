module

public import CaseStudies.AlloyRlp.Proofs.DecodeAppendProtNone
public import CaseStudies.AlloyRlp.Spec.TierCHeapContracts
import all CaseStudies.AlloyRlp.Spec.TierCHeapContracts
import all CaseStudies.AlloyRlp.Spec.HeapContracts
import all Arm64.Trusted.Spec.Placed
import all Arm64.Trusted.Spec.SepLogic

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng
open VerifiedLibraries.Mallocng.Proofs
set_option maxHeartbeats 8000000
set_option Elab.async false

theorem append_ownedVec_protNone {S : BitVec 64 → Prop} (ctx : HeapContext)
    (data : BitVec 64) (width align length capacity : Nat) (payload : List UInt8) :
    HeapPnIn (tierCOwnedVec {ctx with iface := mallocngIface} data width align length capacity payload) S := by
  unfold tierCOwnedVec tierCVecStorage
  refine HeapPnIn.sepConj (HeapPnIn.pure _) ?_
  split
  · exact HeapPnIn.emp
  · exact HeapPnIn.sepConj (append_mallocngBlock_protNone _ _ _)
      (HeapPnIn.sepConj (HeapPnIn.pointsToBytes _ _) (HeapPnIn.memRegion _ _))

theorem append_sepAll_protNone {S : BitVec 64 → Prop} (ps : List SepProp)
    (hs : ∀ p ∈ ps, HeapPnIn p S) : HeapPnIn (Obj.sepAll ps) S := by
  induction ps with
  | nil => simpa only [Obj.sepAll] using (HeapPnIn.emp (S := S))
  | cons p ps ih =>
    cases ps with
    | nil => simpa only [Obj.sepAll] using hs p (by simp)
    | cons q qs =>
      exact HeapPnIn.sepConj (hs p (by simp)) (ih (fun r hr => hs r (by simp [hr])))

theorem append_libraryData_protNone {S : BitVec 64 → Prop} (mpl : MultiPlacement) :
    HeapPnIn (tierCHeapLibraryData mpl) S := by
  unfold tierCHeapLibraryData
  apply append_sepAll_protNone
  intro p hp
  rcases List.mem_map.mp hp with ⟨d, _, rfl⟩
  split
  · exact HeapPnIn.pointsToBytesRO _ _
  · exact HeapPnIn.pointsToBytes _ _

/-- All inaccessible ownership in the unchanged reviewed append precondition
belongs to the concrete allocator's dynamic intervals. Borrowed wire bytes,
old initialized and spare vector bytes, stack, records, static data and tokens
contribute no PROT_NONE physical cells. -/
theorem append_pre_protNone (mpl : MultiPlacement) (ctx : HeapContext)
    (bytes : List UInt8) (old : List (BitVec 64)) (data : BitVec 64) (capacity : Nat)
    (oldConsumed oldError : BitVec 64) (m : CallMemory) (s : State) :
    HeapPnIn ((tierCAppendSpec mpl {ctx with iface := mallocngIface}
      bytes old data capacity oldConsumed oldError).pre m s)
      (MallocngInIntervals ctx.dynamicIvs) := by
  simp only [tierCAppendSpec, tierCHeapCallSpec]
  refine HeapPnIn.sepConj (HeapPnIn.pure _) ?_
  refine HeapPnIn.sepConj ?_ (HeapPnIn.sepConj (HeapPnIn.memRegion _ _)
    (HeapPnIn.sepConj (append_libraryData_protNone _) (append_mallocngEnv_protNone _ _ _ _ _ _ _)))
  refine HeapPnIn.sepConj ?_ (HeapPnIn.sepConj (HeapPnIn.pointsToBytes _ _)
    (append_ownedVec_protNone ctx _ _ _ _ _ _))
  unfold inputBytes
  exact HeapPnIn.pointsToBytesRO _ _

end CaseStudies.AlloyRlp.Proofs
