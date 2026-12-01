module

public import CaseStudies.AlloyRlp.Proofs.AllocatorModelStateEquivalence
import all VerifiedLibraries.Mallocng.Proofs.Common
import all VerifiedLibraries.Mallocng.Proofs.Defs
import all VerifiedLibraries.Mallocng.Proofs.GhostToken
import all VerifiedLibraries.Mallocng.Proofs.Cells
import all VerifiedLibraries.Mallocng.Proofs.SizeClasses
import all VerifiedLibraries.Mallocng.Proofs.Cost.GroupTable
import all CaseStudies.AlloyRlp.Spec.AllocatorModel.Common
import all CaseStudies.AlloyRlp.Spec.AllocatorModel.Defs
import all CaseStudies.AlloyRlp.Spec.AllocatorModel.GhostToken
import all CaseStudies.AlloyRlp.Spec.AllocatorModel.Cells
import all CaseStudies.AlloyRlp.Spec.AllocatorModel.SizeClasses
import all CaseStudies.AlloyRlp.Spec.AllocatorModel.CostGroupTable

@[expose] public section
namespace CaseStudies.AlloyRlp.AllocatorModel
open Arm64 ProofLib VerifiedLibraries.Mallocng
attribute [local simp] CaseStudies.AlloyRlp.Proofs.allocator_unpack64_eq CaseStudies.AlloyRlp.Proofs.allocator_unpack32_eq CaseStudies.AlloyRlp.Proofs.allocator_unpack16_eq CaseStudies.AlloyRlp.Proofs.allocator_ghostMapAuth_eq


/- The normal form left after List.mem_map under an existential binder. -/
@[simp] theorem exists_mapped_witness {α β : Type} (f : α → β) (R : α → Prop) (P : β → Prop) :
    (∃ b, (∃ a, R a ∧ f a = b) ∧ P b) ↔ ∃ a, R a ∧ P (f a) := by
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, hp⟩; exact ⟨a, ha, hp⟩
  · rintro ⟨a, ha, hp⟩; exact ⟨f a, ⟨a, ha, rfl⟩, hp⟩

@[simp] theorem SlotState.fromUpstream_freeAvail  :
    SlotState.fromUpstream (.freeAvail) = .freeAvail := rfl
@[simp] theorem SlotState.fromUpstream_freeInactive  :
    SlotState.fromUpstream (.freeInactive) = .freeInactive := rfl
@[simp] theorem SlotState.fromUpstream_claimed  :
    SlotState.fromUpstream (.claimed) = .claimed := rfl
@[simp] theorem SlotState.fromUpstream_liveNested (p : BitVec 64) :
    SlotState.fromUpstream (.liveNested p) = .liveNested p := rfl
@[simp] theorem SlotState.fromUpstream_liveUser (p : BitVec 64) (n k : Nat) :
    SlotState.fromUpstream (.liveUser p n k) = .liveUser p n k := rfl

@[simp] theorem carvedSlot_upstream (s : VerifiedLibraries.Mallocng.Proofs.SlotState) (a : BitVec 64) :
    (match SlotState.fromUpstream s with
    | .liveUser p n _ => InRegion p n a
    | _ => False) =
    (match s with
    | .liveUser p n _ => InRegion p n a
    | _ => False) := by
  cases s <;> rfl

@[simp] theorem CarvedUserByte_upstream (st : VerifiedLibraries.Mallocng.Proofs.MallocngSt) (a : BitVec 64) :
    CarvedUserByte (MallocngSt.fromUpstream st) a ↔ VerifiedLibraries.Mallocng.Proofs.CarvedUserByte st a := by
  unfold CarvedUserByte VerifiedLibraries.Mallocng.Proofs.CarvedUserByte
  constructor
  · rintro ⟨g, hg, s, hs, h⟩
    change g ∈ st.groups.map GroupDesc.fromUpstream at hg
    rcases List.mem_map.mp hg with ⟨g0, hg0, rfl⟩
    change s ∈ g0.slots.map SlotState.fromUpstream at hs
    rcases List.mem_map.mp hs with ⟨s0, hs0, rfl⟩
    refine ⟨g0, hg0, s0, hs0, ?_⟩
    cases s0 <;> exact h
  · rintro ⟨g, hg, s, hs, h⟩
    refine ⟨GroupDesc.fromUpstream g, List.mem_map.mpr ⟨g, hg, rfl⟩,
      SlotState.fromUpstream s, List.mem_map.mpr ⟨s, hs, rfl⟩, ?_⟩
    cases s <;> exact h

@[simp] theorem CarvedMetaByte_upstream (st : VerifiedLibraries.Mallocng.Proofs.MallocngSt) (a : BitVec 64) :
    CarvedMetaByte (MallocngSt.fromUpstream st) a ↔ VerifiedLibraries.Mallocng.Proofs.CarvedMetaByte st a := by
  simp [CarvedMetaByte, VerifiedLibraries.Mallocng.Proofs.CarvedMetaByte]

@[simp] theorem OwnedRwByte_upstream (st : VerifiedLibraries.Mallocng.Proofs.MallocngSt) (a : BitVec 64) :
    OwnedRwByte (MallocngSt.fromUpstream st) a ↔ VerifiedLibraries.Mallocng.Proofs.OwnedRwByte st a := by
  simp [OwnedRwByte, VerifiedLibraries.Mallocng.Proofs.OwnedRwByte]

@[simp] theorem OwnedProtNoneByte_upstream (st : VerifiedLibraries.Mallocng.Proofs.MallocngSt) (a : BitVec 64) :
    OwnedProtNoneByte (MallocngSt.fromUpstream st) a ↔ VerifiedLibraries.Mallocng.Proofs.OwnedProtNoneByte st a := by
  simp [OwnedProtNoneByte, VerifiedLibraries.Mallocng.Proofs.OwnedProtNoneByte]

@[simp] theorem OwnedMappedByte_upstream (st : VerifiedLibraries.Mallocng.Proofs.MallocngSt) (a : BitVec 64) :
    OwnedMappedByte (MallocngSt.fromUpstream st) a ↔ VerifiedLibraries.Mallocng.Proofs.OwnedMappedByte st a := by
  simp [OwnedMappedByte, VerifiedLibraries.Mallocng.Proofs.OwnedMappedByte]

@[simp] theorem findGroupByMeta_upstream (st : VerifiedLibraries.Mallocng.Proofs.MallocngSt) (m : BitVec 64) :
    findGroupByMeta (MallocngSt.fromUpstream st) m =
      (VerifiedLibraries.Mallocng.Proofs.findGroupByMeta st m).map GroupDesc.fromUpstream := by
  simp [findGroupByMeta, VerifiedLibraries.Mallocng.Proofs.findGroupByMeta, Function.comp_def]

@[simp] theorem SlotWf_upstream (st : VerifiedLibraries.Mallocng.Proofs.MallocngSt) (g : VerifiedLibraries.Mallocng.Proofs.GroupDesc)
    (idx : Nat) (s : VerifiedLibraries.Mallocng.Proofs.SlotState) :
    SlotWf (MallocngSt.fromUpstream st) (GroupDesc.fromUpstream g) idx (SlotState.fromUpstream s) ↔
      VerifiedLibraries.Mallocng.Proofs.SlotWf st g idx s := by
  cases s <;> simp [SlotWf, VerifiedLibraries.Mallocng.Proofs.SlotWf]

@[simp] theorem GroupWf_upstream (st : VerifiedLibraries.Mallocng.Proofs.MallocngSt) (g : VerifiedLibraries.Mallocng.Proofs.GroupDesc) :
    GroupWf (MallocngSt.fromUpstream st) (GroupDesc.fromUpstream g) ↔
      VerifiedLibraries.Mallocng.Proofs.GroupWf st g := by
  simp [GroupWf, VerifiedLibraries.Mallocng.Proofs.GroupWf]

@[simp] theorem ActiveClassWf_upstream (st : VerifiedLibraries.Mallocng.Proofs.MallocngSt) (sc : Nat)
    (head : BitVec 64) (ms : List (BitVec 64)) :
    ActiveClassWf (MallocngSt.fromUpstream st) sc head ms ↔
      VerifiedLibraries.Mallocng.Proofs.ActiveClassWf st sc head ms := by
  simp [ActiveClassWf, VerifiedLibraries.Mallocng.Proofs.ActiveClassWf, Option.map_map, Function.comp_def]

@[simp] theorem Cost.GroupsGrpBound_upstream (U : Nat) (gs : List VerifiedLibraries.Mallocng.Proofs.GroupDesc) :
    Cost.GroupsGrpBound U (gs.map GroupDesc.fromUpstream) ↔
      VerifiedLibraries.Mallocng.Proofs.Cost.GroupsGrpBound U gs := by
  simp [Cost.GroupsGrpBound, VerifiedLibraries.Mallocng.Proofs.Cost.GroupsGrpBound]

@[simp] theorem MallocngCountIvsWF_upstream (b : MallocngBudget) (ivs : List (BitVec 64 × Nat))
    (st : VerifiedLibraries.Mallocng.Proofs.MallocngSt) :
    MallocngCountIvsWF b ivs (MallocngSt.fromUpstream st) ↔
      VerifiedLibraries.Mallocng.Proofs.MallocngCountIvsWF b ivs st := by
  simp [MallocngCountIvsWF, VerifiedLibraries.Mallocng.Proofs.MallocngCountIvsWF]

end CaseStudies.AlloyRlp.AllocatorModel
