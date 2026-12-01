import CaseStudies.AlloyRlp.Proofs.AllocatorEntryPlacement
import ProofLib.Placed.Transfer

namespace CaseStudies.AlloyRlp.Proofs.AllocatorEntry
open Arm64 Arm64.Obj ProofLib VerifiedLibraries

/-! Simultaneous loading of the full retained stock support at the malformed
placement from `AllocatorEntryPlacement`. This separates a relocation-validity
obstruction from the impossible whole-stock loader discussed in the bridge. -/

private def codeSeparated (p q : Program) : Prop :=
  p.base.toNat + p.code.length ≤ q.base.toNat ∨
  q.base.toNat + q.code.length ≤ p.base.toNat

private theorem loaded_after_disjoint_load {p q : Program} {m : Memory}
    (hp : p.CodeLoaded m) (hq : q.base.toNat + q.code.length ≤ 2 ^ 64)
    (hsep : codeSeparated p q) : p.CodeLoaded (q.loadCode m) := by
  refine Program.CodeLoaded.intro hp.aligned hp.no_wrap fun i hi => ?_
  let a := p.base + BitVec.ofNat 64 i
  have hi64 : i < 2 ^ 64 := by have := hp.no_wrap; omega
  have hsub : (a - p.base).toNat = i := by
    have he : a - p.base = BitVec.ofNat 64 i := by dsimp only [a]; bv_omega
    rw [he, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi64]
  have hin : InRegion p.base p.code.length a := by
    change (a - p.base).toNat < p.code.length
    rwa [hsub]
  have hout : ¬ InRegion q.base q.code.length a := by
    rcases hsep with h | h
    · exact not_inRegion_of_le h hq hin
    · intro hqIn
      exact not_inRegion_of_le h hp.no_wrap hqIn hin
  change ¬ (a - q.base).toNat < q.code.length at hout
  have hbyte := hp.byte_eq i hi
  have hperm := hp.perm_eq i hi
  change m.read8 a = p.code[i] at hbyte
  change m.perm a = some Perm.rx at hperm
  change (q.loadCode m).read8 a = p.code[i] ∧
    (q.loadCode m).perm a = some Perm.rx ∧ (q.loadCode m).isLazyFree a = false
  simp only [Program.loadCode, Memory.read8_ofFn, Memory.perm_ofFn,
    Memory.isLazyFree_ofFn, List.size_toArray, hout, ↓reduceIte, hbyte, hperm]
  exact ⟨True.intro, rfl, rfl⟩

private theorem separated_programs_loadable (ps : List Program)
    (hshape : ∀ p ∈ ps, p.base.toNat % 4 = 0 ∧ p.base.toNat + p.code.length ≤ 2 ^ 64)
    (hsep : ps.Pairwise codeSeparated) :
    ∃ m : Memory, ∀ p ∈ ps, p.CodeLoaded m := by
  induction ps with
  | nil => exact ⟨Memory.empty, fun _ h => False.elim (List.not_mem_nil h)⟩
  | cons p ps ih =>
    obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp hsep
    obtain ⟨m, hm⟩ := ih (fun q hq => hshape q (List.mem_cons_of_mem p hq)) htail
    refine ⟨p.loadCode m, ?_⟩
    intro q hq
    rcases List.mem_cons.mp hq with he | hq
    · subst q
      exact Program.codeLoaded_loadCode p m (hshape p (by simp)).1 (hshape p (by simp)).2
    · exact loaded_after_disjoint_load (hm q hq) (hshape p (by simp)).2
        (Or.symm (hhead q hq))

private def freeSupportPrograms : List Program :=
  heapAllocatorStockIndices.map fun i =>
    mallocngLib.blockProgram (heapAllocatorSparsePlacement freeOutOfRangePlacement) i

private theorem freeSupport_shape :
    ∀ p ∈ freeSupportPrograms,
      p.base.toNat % 4 = 0 ∧ p.base.toNat + p.code.length ≤ 2 ^ 64 := by
  have h : freeSupportPrograms.all (fun p =>
      decide (p.base.toNat % 4 = 0 ∧ p.base.toNat + p.code.length ≤ 2 ^ 64)) = true := by
    decide +kernel
  exact fun p hp => of_decide_eq_true (List.all_eq_true.mp h p hp)

private theorem freeSupport_separated : freeSupportPrograms.Pairwise codeSeparated := by
  change freeSupportPrograms.Pairwise (fun p q =>
    p.base.toNat + p.code.length ≤ q.base.toNat ∨ q.base.toNat + q.code.length ≤ p.base.toNat)
  decide +kernel

/-- All 21 retained stock blocks, including both public and implementation free,
can simultaneously be loaded at this malformed sparse placement. -/
theorem freeOutOfRange_support_loadable :
    ∃ m : Memory, heapStockLoaded freeOutOfRangePlacement heapAllocatorStockIndices m := by
  obtain ⟨m, hm⟩ := separated_programs_loadable freeSupportPrograms freeSupport_shape freeSupport_separated
  exact ⟨m, fun i hi => hm _ (List.mem_map.mpr ⟨i, hi, rfl⟩)⟩

/-- Even the entire restricted loader fails to imply the branch-range fact. -/
theorem freeOutOfRange_support_does_not_imply_range :
    ¬ (∀ m : Memory, heapStockLoaded freeOutOfRangePlacement heapAllocatorStockIndices m →
      BranchInRange freeOutOfRangeProgram.base
        ((heapAllocatorSparsePlacement freeOutOfRangePlacement).base 6)) := by
  intro h
  obtain ⟨m, hm⟩ := freeOutOfRange_support_loadable
  exact freeOutOfRange_not_in_range (h m hm)

/-- The malformed public entry loops without changing any state component. -/
theorem freeOutOfRange_step_self {s : State}
    (hpc : s.pc = 0x3b000#64) (hrun : s.status = .Running)
    (hcl : freeOutOfRangeProgram.CodeLoaded s.mem) : Step freeOutOfRangeProgram s s := by
  have hf : freeOutOfRangeProgram.fetch s.pc = some (.b 0#64) := by
    rw [hpc, freeOutOfRange_fetch]
    rfl
  have h := Step.exec hrun (Program.fetchMem_of_fetch hcl hf)
  simpa only [Program.evalInst, execInstWithSvc, BitVec.add_zero, State.setPC] using h

/-- Every finite execution prefix remains at the same state. -/
theorem freeOutOfRange_steps_eq {s sf : State} (hs : Steps freeOutOfRangeProgram s sf)
    (hpc : s.pc = 0x3b000#64) (hrun : s.status = .Running)
    (hcl : freeOutOfRangeProgram.CodeLoaded s.mem) : sf = s := by
  induction hs with
  | refl => rfl
  | step hstep _ ih =>
    have he := Step.deterministic hstep (freeOutOfRange_step_self hpc hrun hcl)
    subst he
    exact ih hpc hrun hcl

/-- With a distinct return address there is no terminal outcome of any
subroutine specification: the malformed branch neither returns nor terminates
abnormally. This theorem requires no allocator environment. -/
theorem freeOutOfRange_no_outcome {α : Type} {spec : Spec α} {x : α} {R : SepProp}
    {s : State} (hpc : s.pc = 0x3b000#64) (hrun : s.status = .Running)
    (hlr : s.pc ≠ s.readReg64 .lr) (hcl : freeOutOfRangeProgram.CodeLoaded s.mem) :
    ¬ reaches_outcome freeOutOfRangeProgram spec x R s s := by
  rw [reaches_outcome_iff]
  intro h
  obtain ⟨sf, hsteps, hout⟩ := h hcl
  have he := freeOutOfRange_steps_eq hsteps hpc hrun hcl
  subst sf
  rcases hout with h | h | h | h
  · exact hlr h.1.1
  · rw [hrun] at h
    cases h.1
  · obtain ⟨code, hstatus, _⟩ := h
    rw [hrun] at hstatus
    cases hstatus
  · rw [hrun] at h
    cases h.1

/-- A concrete AAPCS-aligned null-argument entry state with every retained stock
block loaded, from which every finite execution remains at the public entry.
No assertion is made here that the allocator heap environment is satisfiable
in this particular memory. -/
theorem freeOutOfRange_full_support_null_loop :
    ∃ s : State,
      heapStockLoaded freeOutOfRangePlacement heapAllocatorStockIndices s.mem ∧
      AapcsEntry s 0x3b000#64 ∧ s.readReg64 .x0 = 0#64 ∧
      s.pc ≠ s.readReg64 .lr ∧ ∀ sf, Steps freeOutOfRangeProgram s sf → sf = s := by
  obtain ⟨m, hm⟩ := freeOutOfRange_support_loadable
  let s : State := { mem := m, pc := 0x3b000#64 }
  have hcl : freeOutOfRangeProgram.CodeLoaded s.mem := hm 3 (by decide)
  refine ⟨s, hm, ⟨rfl, rfl, by simp [s, State.spAligned]⟩, rfl, ?_, ?_⟩
  · change (0x3b000#64) ≠ 0#64
    decide
  · intro sf hs
    exact freeOutOfRange_steps_eq hs rfl rfl hcl

end CaseStudies.AlloyRlp.Proofs.AllocatorEntry
