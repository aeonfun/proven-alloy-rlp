module

public import CaseStudies.AlloyRlp.Proofs.DecodeAppendWritableCaller
import all CaseStudies.AlloyRlp.Proofs.DecodeAppendWritableCaller
public import CaseStudies.AlloyRlp.Proofs.DecodeAppendSharpExecution
import all CaseStudies.AlloyRlp.Proofs.DecodeAppendRestrictedRecheck

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib ProofLib.StdStartup VerifiedLibraries.Mallocng
open VerifiedLibraries.Mallocng.Proofs
set_option maxHeartbeats 12000000
set_option Elab.async false

/-- All input bytes against exactly the reviewed precondition, now retaining
bounded historical peaks at the actual failed call as well as conservation.
No budget, growth, or input premise has been added to the decoder. -/
theorem append_execution_writable_physical [RlpTierCHeapPlaced] (ctx : HeapContext)
    (bytes : List UInt8) (old : List (BitVec 64)) (data : BitVec 64) (capacity : Nat)
    (oldConsumed oldError : BitVec 64) (m : CallMemory) (R : SepProp) (s0 : State)
    (hpc : s0.pc = tchPl11.base) (hrun : s0.status = .Running) (hsp : s0.spAligned = true)
    (hpre : s0.mem ⊨ (tierCAppendSpec tchMpl
      {ctx with iface := mallocngIface} bytes old data capacity oldConsumed oldError).pre m s0 ∗ R)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded tchMpl s0.mem) :
    ∃ sf, Steps (tchPC11.rebase tchPl11.base (fun _ => none)) s0 sf ∧
      physPlusRw sf = physPlusRw s0 ∧
      AppendKeepsWritable s0.mem sf.mem ∧
      ((sf.pc = s0.readReg64 .lr ∧ sf.sp = s0.sp ∧ sf.status = .Running ∧
        CalleeSavedPreserved s0 sf ∧ sf.mem ⊨ (tierCAppendSpec tchMpl
          {ctx with iface := mallocngIface} bytes old data capacity oldConsumed oldError).post m s0 sf ∗ R) ∨
       (sf.status = .OutOfMemory ∧ sf.mem ⊨
         ⌜AppendActualNoOrphanOom tchMpl ctx capacity old.length (tierCDecodeSize bytes) s0 sf⌝ ∗ R)) := by
  have hp0 := hpre
  simp only [tierCAppendSpec, tierCHeapCallSpec, sepConj_assoc, satisfies_pure_sepConj] at hp0
  rcases hp0 with ⟨⟨_, hdom, _, _, _, _⟩, hmem⟩
  rcases hdom with ⟨_, hcount, hcost⟩
  have hshape := hmem
  simp only [tierCOwnedVec, List.length_map] at hshape
  have hsvec :
      (((old.map BitVec.toNat).map wordLE).flatten).length = 8 * old.length ∧
      old.length ≤ capacity ∧ data ≠ 0#64 ∧ data.toNat % 8 = 0 ∧
      8 * capacity < 2^63 ∧ data.toNat + 8 * capacity ≤ 2^64 := (extract_pure hshape).1
  have hroom : old.length ≤ capacity := hsvec.2.1
  obtain ⟨sf, hs, hout⟩ := AppendWritableCallerRechecked.CaseStudies.AlloyRlp.Proofs.append_noOrphan_execution_all ctx (fun _ _ => rfl)
    bytes old data capacity oldConsumed oldError m R s0 hpc hrun hsp hpre hcl
  have hn : ∀ pc, (tchPC11.rebase tchPl11.base (fun _ => none)).externAt? pc = none :=
    fun _ => PlacedLib.externAt?_program_rebase_none _ _ _ _
  have hp := AppendWritableCallerRechecked.ProofLib.physPlusRw_steps_withSvc_alloc hn hs
  unfold AppendWritableCallerRechecked.CaseStudies.AlloyRlp.Proofs.AppendNoOrphanExecutionResult at hout
  have hg : sf.status = .Running ∨ sf.status = .OutOfMemory := by
    rcases hout with h | h
    · exact Or.inl h.2.2.1
    · exact Or.inr h.1
  refine ⟨sf, AppendWritableCallerRechecked.CaseStudies.AlloyRlp.Proofs.append_steps_alloc_to_standard hn rfl hs hg,
    hp, appendWritable_steps hn hs, ?_⟩
  rcases hout with h | h
  · exact Or.inl h
  · apply Or.inr
    refine ⟨h.1, ?_⟩
    rw [satisfies_pure_sepConj] at h ⊢
    exact ⟨AppendWritableCallerRechecked.CaseStudies.AlloyRlp.Proofs.append_noOrphan_oom_to_standard ctx capacity old.length (tierCDecodeSize bytes) s0 sf
      hcount hcost hroom h.2.1, h.2.2⟩

end CaseStudies.AlloyRlp.Proofs
