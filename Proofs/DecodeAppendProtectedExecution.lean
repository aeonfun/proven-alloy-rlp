module

public import CaseStudies.AlloyRlp.Proofs.DecodeAppendTightExecution
public import CaseStudies.AlloyRlp.Proofs.DecodeAppendPromotionFrame
public import CaseStudies.AlloyRlp.Proofs.DecodeAppendPromotionPre
import all Arm64.Trusted.Spec.SepLogic

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib ProofLib.StdStartup VerifiedLibraries.Mallocng
open VerifiedLibraries.Mallocng.Proofs
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- The full actual append execution preserves initially inaccessible caller
memory outside the entry allocator's dynamic intervals. The proof retains
exact physical frames even when the caller's abstract R forgets their content.
All normal reviewed clauses, tight reachable OOM and physical conservation are
retained. This remains an internal certificate, pending final OOM exclusion. -/
theorem append_execution_protected [RlpTierCHeapPlaced] (ctx : HeapContext)
    (bytes : List UInt8) (old : List (BitVec 64)) (data : BitVec 64) (capacity : Nat)
    (oldConsumed oldError : BitVec 64) (m : CallMemory) (R : SepProp) (s0 : State)
    (hpc : s0.pc = tchPl11.base) (hrun : s0.status = .Running) (hsp : s0.spAligned = true)
    (hpre : s0.mem ⊨ (tierCAppendSpec tchMpl
      {ctx with iface := mallocngIface} bytes old data capacity oldConsumed oldError).pre m s0 ∗ R)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded tchMpl s0.mem) :
    ∃ sf, Steps (tchPC11.rebase tchPl11.base (fun _ => none)) s0 sf ∧
      physPlusRw sf = physPlusRw s0 ∧
      (∀ a, s0.mem.perm a = some Perm.protNone → sf.mem.perm a = some Perm.rw →
        MallocngInIntervals ctx.dynamicIvs a) ∧
      ((sf.pc = s0.readReg64 .lr ∧ sf.sp = s0.sp ∧ sf.status = .Running ∧
        CalleeSavedPreserved s0 sf ∧ sf.mem ⊨ (tierCAppendSpec tchMpl
          {ctx with iface := mallocngIface} bytes old data capacity oldConsumed oldError).post m s0 sf ∗ R) ∨
       (sf.status = .OutOfMemory ∧ sf.mem ⊨
         ⌜AppendActualTightOom tchMpl
           (8 * appendLoopCapacityBound capacity (tierCDecodeSize bytes) + MaxAlignedAllocAlign)
           (tierCPeakCount {ctx with iface := mallocngIface} (tierCDecodeSize bytes + 8 * capacity)) s0 sf⌝ ∗ R)) := by
  let pre := (tierCAppendSpec tchMpl {ctx with iface := mallocngIface}
    bytes old data capacity oldConsumed oldError).pre m s0
  rcases SepProp.satisfies_iff.mp hpre with ⟨h, hh, hm⟩
  rcases SepProp.holds_sepConj_iff.mp hh with ⟨hp, hr, hd, rfl, hhp, hhr⟩
  let hc := (hp.union hr).complement s0.mem
  have hdc : (hp.union hr).Disjoint hc := Heap.disjoint_complement _ _
  have hdparts := (Heap.disjoint_union_left hd).mp hdc
  have hdf : hp.Disjoint (hr.union hc) := (Heap.disjoint_union_right hdparts.2).mpr ⟨hd, hdparts.1⟩
  let F := appendExactHeap hr ∗ appendExactHeap hc
  have hframe : F.holds (hr.union hc) :=
    SepProp.holds_sepConj_iff.mpr ⟨hr, hc, hdparts.2, rfl, rfl, rfl⟩
  have hpre' : s0.mem ⊨ pre ∗ F := by
    apply SepProp.satisfies_iff.mpr
    refine ⟨hp.union (hr.union hc), ?_, ?_⟩
    · exact SepProp.holds_sepConj_iff.mpr ⟨hp, hr.union hc, hdf, rfl, hhp, hframe⟩
    · rw [← Heap.union_assoc]
      exact Heap.Matches.union hm (Heap.Matches.complement _ _)
  obtain ⟨sf, hs, hphys, hout⟩ := append_execution_tight_physical ctx bytes old data capacity
    oldConsumed oldError m F s0 hpc hrun hsp hpre' hcl
  have restore (Q : SepProp) (hq : sf.mem ⊨ Q ∗ F) :
      (sf.mem ⊨ Q ∗ R) ∧
        (∀ a, s0.mem.perm a = some Perm.protNone → sf.mem.perm a = some Perm.rw →
          MallocngInIntervals ctx.dynamicIvs a) := by
    have hh := append_restore_exact_frame hhr hq
    exact ⟨hh.1, append_frame_protNone_upgrade
      (append_pre_protNone tchMpl ctx bytes old data capacity oldConsumed oldError m s0)
      hhp hm hh.2.1 hh.2.2⟩
  refine ⟨sf, hs, hphys, ?_⟩
  rcases hout with ⟨hpcf, hspf, hrunf, hcsf, hq⟩ | ⟨hoom, hq⟩
  · have hf := restore _ hq
    exact ⟨hf.2, Or.inl ⟨hpcf, hspf, hrunf, hcsf, hf.1⟩⟩
  · have hf := restore _ hq
    exact ⟨hf.2, Or.inr ⟨hoom, hf.1⟩⟩

end CaseStudies.AlloyRlp.Proofs
