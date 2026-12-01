module

public import CaseStudies.AlloyRlp.Proofs.TierBMallocOom
public import CaseStudies.AlloyRlp.Proofs.DecodeAppendSharpResources
public import CaseStudies.AlloyRlp.Proofs.DecodeAppendPromotionPre
import all CaseStudies.AlloyRlp.Spec.HeapContracts

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng
open VerifiedLibraries.Mallocng.Proofs

/-- The resource contradiction depends on a bounded heap at the failing
entry and a true-size call bound. Physical and permission facts describe the
actual execution and are not extra preconditions of an export. In particular,
this lemma can also discharge realloc once its tight original-request OOM
condition has been retained through the caller. -/
theorem heap_oom_false_of_snapshot (mpl : MultiPlacement) (h : HeapContext)
    (facts : MallocngIfaceFacts h.iface) (n request peak : Nat) (s0 sc sf : State)
    (svc : State → State) (hsan : MallocngSanitizedSvc svc)
    (hfit : HeapResourcesFit h n s0)
    (hreq : request ≤ heapMaxRequest n) (hpeak : peak ≤ heapPeakCount h)
    (hsnapshot : HeapAllocatorBudgetAtEntry mpl h n peak s0 sc)
    (hphys : physPlusRw sf = physPlusRw s0)
    (hkeep : AppendKeepsWritable s0.mem sf.mem)
    (hpn : ∀ a, s0.mem.perm a = some Perm.protNone → sf.mem.perm a = some Perm.rw →
      MallocngInIntervals h.dynamicIvs a)
    (hfrozen : s0.mem.KeepsFrozen sf.mem)
    (ho : MallocngOomCond svc request peak sc sf) : False := by
  obtain ⟨b, ivs, hb, hcost, he, hno⟩ := hsnapshot
  have hbounds := Satisfies.mono (heapEnv_bounds h facts (heapEntryMallocngAddrs mpl) b ivs sc) he
  rw [satisfies_pure_sepConj] at hbounds
  have hcount : b.peakCount ≤ heapPeakCount h := by omega
  have hcover := heap_mappedCover_post h.staticIvs h.dynamicIvs ivs s0 sc hfit.2.2.1 hno
  obtain ⟨sz, _, _, hsz, hshort⟩ := heap_oom_phys h n s0 sc sf b ivs svc
    request peak hfit hcost hcount hbounds.1.2.1 hbounds.1.2.2.1 hcover hreq hpeak
    hsan ho
  obtain ⟨delta, hdl, hds, hdc⟩ := ho.2.2.2.1
  have hrw : HeapRwCover s0.mem sf.mem (ivs ++ delta) := by
    apply append_rwCover_of_protection hno hdc hpn hfrozen
    intro a p ha hn hw hrw
    exact False.elim (hn (Option.some.inj ((hkeep a p ha hn hw).symm.trans hrw)))
  have hbytes := heap_rwBytes_le_of_cover s0.mem sf.mem (ivs ++ delta) hrw
  simp only [List.map_append, List.sum_append] at hbytes
  have hstep := heap_stepBound_le h n request peak hreq hpeak
  have hcost' := Nat.mul_le_mul_left MallocngLinearFactor hcost
  have hsum := hbounds.1.2.2.1
  have hreserve := hfit.2.1
  unfold heapMappedReserve at hreserve
  unfold physPlusRw at hphys
  omega

/-- The malloc-only certificate retains exactly the true-size request
bound needed by the general snapshot discharge above. -/
theorem tierBMallocOom_false (mpl : MultiPlacement) (h : HeapContext)
    (facts : MallocngIfaceFacts h.iface) (n : Nat) (s0 sf : State)
    (hfit : HeapResourcesFit h n s0)
    (hphys : physPlusRw sf = physPlusRw s0)
    (hkeep : AppendKeepsWritable s0.mem sf.mem)
    (hpn : ∀ a, s0.mem.perm a = some Perm.protNone → sf.mem.perm a = some Perm.rw →
      MallocngInIntervals h.dynamicIvs a)
    (hfrozen : s0.mem.KeepsFrozen sf.mem)
    (ho : TierBMallocOom mpl h n s0 sf) : False := by
  obtain ⟨sc, request, peak, _, _, _, hreq, hpeak, ho, hsnapshot⟩ := ho
  exact heap_oom_false_of_snapshot mpl h facts n request peak s0 sc sf appendWritableSvc
    appendWritableSvc_sanitized hfit hreq hpeak hsnapshot hphys hkeep hpn hfrozen ho

/-- All PROT_NONE cells owned by the actual Tier B precondition belong to
its entry heap's dynamic intervals. Other precondition components own RW or
frozen bytes, or ghost tokens only. -/
theorem tierB_pre_protNone (mpl : MultiPlacement) (ctx : HeapContext)
    (args : CallMemory → List (Reg × BitVec 64)) (bytes initial : List UInt8)
    (width : Nat) (result : HeapResult) (m : CallMemory) (s : State) :
    HeapPnIn ((heapCallSpec mpl {ctx with iface := VerifiedLibraries.Mallocng.Proofs.mallocngIface}
      args bytes initial width result).pre m s) (MallocngInIntervals ctx.dynamicIvs) := by
  simp only [heapCallSpec]
  refine HeapPnIn.sepConj (HeapPnIn.pure _) ?_
  refine HeapPnIn.sepConj (HeapPnIn.pointsToBytesRO _ _)
    (HeapPnIn.sepConj (HeapPnIn.pointsToBytes _ _) (HeapPnIn.sepConj (HeapPnIn.memRegion _ _)
      (HeapPnIn.sepConj ?_ (append_mallocngEnv_protNone _ _ _ _ _ _ _))))
  unfold heapLibraryData
  apply append_sepAll_protNone
  intro p hp
  rcases List.mem_map.mp hp with ⟨d, _, rfl⟩
  split
  · exact HeapPnIn.pointsToBytesRO _ _
  · exact HeapPnIn.pointsToBytes _ _

end CaseStudies.AlloyRlp.Proofs
