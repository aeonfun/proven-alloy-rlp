module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawProtNoneFootprint
public import CaseStudies.AlloyRlp.Proofs.HeaderRawOomResources
import CaseStudies.AlloyRlp.Proofs.AllocatorInterface

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

/-- Every raw execution preserves caller PROT_NONE pages outside the
original allocator-owned dynamic intervals, even if either real malloc
terminates in OOM. This is proved with the existing allocator premise and
complete separating frames; no permission or input premise is added. -/
theorem raw_decode_execute_protNone [RlpRawPlaced] (ctx : HeapContext)
    (hAlloc : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl → AllocatorContract mallocngIface (rawAllocatorHeapPlacement mpl))
    (bytes initial : List UInt8) (m : CallMemory) (s0 : State)
    (hpc : s0.pc = rawPl16.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl s0.mem) :
    let h := {ctx with iface := mallocngIface}
    SepWP (rawPC16.rebase rawPl16.base (fun _ => none)) (s0.readReg64 .lr) s0
      ((rawSpec rawMpl h bytes initial (decodeRawResult bytes)).pre m s0)
      (fun sf Q =>
        (sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧
          (Q ⊢ (rawSpec rawMpl h bytes initial (decodeRawResult bytes)).post m s0 sf)) ∧
        RawProtNoneUpgrade s0.mem sf.mem ctx.dynamicIvs)
      (fun sf => ⌜RawProtNoneUpgrade s0.mem sf.mem ctx.dynamicIvs⌝ ∗
        ⌜RawDecodeSnapshot ctx bytes s0 sf ∧
          ∃ sz : Nat, PAGE_SIZE ≤ sz ∧ sz % PAGE_SIZE = 0 ∧
            sz ≤ tierCRawStepReserve ctx (decodeRawResult bytes).spans.length ∧ sf.physMemAvail < sz⌝) := by
  dsimp only
  refine raw_wp_protNone_upgrade ctx.dynamicIvs ?_
    (raw_decode_execute_physical ctx hAlloc bytes initial m s0 hpc hrun hsp hcl)
  intro hp hh
  rw [allocatorInterface_upstream] at hh
  exact raw_pn_pre rawMpl ctx bytes initial m s0 hp hh s0.mem

/-- The failing-call snapshot's no-orphan relation transports promotions
from the original dynamic intervals into the current call's intervals, or
the exact newly mapped delta from that failing call. No assumption about
the permissions of unrelated initial mappings is made. -/
theorem raw_protNone_promotions_cover (s0 sc sf : State)
    (initialIvs currentIvs delta : List (BitVec 64 × Nat))
    (hp : RawProtNoneUpgrade s0.mem sf.mem initialIvs)
    (hn : MallocngNoOrphanMappings initialIvs currentIvs s0.mem sc.mem)
    (hd : ∀ a, (sf.mem.perm a).mapped = true →
      (sc.mem.perm a).mapped = true ∨ MallocngInIntervals delta a) :
    ∀ a, s0.mem.perm a = some Perm.protNone → sf.mem.perm a = some Perm.rw →
      MallocngInIntervals (currentIvs ++ delta) a := by
  intro a hpn hrw
  have hm : (sf.mem.perm a).mapped = true := by rw [hrw]; rfl
  rcases hd a hm with hbefore | hnew
  · obtain ⟨iv, hiv, hin⟩ := hn a hbefore (Or.inr (hp a hpn hrw))
    exact ⟨iv, List.mem_append_left _ hiv, hin⟩
  · obtain ⟨iv, hiv, hin⟩ := hnew
    exact ⟨iv, List.mem_append_right _ hiv, hin⟩

end CaseStudies.AlloyRlp.Proofs.Raw
