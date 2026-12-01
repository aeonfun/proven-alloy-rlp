module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawProtNone

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

/-- A counting memory for exactly the original PROT_NONE bytes now RW.
This is a pure accounting device, never an execution-memory replacement. -/
def rawProtNoneDelta (before after : Memory) : Memory :=
  ⟨fun a => if before.perm a = some Perm.protNone ∧ after.perm a = some Perm.rw
    then some (some Perm.rw, 0#8) else none⟩

theorem rawProtNoneDelta_perm (before after : Memory) (a : BitVec 64) :
    (rawProtNoneDelta before after).perm a =
      if before.perm a = some Perm.protNone ∧ after.perm a = some Perm.rw
      then some Perm.rw else none := by
  change (match (if before.perm a = some Perm.protNone ∧ after.perm a = some Perm.rw
    then some (some Perm.rw, 0#8) else none) with
    | some (some p, _) => some p.rwx
    | _ => none) = _
  by_cases h : before.perm a = some Perm.protNone ∧ after.perm a = some Perm.rw
  · rw [ite_eq_left h, ite_eq_left h]; rfl
  · rw [ite_eq_right h, ite_eq_right h]

/-- Every original PROT_NONE promotion at an actual failing malloc fits
the reviewed mapped reserve. Current interval/cost and delta bounds come
from the exact call snapshot; no numerical growth hypothesis is assumed. -/
theorem raw_decode_protNone_reserve [RlpRawPlaced] (ctx : HeapContext)
    (bytes : List UInt8) (s0 sf : State)
    (hf : TierCRawResourcesFit ctx (decodeRawResult bytes).spans.length s0)
    (ho : RawDecodeSnapshot ctx bytes s0 sf)
    (hp : RawProtNoneUpgrade s0.mem sf.mem ctx.dynamicIvs) :
    rwBytes (rawProtNoneDelta s0.mem sf.mem) ≤ tierCRawMappedReserve ctx (decodeRawResult bytes).spans.length := by
  obtain ⟨sc, budget, ivs, request, _, _, _, _, _, _, hreq,
    hcount, hcost, _, his, _, _, hno, ho⟩ :=
    raw_decode_snapshot_resources ctx bytes s0 sf hf ho
  obtain ⟨delta, _, hds, hdc⟩ := ho.2.2.2.1
  have hcover := raw_protNone_promotions_cover s0 sc sf ctx.dynamicIvs ivs delta hp hno hdc
  have hbound : rwBytes (rawProtNoneDelta s0.mem sf.mem) ≤
      ((ivs ++ delta).map Prod.snd).sum := by
    apply rwBytes_le_intervals_sum
    intro a ha
    rw [rawProtNoneDelta_perm] at ha
    split at ha
    · rename_i hn
      exact hcover a hn.1 hn.2
    · contradiction
  have hstep := raw_stepBound_le ctx (decodeRawResult bytes).spans.length request budget.peakCount hreq hcount
  have hcost' := Nat.mul_le_mul_left MallocngLinearFactor hcost
  simp only [List.map_append, List.sum_append] at hbound
  unfold tierCRawMappedReserve
  omega

/-- All-input execution with a proved quantitative bound on original
PROT_NONE promotions, at the public interface and sole allocator premise.
This still does not claim the current false-OOM raw subroutine contract. -/
theorem raw_decode_execute_promotion_bound [RlpRawPlaced] (ctx : HeapContext)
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
      (fun sf => ⌜RawDecodeSnapshot ctx bytes s0 sf ∧
        RawProtNoneUpgrade s0.mem sf.mem ctx.dynamicIvs ∧
        rwBytes (rawProtNoneDelta s0.mem sf.mem) ≤ tierCRawMappedReserve ctx (decodeRawResult bytes).spans.length ∧
        ∃ sz : Nat, PAGE_SIZE ≤ sz ∧ sz % PAGE_SIZE = 0 ∧
          sz ≤ tierCRawStepReserve ctx (decodeRawResult bytes).spans.length ∧ sf.physMemAvail < sz⌝) := by
  have hex := raw_wp_remember_pre
    (raw_decode_execute_protNone ctx hAlloc bytes initial m s0 hpc hrun hsp hcl)
  dsimp only at hex ⊢
  refine SepWP.mono hex (fun _ _ _ _ hp => hp) ?_
  intro sf R hstatus hoom
  simp only [sepConj_assoc, satisfies_pure_sepConj] at hoom
  rw [satisfies_pure_sepConj]
  rcases hoom with ⟨⟨T, hT⟩, hp, ⟨ho, hshort⟩, hR⟩
  simp only [rawSpec, tierCHeapCallSpec, sepConj_assoc, satisfies_pure_sepConj] at hT
  have hf : TierCRawResourcesFit ctx (decodeRawResult bytes).spans.length s0 := hT.1.2.2.2.2.2
  exact ⟨⟨ho, hp, raw_decode_protNone_reserve ctx bytes s0 sf hf ho hp, hshort⟩, hR⟩

end CaseStudies.AlloyRlp.Proofs.Raw
