module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawExecution
public import CaseStudies.AlloyRlp.Proofs.HeaderRawResources
public import VerifiedLibraries.Mallocng.Proofs.Accounting
public import CaseStudies.AlloyRlp.Spec.AllocatorInterface
import CaseStudies.AlloyRlp.Proofs.AllocatorInterface

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng

/-- The concrete allocator's proved footprint law, used directly to avoid
assuming any additional interface-facts bundle. -/
theorem raw_env_footprint (γ : GhostName) (tp brkStart : BitVec 64)
    (budget : MallocngBudget) (ivs : List (BitVec 64 × Nat)) (s : State)
    (A : VerifiedLibraries.Mallocng.MallocngAddrs) :
    MallocngEnv VerifiedLibraries.Mallocng.Proofs.mallocngIface γ A tp brkStart budget ivs s ⊢
      ⌜ivs.length ≤ 48 + 2 * budget.peakCount ∧
        (ivs.map Prod.snd).sum ≤ MallocngBaseOverhead + MallocngLinearFactor * budget.peakCost ∧
        (∀ iv ∈ ivs, iv.1.toNat + iv.2 ≤ 2^48)⌝ ∗
      MallocngEnv VerifiedLibraries.Mallocng.Proofs.mallocngIface γ A tp brkStart budget ivs s := by
  have hb : VerifiedLibraries.Mallocng.Proofs.mallocngIface.MallocngHeap γ A tp brkStart
      s.brk budget ivs ⊢
      ⌜ivs.length ≤ 48 + 2 * budget.peakCount ∧
        (ivs.map Prod.snd).sum ≤ MallocngBaseOverhead + MallocngLinearFactor * budget.peakCost ∧
        (∀ iv ∈ ivs, iv.1.toNat + iv.2 ≤ 2^48)⌝ ∗
      VerifiedLibraries.Mallocng.Proofs.mallocngIface.MallocngHeap γ A tp brkStart s.brk budget ivs := by
    apply Entails.extract_heap_fact
    intro hh ht
    exact (VerifiedLibraries.Mallocng.Proofs.mallocngHeap_footprint_bound
      γ A tp brkStart s.brk budget ivs hh ht).2.1
  unfold MallocngEnv
  refine Entails.trans (sepConj_mono_right hb) ?_
  refine Entails.pure_left fun hstate => Entails.pure_left fun hbound => ?_
  exact Entails.pure_right hbound (Entails.pure_right hstate (Entails.refl _))

/-- The temporary allocation's historical cost fits the unchanged reviewed
Tier C envelope; no returned output allocation has occurred at a failing call. -/
theorem raw_malloc_cost_bound (h : HeapContext) (n count : Nat) (hc : count ≤ n) :
    (mallocngAllocBudget true (16 * count) h.budget).peakCost ≤ tierCPeakCost h n := by
  have hb := (raw_requests_bound n count hc).2
  simp only [mallocngAllocBudget, ↓reduceIte, tierCPeakCost]
  omega

/-- Every actual failing call now carries enough original heap information
to establish its current interval bounds and mapped cover. These facts are
proved from the real call snapshots, never assumed by the public decoder. -/
theorem raw_decode_snapshot_resources [RlpRawPlaced] (ctx : HeapContext)
    (bytes : List UInt8) (s0 sf : State)
    (hf : TierCRawResourcesFit ctx (decodeRawResult bytes).spans.length s0)
    (ho : RawDecodeSnapshot ctx bytes s0 sf) :
    ∃ sc : State, ∃ budget : MallocngBudget, ∃ ivs : List (BitVec 64 × Nat), ∃ request : Nat,
      Steps (rawPC16.rebase rawPl16.base (fun _ => none)) s0 sc ∧
      sc.status = .Running ∧ sc.pc = rawMpl.base 22 ∧
      (sc.readReg64 .x0).toNat = request ∧
      0 < request ∧ request < 2^63 ∧ request ≤ 16 * (decodeRawResult bytes).spans.length ∧
      budget.peakCount ≤ tierCRawPeakCount ctx ∧
      budget.peakCost ≤ tierCRawPeakCost ctx (decodeRawResult bytes).spans.length ∧
      ivs.length ≤ 48 + 2 * budget.peakCount ∧
      (ivs.map Prod.snd).sum ≤ MallocngBaseOverhead + MallocngLinearFactor * budget.peakCost ∧
      (∀ iv ∈ ivs, iv.1.toNat + iv.2 ≤ 2^48) ∧
      (∀ a, (sc.mem.perm a).mapped = true → MallocngInIntervals (ctx.staticIvs ++ ivs) a) ∧
      MallocngNoOrphanMappings ctx.dynamicIvs ivs s0.mem sc.mem ∧
      MallocngOomCond Syscall.standard request budget.peakCount sc sf := by
  rcases ho with ⟨header, off, spans, hh, hl, hn, hs,
    sc, budget, ivs, hsteps, hrun, hpc, hreq, hcount, hcost, hno, henv, ho⟩
  have heq : (decodeRawResult bytes).spans.length = spans.length := by
    rw [raw_list bytes header off spans hh hl hs]
  rw [heq] at hf ⊢
  have hb := decodeHeader_bounds bytes header off hh
  have hspans := raw_list_bounds bytes header off spans hh hs
  have hc : spans.length ≤ bytes.length := by omega
  have hpay : ((bytes.drop off).take header.payloadLength).length = header.payloadLength := by
    simp only [List.length_take, List.length_drop]; omega
  have hne : spans ≠ [] := by
    have hshape := (spans_shape header.payloadLength off ((bytes.drop off).take header.payloadLength) spans hs).1
    intro he; rw [he] at hshape; simp at hshape; omega
  have hpos : 0 < spans.length := List.length_pos_iff.mpr hne
  have hfit := raw_exact_request_fits ctx spans.length s0 hf
  have hpeak : budget.peakCount ≤ tierCRawPeakCount ctx := by
    have hp : (mallocngAllocBudget true (16 * spans.length) ctx.budget).peakCount ≤
        tierCRawPeakCount ctx := by
      simp only [mallocngAllocBudget, ↓reduceIte, tierCRawPeakCount]
      omega
    exact Nat.le_trans hcount hp
  have hpeakCost : budget.peakCost ≤ tierCRawPeakCost ctx spans.length := by
    simpa only [mallocngAllocBudget, ↓reduceIte, tierCRawPeakCost] using hcost
  rcases henv with ⟨γ, tp, brkStart, T, hmem⟩
  have henvBounds := raw_env_footprint γ tp brkStart budget ivs sc (rawAllocatorAddrs rawMpl)
  have hbound := Satisfies.mono (sepConj_mono_left henvBounds) hmem
  rw [sepConj_assoc, satisfies_pure_sepConj] at hbound
  rcases hbound.1 with ⟨hil, his, hir⟩
  exact ⟨sc, budget, ivs, 16 * spans.length, hsteps, hrun, hpc, hreq,
    by omega, hfit.2.1, by omega, hpeak, hpeakCost, hil, his, hir,
    heap_mappedCover_post ctx.staticIvs ctx.dynamicIvs ivs s0 sc hf.2.2.1 hno, hno, ho⟩

/-- The VA shortage alternative is excluded for every actual failing raw
malloc. The sole remaining abnormal obligation is physical conservation and
RW growth along the actual allocator execution. -/
theorem raw_decode_snapshot_phys_shortage [RlpRawPlaced] (ctx : HeapContext)
    (bytes : List UInt8) (s0 sf : State)
    (hf : TierCRawResourcesFit ctx (decodeRawResult bytes).spans.length s0)
    (ho : RawDecodeSnapshot ctx bytes s0 sf) :
    ∃ sz : Nat, PAGE_SIZE ≤ sz ∧ sz % PAGE_SIZE = 0 ∧
      sz ≤ tierCRawStepReserve ctx (decodeRawResult bytes).spans.length ∧ sf.physMemAvail < sz := by
  obtain ⟨sc, budget, ivs, request, _, _, _, _, _, _, hreq,
    hcount, hcost, hil, his, _, hcover, _, ho⟩ :=
    raw_decode_snapshot_resources ctx bytes s0 sf hf ho
  obtain ⟨sz, hs, ha, hb, hor⟩ := ho.2.2.2.2
    VerifiedLibraries.Mallocng.Proofs.mallocngSanitizedSvc_standard
  have hgap := raw_resources_gap ctx (decodeRawResult bytes).spans.length s0 sc sf budget ivs
    request budget.peakCount sz hf hcost hcount hil his hcover hreq hcount
    ho.2.2.2.1 hs ha hb
  exact ⟨sz, hs, ha, Nat.le_trans hb
    (raw_stepBound_le ctx _ request budget.peakCount hreq hcount),
    hor.resolve_left (not_not_intro hgap)⟩

/-- All-input execution with only the public Spec allocator premise. Every
remaining OOM alternative includes the real failing-call heap snapshot and a
proved physical shortage; virtual exhaustion has been discharged from the
unchanged reviewed precondition over both actual allocation paths. -/
theorem raw_decode_execute_physical [RlpRawPlaced] (ctx : HeapContext)
    (hAlloc : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl → AllocatorContract mallocngIface (rawAllocatorHeapPlacement mpl))
    (bytes initial : List UInt8) (m : CallMemory) (s0 : State)
    (hpc : s0.pc = rawPl16.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl s0.mem) :
    let h := {ctx with iface := mallocngIface}
    SepWP (rawPC16.rebase rawPl16.base (fun _ => none)) (s0.readReg64 .lr) s0
      ((rawSpec rawMpl h bytes initial (decodeRawResult bytes)).pre m s0)
      (fun sf Q => sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧
        (Q ⊢ (rawSpec rawMpl h bytes initial (decodeRawResult bytes)).post m s0 sf))
      (fun sf => ⌜RawDecodeSnapshot ctx bytes s0 sf ∧
        ∃ sz : Nat, PAGE_SIZE ≤ sz ∧ sz % PAGE_SIZE = 0 ∧
          sz ≤ tierCRawStepReserve ctx (decodeRawResult bytes).spans.length ∧ sf.physMemAvail < sz⌝) := by
  have hAllocUpstream : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl → AllocatorContract VerifiedLibraries.Mallocng.Proofs.mallocngIface (rawAllocatorHeapPlacement mpl) := by
    simpa only [allocatorInterface_upstream] using hAlloc
  have hex := raw_wp_remember_pre
    (raw_decode_execute_snapshot ctx hAllocUpstream bytes initial m s0 hpc hrun hsp hcl)
  dsimp only at hex ⊢
  rw [allocatorInterface_upstream]
  refine SepWP.mono hex (fun _ _ _ _ hp => hp) ?_
  intro sf R hstatus hoom
  rw [sepConj_assoc, satisfies_pure_sepConj, satisfies_pure_sepConj] at hoom
  rw [satisfies_pure_sepConj]
  rcases hoom with ⟨⟨T, hT⟩, ho, hR⟩
  simp only [rawSpec, tierCHeapCallSpec, sepConj_assoc, satisfies_pure_sepConj] at hT
  have hf : TierCRawResourcesFit ctx (decodeRawResult bytes).spans.length s0 := hT.1.2.2.2.2.2
  exact ⟨⟨ho, raw_decode_snapshot_phys_shortage ctx bytes s0 sf hf ho⟩, hR⟩

end CaseStudies.AlloyRlp.Proofs.Raw
