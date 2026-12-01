module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawPhysicalJoin
public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorCalls
public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorConcrete
import CaseStudies.AlloyRlp.Proofs.AllocatorInterface

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

set_option maxHeartbeats 2000000
set_option maxRecDepth 20000
set_option Elab.async false

/-- Fund a single real malloc from the linear raw profile. Its physical
charge comes from actual allocator execution, independently of abstract
per-block ghost costs. This caller rule retains the usual full ownership. -/
theorem tierCAllocator_malloc_linear_call [RlpTierCHeapPlaced]
    (P : Program) (hno : ∀ pc, P.externAt? pc = none) (hsvc : P.svc = Syscall.standard)
    (hAlloc : ∀ mpl, alloyRlpTierCHeapMultiLib.Placeable mpl → AllocatorContract mallocngIface (tierCAllocatorPlacement mpl))
    (h : HeapContext) (count : Nat) (γ : GhostName)
    (req tp brkStart : BitVec 64) (s0 : State)
    (hreq : req.toNat ≤ 16 * count)
    (hpc : s0.pc = nestedMpl.base 22) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx0 : s0.readReg64 .x0 = req)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem)
    (hf : TierCRawResourcesFit h count s0) :
    let A := mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
    SepWP P (s0.readReg64 .lr) s0
      (MallocngEnv mallocngIface γ A tp brkStart h.budget h.dynamicIvs s0 ∗
        stackFrameAt s0.sp mallocngStackBytes)
      (fun sf Q => sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧ heapU8GrowStable s0 sf ∧
        (Q ⊢ ⌜sf.readReg64 .x0 ≠ 0#64 ∧ 16 ∣ (sf.readReg64 .x0).toNat ∧
          (sf.readReg64 .x0).toNat + req.toNat < 2^64 ∧
          MallocngCallAccounting 16 (MallocngStepBound req.toNat h.budget.peakCount) s0 sf⌝ ∗
        mallocngIface.Block γ (sf.readReg64 .x0) req.toNat ∗ memRegion (sf.readReg64 .x0) req.toNat ∗
        MallocngPostEnv mallocngIface γ A tp brkStart
          (mallocngAllocBudget true req.toNat h.budget) h.dynamicIvs s0 sf ∗
        stackFrameAt s0.sp mallocngStackBytes)) := by
  dsimp only
  simp only [allocatorInterface_upstream] at hAlloc ⊢
  letI : Raw.RlpRawPlaced := ⟨nestedMpl, RlpTierCHeapPlaced.placeable⟩
  have ha : Raw.rawAllocatorAddrs Raw.rawMpl =
      mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl)) := by
    rw [Raw.raw_allocator_addrs, tierCAllocator_addrs]
    rfl
  have hmax : req.toNat ≤ MallocngMaxAllocSize := Nat.le_trans hreq hf.1
  have hc := Raw.raw_allocator_charged_call γ req tp brkStart h.budget h.dynamicIvs
    s0 hmax hpc hrun hsp hx0 hcl
  rw [ha] at hc
  have hc' := SepWP.of_sameHooks (P := P)
    (Q := Raw.rawPC16.rebase Raw.rawPl16.base (fun _ => none))
    (by intro pc; simp only [Raw.rawPC16, PlacedLib.externAt?_program_rebase_none, hno pc])
    hsvc.symm ((hcl 16 (by decide)).of_base_code rfl rfl) hc
  have hcall := tierCAllocator_malloc_call P hno hsvc hAlloc γ req tp brkStart h.budget
    h.dynamicIvs s0 hmax hpc hrun hsp hx0 hcl
  let post : State → SepProp → Prop := fun sf Q =>
    sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧ heapU8GrowStable s0 sf ∧
      (Q ⊢ ⌜sf.readReg64 .x0 ≠ 0#64 ∧ 16 ∣ (sf.readReg64 .x0).toNat ∧
        (sf.readReg64 .x0).toNat + req.toNat < 2^64 ∧
        MallocngCallAccounting 16 (MallocngStepBound req.toNat h.budget.peakCount) s0 sf⌝ ∗
      VerifiedLibraries.Mallocng.Proofs.mallocngIface.Block γ (sf.readReg64 .x0) req.toNat ∗ memRegion (sf.readReg64 .x0) req.toNat ∗
      MallocngPostEnv VerifiedLibraries.Mallocng.Proofs.mallocngIface γ
        (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl)))
        tp brkStart (mallocngAllocBudget true req.toNat h.budget) h.dynamicIvs s0 sf ∗
      stackFrameAt s0.sp mallocngStackBytes)
  have hcharged : SepWP P (s0.readReg64 .lr) s0
      (MallocngEnv VerifiedLibraries.Mallocng.Proofs.mallocngIface γ
        (mallocngAddrsOfPlacement (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl)))
        tp brkStart h.budget h.dynamicIvs s0 ∗ stackFrameAt s0.sp mallocngStackBytes) post
      (fun sf => ⌜physPlusRw s0 ≤ physPlusRw sf ∧
        s0.physMemAvail ≤ sf.physMemAvail + Raw.rawMallocPhysicalBound req.toNat h.budget.peakCount⌝) := by
    refine SepWP.mono hc' ?_
    rintro sf Q _ _ ⟨hpot, hcharge, hsp, hcs, hproc, hQ⟩
    exact ⟨hsp, hcs, heapVecU8_allocator_return_stable hcs hproc, hQ⟩
  have hj := Raw.raw_wp_remember_pre (Raw.raw_wp_join_oom hcall hcharged)
  refine SepWP.mono hj (fun _ _ _ _ hp => hp) ?_
  intro sf R _ ho
  simp only [sepConj_assoc, satisfies_pure_sepConj] at ho
  obtain ⟨⟨T, hT⟩, ⟨hoom, _hpot, hcharge⟩, _⟩ := ho
  have hbound := Satisfies.mono (sepConj_mono_left
    (Raw.raw_env_footprint γ tp brkStart h.budget h.dynamicIvs s0 _)) hT
  simp only [sepConj_assoc, satisfies_pure_sepConj] at hbound
  have hcount : h.budget.peakCount ≤ tierCRawPeakCount h := Nat.le_max_left _ _
  have hcost : h.budget.peakCost ≤ tierCRawPeakCost h count := Nat.le_max_left _ _
  obtain ⟨sz, hs, hal, hsz, hor⟩ := hoom.2.2.2.2 mallocngSanitizedSvc_standard
  have hgap := Raw.raw_resources_gap h count s0 s0 sf h.budget h.dynamicIvs req.toNat
    h.budget.peakCount sz hf hcost hcount hbound.1.1 hbound.1.2.1 hf.2.2.1
    hreq hcount hoom.2.2.2.1 hs hal hsz
  have hshort := hor.resolve_left (not_not_intro hgap)
  have hstep := Raw.raw_stepBound_le h count req.toNat h.budget.peakCount hreq hcount
  have hchargeBound : Raw.rawMallocPhysicalBound req.toNat h.budget.peakCount ≤
      tierCRawPhysicalCharge h count := by
    unfold Raw.rawMallocPhysicalBound tierCRawPhysicalCharge
    omega
  have hreserve := hf.2.1
  rw [satisfies_pure_sepConj]
  exfalso
  omega

end CaseStudies.AlloyRlp.Proofs
