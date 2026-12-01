module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorMetaLazyCore
public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorMetaBrkReject

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 2000000
set_option Elab.async false

/-- Exact successor after actual lazy-growth rejection disables brk. -/
def tierCAllocatorMetaAfterLazyReject (st : MallocngSt) (secret : BitVec 64) : MallocngSt :=
  { st with ctx := { st.ctx with secret := secret, initDone := 1#32, brk := -1#64 } }

/-- Original zero-state WF and the actual failed-brk context re-establish
full initialized WF. Counts/current intervals and all dynamic ownership stay
unchanged; this is a pure model transition, not a machine/loading assumption. -/
theorem tierCAllocatorMetaAfterLazyReject_transition {inflight : Nat}
    {base brkStart brk : BitVec 64} {b : MallocngBudget}
    {ivs : List (BitVec 64 × Nat)} {st : MallocngSt} (secret : BitVec 64)
    (hw : MallocngWFInflight inflight base brkStart brk b.liveCost b.peakCost st)
    (hi : MallocngCountIvsWF b ivs st) (hinit : st.ctx.initDone = 0#32) :
    let after := tierCAllocatorMetaAfterLazyReject st secret
    MallocngWFInflight inflight base brkStart brk b.liveCost b.peakCost after ∧
    MallocngCountIvsWF b ivs after ∧ dynamicRootRegions after = dynamicRootRegions st ∧
    after.freeMetas = [] ∧ after.bumpMetas = [] ∧ after.availMetaPages = [] ∧
    ByteMap after.masterDom (OwnedRwByte after) after.byteVal =
      ByteMap st.masterDom (OwnedRwByte st) st.byteVal ∧
    ProtNoneByteMap after.masterDom (OwnedProtNoneByte after) after.byteVal =
      ProtNoneByteMap st.masterDom (OwnedProtNoneByte st) st.byteVal ∧
    MappedSet after.masterDom (OwnedMappedByte after) =
      MappedSet st.masterDom (OwnedMappedByte st) := by
  have hz := (hw.initZero_wf hinit).1
  obtain ⟨hwf, hfree, hbump, hpages, hrw, hpn, hmp⟩ := lazyInit_brkFail_wf (sec := secret) hw hinit
  have heq : tierCAllocatorMetaAfterLazyReject st secret =
      { st with ctx := { emptyCtxFields with secret := secret, initDone := 1#32, brk := -1#64, seq := st.ctx.seq } } := by
    rw [tierCAllocatorMetaAfterLazyReject, hz]
  rw [← heq] at hwf hfree hbump hpages hrw hpn hmp
  exact ⟨hwf, hi, rfl, hfree, hbump, hpages, hrw, hpn, hmp⟩

/-- The real lazy-growth rejection continuation writes brk=-1 and dispatches
to reserve with the entire initialized concrete core rebuilt from the original
zero-state WF. The queried brk word is the actual pending owned word; no
initialized invariant or allocation-success premise is assumed beforehand. -/
theorem tierCAllocatorVm_meta_lazy_reject [RlpTierCHeapPlaced]
    (s0 : State) (inflight : Nat) (γ : GhostName) (brkStart : BitVec 64)
    (b : MallocngBudget) (ivs : List (BitVec 64 × Nat)) (st : MallocngSt)
    (secret queriedBrk : BitVec 64)
    (hw : MallocngWFInflight inflight (nestedMpl.base 20) brkStart s0.brk b.liveCost b.peakCost st)
    (hi : MallocngCountIvsWF b ivs st) (hinit : st.ctx.initDone = 0#32)
    (hpc : s0.pc = tierCMetaNextPl25.base + 304#64) (hrun : s0.status = .Running)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem)
    (hx20 : s0.readReg64 .x20 = Obj.pageOf (nestedMpl.ρ "__malloc_context")) :
    let A := mallocngAddrsOfPlacement
      (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
    SepWP (tierCMetaNextPC25.rebase tierCMetaNextPl25.base (fun _ => none))
      (tierCMetaNextPl25.base + 324#64) s0
      (tierCAllocatorMetaPendingCore γ A st
        { st.ctx with secret := secret, initDone := 1#32, brk := queriedBrk })
      (sepPost (fun sf => sf.readReg64 .x0 = nestedMpl.ρ "__malloc_context" ∧
        sf.readReg64 .x1 = 0#64 ∧ sf.readReg64 .x2 = -1#64 ∧
        sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧ MallocngProcPreserved s0 sf ∧
        sf.mem.perm = s0.mem.perm ∧ sf.physMemAvail = s0.physMemAvail ∧ sf.brk = s0.brk)
        (MallocngCoreStInflightA inflight γ A brkStart s0.brk b.liveCost b.peakCost
          (tierCAllocatorMetaAfterLazyReject st secret))) := by
  dsimp only
  let A := mallocngAddrsOfPlacement
    (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
  let after := tierCAllocatorMetaAfterLazyReject st secret
  obtain ⟨hwf, _, _, _, _, _, hrw, hpn, hmp⟩ :=
    tierCAllocatorMetaAfterLazyReject_transition secret hw hi hinit
  have hwfA : MallocngWFInflight inflight A.base brkStart s0.brk b.liveCost b.peakCost after := hwf
  rw [tierCAllocatorMetaPendingCore_open hwfA]
  have hz := (hw.initZero_wf hinit).1
  have hcount : st.ctx.availMetaAreaCount = 0#64 := by rw [hz]; rfl
  unfold tierCAllocatorMetaPendingCore
  rw [hrw, hpn, hmp]
  simp only [after, tierCAllocatorMetaAfterLazyReject, tierCAllocator_addrs, heapMallocngAddrs]
  simp only [CtxCells, mallocngAddrsOfPlacement, ctxMiddleBytes, hcount]
  simp only [Reg.x20] at hx20
  iterate 3 wp_step
  wp_str64_cl m1 hm1 hcl hcl1
  wp_steps
  apply SepWP.done (by simp [arm64_norm]) (by simp [arm64_norm, hrun])
  constructor
  · simp [CalleeSavedPreserved, MallocngProcPreserved, arm64_norm, hm1]
  · sep_entail

end CaseStudies.AlloyRlp.Proofs
