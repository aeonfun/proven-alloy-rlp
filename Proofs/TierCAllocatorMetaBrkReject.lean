module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorMetaBrkComplete

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

set_option maxHeartbeats 8000000
set_option Elab.async false

/-- The exact concrete state after ordinary kernel rejection disables brk. -/
def tierCAllocatorMetaAfterBrkReject (st : MallocngSt) : MallocngSt :=
  { st with ctx := { st.ctx with brk := -1#64 } }

/-- Rejection changes just the owned context word. The full concrete WF,
current counts and all three dynamic ownership predicates are preserved. -/
theorem tierCAllocatorMetaAfterBrkReject_transition {inflight : Nat}
    {base brkStart brk : BitVec 64} {b : MallocngBudget}
    {ivs : List (BitVec 64 × Nat)} {st : MallocngSt}
    (hw : MallocngWFInflight inflight base brkStart brk b.liveCost b.peakCost st)
    (hi : MallocngCountIvsWF b ivs st) (hinit : st.ctx.initDone = 1#32) :
    let after := tierCAllocatorMetaAfterBrkReject st
    MallocngWFInflight inflight base brkStart brk b.liveCost b.peakCost after ∧
    MallocngCountIvsWF b ivs after ∧ dynamicRootRegions after = dynamicRootRegions st ∧
    ByteMap after.masterDom (OwnedRwByte after) after.byteVal =
      ByteMap st.masterDom (OwnedRwByte st) st.byteVal ∧
    ProtNoneByteMap after.masterDom (OwnedProtNoneByte after) after.byteVal =
      ProtNoneByteMap st.masterDom (OwnedProtNoneByte st) st.byteVal ∧
    MappedSet after.masterDom (OwnedMappedByte after) =
      MappedSet st.masterDom (OwnedMappedByte st) := by
  obtain ⟨hwf, hrw, hpn, hmp⟩ := brk_fail_wf hw hinit
  exact ⟨hwf, hi, rfl, hrw, hpn, hmp⟩

/-- Execute the actual rejected first-brk comparison, context store and
reserve dispatch over the whole concrete core. Every unrelated resource
is retained, with exact permissions, physical bytes, process state and ABI.
No allocator premise or syscall-success assumption is used. -/
theorem tierCAllocatorVm_meta_brk_reject_core [RlpTierCHeapPlaced]
    (s0 : State) (inflight : Nat) (γ : GhostName) (brkStart : BitVec 64)
    (b : MallocngBudget) (ivs : List (BitVec 64 × Nat)) (st : MallocngSt)
    (hw : MallocngWFInflight inflight (nestedMpl.base 20) brkStart s0.brk b.liveCost b.peakCost st)
    (hi : MallocngCountIvsWF b ivs st) (hinit : st.ctx.initDone = 1#32)
    (hcount : st.ctx.availMetaAreaCount = 0#64)
    (hpc : s0.pc = tierCMetaNextPl25.base + 296#64) (hrun : s0.status = .Running)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem)
    (hne : s0.readReg64 .x22 ≠ s0.readReg64 .x0)
    (hx20 : s0.readReg64 .x20 = Obj.pageOf (nestedMpl.ρ "__malloc_context")) :
    let A := mallocngAddrsOfPlacement
      (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
    SepWP (tierCMetaNextPC25.rebase tierCMetaNextPl25.base (fun _ => none))
      (tierCMetaNextPl25.base + 324#64) s0
      (MallocngCoreStInflightA inflight γ A brkStart s0.brk b.liveCost b.peakCost st)
      (sepPost (fun sf => sf.readReg64 .x0 = nestedMpl.ρ "__malloc_context" ∧
        sf.readReg64 .x1 = 0#64 ∧ sf.readReg64 .x2 = -1#64 ∧
        sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧ MallocngProcPreserved s0 sf ∧
        sf.mem.perm = s0.mem.perm ∧ sf.physMemAvail = s0.physMemAvail ∧ sf.brk = s0.brk)
        (MallocngCoreStInflightA inflight γ A brkStart s0.brk b.liveCost b.peakCost
          (tierCAllocatorMetaAfterBrkReject st))) := by
  dsimp only
  let A := mallocngAddrsOfPlacement
    (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
  let after := tierCAllocatorMetaAfterBrkReject st
  obtain ⟨hwf, _, _, hrw, hpn, hmp⟩ :=
    tierCAllocatorMetaAfterBrkReject_transition hw hi hinit
  have hwA : MallocngWFInflight inflight A.base brkStart s0.brk b.liveCost b.peakCost st := hw
  have hwfA : MallocngWFInflight inflight A.base brkStart s0.brk b.liveCost b.peakCost after := hwf
  have hctx := ctx_toBytes_eq_cells A.ctx st.ctx hw.ctx_lens.1 hw.ctx_lens.2.1
    hw.ctx_lens.2.2.1 hw.ctx_lens.2.2.2.1 (by rw [hw.ctx_lens.2.2.2.2.1]; rfl)
  have hctxAfter := ctx_toBytes_eq_cells A.ctx after.ctx hwf.ctx_lens.1 hwf.ctx_lens.2.1
    hwf.ctx_lens.2.2.1 hwf.ctx_lens.2.2.2.1 (by rw [hwf.ctx_lens.2.2.2.2.1]; rfl)
  unfold MallocngCoreStInflightA
  rw [pure_sepConj_of_true hwA, pure_sepConj_of_true hwfA, hctx, hctxAfter, hrw, hpn, hmp]
  have hcall := tierCAllocatorVm_meta_grow_reject s0 0#64 st.ctx.brk hpc hrun hcl hne hx20
  simp only [↓reduceIte] at hcall
  refine SepWP.done_sepPost hcall (by
    simp only [CtxCells, A, tierCAllocator_addrs, heapMallocngAddrs,
      mallocngAddrsOfPlacement, hcount]
    sep_frame) ?_ ?_
  · intro sf _ _ hp
    exact hp
  · simp only [CtxCells, A, tierCAllocator_addrs, heapMallocngAddrs,
      mallocngAddrsOfPlacement, after, tierCAllocatorMetaAfterBrkReject, ctxMiddleBytes, hcount]
    sep_entail

end CaseStudies.AlloyRlp.Proofs
