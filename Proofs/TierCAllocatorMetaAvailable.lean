module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorMetaReuseComplete

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib ProofLib.ProgramReflection ProofLib.GenPlacedFetches
open VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

abbrev tierCMetaAvailableMpl [RlpTierCHeapPlaced] := nestedMpl

gen_block_fetches tierCMetaAvailable 25 alloyRlpTierCHeapMultiLib RlpTierCHeapPlaced 190 rebase rho sub
  [0 → 88, 228 → 260, 604 → 608, 652 → 668]
gen_placed_odd_sites tierCMetaAvailablePC25 tierCMetaAvailableLib25 tierCMetaAvailableTree25
  tierCMetaAvailable25_code_eq tierCMetaAvailable25_tree_size
  via_placement tierCMetaAvailablePl25 tierCMetaAvailablePlaceable25 [12 → 16, 228 → 244]

@[simp, arm64_norm, wp_norm] theorem tierCAllocatorVm_metaAvailable_context [RlpTierCHeapPlaced] :
    tierCMetaAvailablePl25.ρ "__malloc_context" = nestedMpl.ρ "__malloc_context" := by
  have hl : lookupBlockSym "__malloc_context" alloyRlpTierCHeapMultiLib.blocks = none := by decide
  simp [tierCMetaAvailablePl25, MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, hl]

@[simp, arm64_norm, wp_norm] theorem tierCAllocatorVm_metaAvailable_libc [RlpTierCHeapPlaced] :
    tierCMetaAvailablePl25.ρ "__libc" = nestedMpl.ρ "__libc" := by
  have hl : lookupBlockSym "__libc" alloyRlpTierCHeapMultiLib.blocks = none := by decide
  simp [tierCMetaAvailablePl25, MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, hl]

@[simp, arm64_norm] theorem tierCMetaAvailablePC25_rebase_fetch_0x10 [RlpTierCHeapPlaced]
    (b : BitVec 64) (X : String → Option (State → State)) :
    (tierCMetaAvailablePC25.rebase b X).fetch (b + 16#64) =
      some (.addSubImm .W64 .ADD .x0 .x20
        ((lo12Of (nestedMpl.ρ "__malloc_context")).truncate 12) false) := by
  exact fetch_rebase_addLo12_of_placeable (w := 0x91000280#32) (r :=
    { off := 16, kind := .addLo12, sym := "__malloc_context" }) tierCMetaAvailablePlaceable25
    (by rfl_kernel) rfl (Or.inr (by rfl_kernel))
    (hookAtOff?_rebase_of_placeable (b := b) (X := X)
      tierCMetaAvailable25_code_eq tierCMetaAvailable25_tree_size tierCMetaAvailablePlaceable25 (by decide))
    (by rfl_kernel) rfl
    (by simpa only [tierCAllocatorVm_metaAvailable_context] using
      (blk_target_ext_zero (lib := tierCMetaAvailableLib25) (pl := tierCMetaAvailablePl25)
        (r := { off := 16, kind := .addLo12, sym := "__malloc_context" })
        (sym := "__malloc_context") rfl (by rfl_kernel) rfl)) rfl rfl

@[simp, arm64_norm] theorem tierCMetaAvailablePC25_rebase_fetch_0x1c [RlpTierCHeapPlaced]
    (b : BitVec 64) (X : String → Option (State → State)) :
    (tierCMetaAvailablePC25.rebase b X).fetch (b + 28#64) =
      some (.addSubImm .W64 .ADD .x1 .x20
        ((lo12Of (nestedMpl.ρ "__malloc_context")).truncate 12) false) := by
  exact fetch_rebase_addLo12_of_placeable (w := 0x91000281#32) (r :=
    { off := 28, kind := .addLo12, sym := "__malloc_context" }) tierCMetaAvailablePlaceable25
    (by rfl_kernel) rfl (Or.inr (by rfl_kernel))
    (hookAtOff?_rebase_of_placeable (b := b) (X := X)
      tierCMetaAvailable25_code_eq tierCMetaAvailable25_tree_size tierCMetaAvailablePlaceable25 (by decide))
    (by rfl_kernel) rfl
    (by simpa only [tierCAllocatorVm_metaAvailable_context] using
      (blk_target_ext_zero (lib := tierCMetaAvailableLib25) (pl := tierCMetaAvailablePl25)
        (r := { off := 28, kind := .addLo12, sym := "__malloc_context" })
        (sym := "__malloc_context") rfl (by rfl_kernel) rfl)) rfl rfl


/-- Derive the exhausted fast-path counters from the full concrete slot
partition. These facts are not independent caller assumptions. -/
theorem tierCAllocatorModel_empty_slots {inflight : Nat}
    {base brkStart brk : BitVec 64} {liveCost peakCost : Nat} {st : MallocngSt}
    (hw : MallocngWFInflight inflight base brkStart brk liveCost peakCost st)
    (hfree : st.freeMetas = []) (hbump : st.bumpMetas = []) :
    st.ctx.freeMetaHead = 0#64 ∧ st.ctx.availMetaCount = 0#64 := by
  have hhead := hw.free_bump_metas_wf.1
  simp only [hfree, List.map_nil, CircularDllWf] at hhead
  refine ⟨hhead, ?_⟩
  rcases hw.free_bump_metas_wf.2.2.1 with hz | ⟨hpos, _, hne, hstart, hslots⟩
  · exact hz.1
  · have hlen := congrArg List.length hslots
    rw [hbump, List.length_nil, List.length_map, List.length_range] at hlen
    omega

/-- Actual metadata entry, exhausted free/bump sources, slow page-size load,
register saves and available-page dispatch through the real alignment test.
The original full concrete core and exact saved frame reach the promotion
site. No syscall, allocator premise or independent page-alignment assumption. -/
theorem tierCAllocatorVm_meta_available_entry [RlpTierCHeapPlaced]
    (s0 : State) (inflight : Nat) (γ : GhostName) (brkStart : BitVec 64)
    (liveCost peakCost : Nat) (st : MallocngSt)
    (hw : MallocngWFInflight inflight (nestedMpl.base 20) brkStart s0.brk liveCost peakCost st)
    (hinit : st.ctx.initDone = 1#32) (hfree : st.freeMetas = []) (hbump : st.bumpMetas = [])
    (hcount : st.ctx.availMetaAreaCount ≠ 0#64)
    (hpc : s0.pc = tierCMetaAvailablePl25.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem) :
    let A := mallocngAddrsOfPlacement
      (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
    SepWP (tierCMetaAvailablePC25.rebase tierCMetaAvailablePl25.base (fun _ => none))
      (tierCMetaAvailablePl25.base + 548#64) s0
      (stackFrame s0 128 ∗
        MallocngCoreStInflightA inflight γ A brkStart s0.brk liveCost peakCost st ∗
        ((nestedMpl.ρ "__libc" + 48#64) ↦₆₄ 4096#64))
      (sepPost (fun sf => sf.readReg64 .x19 = 0#64 ∧
        sf.readReg64 .x20 = Obj.pageOf (nestedMpl.ρ "__malloc_context") ∧
        sf.readReg64 .x21 = st.ctx.availMetaAreas ∧ sf.readReg64 .x24 = 4096#64 ∧
        sf.sp = s0.sp - 80#64 ∧ sf.spAligned = true ∧
        CalleeSavedPreserved (tierCAllocatorMetaRestored sf s0) s0 ∧
        MallocngProcPreserved s0 sf ∧ sf.mem.perm = s0.mem.perm ∧
        sf.physMemAvail = s0.physMemAvail ∧ sf.brk = s0.brk)
        (MallocngCoreStInflightA inflight γ A brkStart s0.brk liveCost peakCost st ∗
          tierCAllocatorMetaSaved (s0.sp - 80#64) s0 ∗
          stackFrameAt (s0.sp - 80#64) 48 ∗ memRegion (s0.sp - 16#64) 16 ∗
          ((nestedMpl.ρ "__libc" + 48#64) ↦₆₄ 4096#64))) := by
  dsimp only
  let A := mallocngAddrsOfPlacement
    (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
  have hwA : MallocngWFInflight inflight A.base brkStart s0.brk liveCost peakCost st := hw
  have hctx := ctx_toBytes_eq_cells A.ctx st.ctx hw.ctx_lens.1 hw.ctx_lens.2.1
    hw.ctx_lens.2.2.1 hw.ctx_lens.2.2.2.1 (by rw [hw.ctx_lens.2.2.2.2.1]; rfl)
  obtain ⟨hhead, hcounter⟩ := tierCAllocatorModel_empty_slots hw hfree hbump
  have hp := tierCAllocatorModel_available_page hw hcount
  have hmask : st.ctx.availMetaAreas &&& 4095#64 = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and]
    change st.ctx.availMetaAreas.toNat &&& (2^12 - 1) = 0
    rw [Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_eq_zero_of_dvd hp.2.2.1
  have hspa : (s0.sp &&& 15#64 == 0#64) = true := hsp
  have hcore : MallocngCoreStInflightA inflight γ A brkStart s0.brk liveCost peakCost st =
      MallocngLiveAuth γ st.liveMap ∗ CtxCells A.ctx st.ctx ∗
      (A.lock ↦₃₂ 0#32) ∗ (A.replaced ↦₃₂ 0#32) ∗ (A.aaReplaced ↦₃₂ 0#32) ∗
      ((A.libc + 8#64) ↦₆₄ st.auxvPtr) ∗ MallocngAuxvState γ st.auxvPtr st.auxvSnap ∗
      ByteMap st.masterDom (OwnedRwByte st) st.byteVal ∗
      ProtNoneByteMap st.masterDom (OwnedProtNoneByte st) st.byteVal ∗
      MappedSet st.masterDom (OwnedMappedByte st) := by
    unfold MallocngCoreStInflightA
    rw [pure_sepConj_of_true hwA, hctx]
  rw [hcore]
  simp only [A, tierCAllocator_addrs, heapMallocngAddrs]
  simp only [mallocngAddrsOfPlacement, CtxCells, hinit, hhead, hcounter, tierCAllocatorMetaSaved]
  wp_conv_pre =>
    simp only [stackFrame, show (128 : Nat) = 8 * 16 by rfl, memRegion_cells _ 16 (by decide)]
  cells_unfold
  wp_conv_pre => simp only [sepExists_sepConj_left, Nat.reduceMul, Nat.reduceSub]
  repeat' (apply SepWP.exists_elim; intro)
  wp_stp64_cl m1 hm1 hcl hcl1
  wp_step
  wp_stp64_cl m2 hm2 hcl1 hcl2
  iterate 9 wp_step
  wp_step
  wp_stp64_cl m3 hm3 hcl2 hcl3
  wp_step
  wp_stp64_cl m4 hm4 hcl3 hcl4
  iterate 5 wp_step
  iterate 5 wp_step
  have _hperm : m4.perm = s0.mem.perm := hm4.trans (hm3.trans (hm2.trans hm1))
  simp only [tierCAllocatorMetaRestored]
  apply SepWP.done (by simp [arm64_norm]) (by simp [arm64_norm, hrun])
  constructor
  · simp [CalleeSavedPreserved, MallocngProcPreserved, State.spAligned, arm64_norm, _hperm]
    exact beq_iff_eq.mp hspa
  · sep_entail

end CaseStudies.AlloyRlp.Proofs
