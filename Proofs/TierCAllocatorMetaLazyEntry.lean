module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorMetaUninitializedEntry
public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorMetaSlowEntry

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib ProofLib.ProgramReflection ProofLib.GenPlacedFetches
open VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 2000000
set_option Elab.async false

abbrev tierCMetaLazyEntryMpl [RlpTierCHeapPlaced] := nestedMpl

gen_block_fetches tierCMetaLazyEntry 25 alloyRlpTierCHeapMultiLib RlpTierCHeapPlaced 190 rebase rho sub
  [28 → 36, 220 → 280, 604 → 608]
gen_placed_odd_sites tierCMetaLazyEntryPC25 tierCMetaLazyEntryLib25 tierCMetaLazyEntryTree25
  tierCMetaLazyEntry25_code_eq tierCMetaLazyEntry25_tree_size
  via_placement tierCMetaLazyEntryPl25 tierCMetaLazyEntryPlaceable25 [228 → 244]

@[simp, arm64_norm, wp_norm] theorem tierCAllocatorVm_metaLazyEntry_libc [RlpTierCHeapPlaced] :
    tierCMetaLazyEntryPl25.ρ "__libc" = nestedMpl.ρ "__libc" := by
  have hl : lookupBlockSym "__libc" alloyRlpTierCHeapMultiLib.blocks = none := by decide
  simp [tierCMetaLazyEntryPl25, MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, hl]

@[simp, arm64_norm] theorem tierCMetaLazyEntryPC25_rebase_fetch_0x1c [RlpTierCHeapPlaced]
    (b : BitVec 64) (X : String → Option (State → State)) :
    (tierCMetaLazyEntryPC25.rebase b X).fetch (b + 28#64) =
      some (.addSubImm .W64 .ADD .x1 .x20
        ((lo12Of (nestedMpl.ρ "__malloc_context")).truncate 12) false) := by
  exact tierCMetaExhaustedPC25_rebase_fetch_0x1c b X

/-- After the real secret commit, original zero-state WF determines every
source counter and brk word. The actual dispatch and slow-path register saves
therefore reach the lazy brk query, retaining all current concrete ownership.
No initialized WF is assumed for this intermediate state. -/
theorem tierCAllocatorVm_meta_lazy_entry [RlpTierCHeapPlaced]
    (s0 : State) (inflight : Nat) (γ : GhostName) (brkStart : BitVec 64)
    (liveCost peakCost : Nat) (st : MallocngSt)
    (secret saved21 saved22 saved23 saved24 : BitVec 64)
    (hw : MallocngWFInflight inflight (nestedMpl.base 20) brkStart s0.brk liveCost peakCost st)
    (hinit : st.ctx.initDone = 0#32)
    (hpc : s0.pc = tierCMetaLazyEntryPl25.base + 28#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem)
    (hx20 : s0.readReg64 .x20 = Obj.pageOf (nestedMpl.ρ "__malloc_context")) :
    let A := mallocngAddrsOfPlacement
      (heapAllocatorSparsePlacement (tierCAllocatorPlacement nestedMpl))
    let ctx := { st.ctx with secret := secret, initDone := 1#32 }
    SepWP (tierCMetaLazyEntryPC25.rebase tierCMetaLazyEntryPl25.base (fun _ => none))
      (tierCMetaLazyEntryPl25.base + 424#64) s0
      (tierCAllocatorMetaPendingCore γ A st ctx ∗
        ((nestedMpl.ρ "__libc" + 48#64) ↦₆₄ 4096#64) ∗
        ((s0.sp + 32#64) ↦₆₄ saved21) ∗ ((s0.sp + 40#64) ↦₆₄ saved22) ∗
        ((s0.sp + 48#64) ↦₆₄ saved23) ∗ ((s0.sp + 56#64) ↦₆₄ saved24))
      (sepPost (fun sf => sf.readReg64 .x1 = nestedMpl.ρ "__malloc_context" ∧
        sf.readReg64 .x19 = 0#64 ∧ sf.readReg64 .x21 = 0#64 ∧
        sf.readReg64 .x24 = 4096#64 ∧ sf.sp = s0.sp ∧
        CalleeSavedPreserved ((s0.writeReg64 .x19 0#64).writeReg64 .x21 0#64 |>.writeReg64 .x24 4096#64) sf ∧
        MallocngProcPreserved s0 sf ∧ sf.mem.perm = s0.mem.perm ∧
        sf.physMemAvail = s0.physMemAvail ∧ sf.brk = s0.brk)
        (tierCAllocatorMetaPendingCore γ A st ctx ∗
          ((nestedMpl.ρ "__libc" + 48#64) ↦₆₄ 4096#64) ∗
          ((s0.sp + 32#64) ↦₆₄ s0.readReg64 .x21) ∗
          ((s0.sp + 40#64) ↦₆₄ s0.readReg64 .x22) ∗
          ((s0.sp + 48#64) ↦₆₄ s0.readReg64 .x23) ∗
          ((s0.sp + 56#64) ↦₆₄ s0.readReg64 .x24))) := by
  dsimp only
  have hz := (hw.initZero_wf hinit).1
  have hhead : st.ctx.freeMetaHead = 0#64 := by rw [hz]; rfl
  have hbump : st.ctx.availMetaCount = 0#64 := by rw [hz]; rfl
  have hcount : st.ctx.availMetaAreaCount = 0#64 := by rw [hz]; rfl
  have hbrk : st.ctx.brk = 0#64 := by rw [hz]; rfl
  have hspa : (s0.sp &&& 15#64 == 0#64) = true := hsp
  simp only [tierCAllocatorMetaPendingCore, tierCAllocator_addrs, heapMallocngAddrs]
  simp only [CtxCells, mallocngAddrsOfPlacement, hhead, hbump, hcount, hbrk]
  simp only [Reg.x20] at hx20
  iterate 6 wp_step
  wp_stp64_cl m1 hm1 hcl hcl1
  wp_step
  wp_stp64_cl m2 hm2 hcl1 hcl2
  have _hp : m2.perm = s0.mem.perm := hm2.trans hm1
  wp_steps
  wp_done

end CaseStudies.AlloyRlp.Proofs
