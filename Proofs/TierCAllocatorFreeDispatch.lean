module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorFreeOwned
public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorFreeFast

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.TierCFree
open Arm64 Arm64.Obj ProofLib ProofLib.ProgramReflection ProofLib.GenPlacedFetches
open VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 2000000
set_option Elab.async false

/-- The actual null free branch returns without touching any caller resource. -/
theorem free_null [RlpTierCHeapPlaced] (s0 : State)
    (hpc : s0.pc = tierCFreePl24.base) (hrun : s0.status = .Running)
    (h0 : s0.readReg64 .x0 = 0#64) :
    SepWP (tierCFreePC24.rebase tierCFreePl24.base (fun _ => none)) (s0.readReg64 .lr) s0 emp
      (sepPost (fun sf => sf = s0.setPC (s0.readReg64 .lr)) emp) := by
  simp only [Reg.x0] at h0
  wp_steps
  wp_done

/-- Original slow dispatch, including both the zero-freed-mask branch and
all-free comparison. All concrete core, runtime and caller resources survive
unchanged. The branch fact is local to this dispatch; no allocator call or
model-success premise is introduced. -/
theorem free_slow_dispatch [RlpTierCHeapPlaced]
    (γ : GhostName) (brkStart : BitVec 64) (bf : MallocngBudget)
    (st : MallocngSt) (g : GroupDesc) (idx : Nat) (s0 : State) (Rest : SepProp)
    (hg : g ∈ st.groups) (hIdx : idx < g.slots.length)
    (hSlot : g.slots[idx]'hIdx = .claimed)
    (hSlow : g.freedMask = 0#32 ∨
      (g.availMask ||| g.freedMask) + (1#32 <<< idx) = (2#32 <<< g.lastIdx) - 1#32)
    (hpc : s0.pc = tierCFreePl24.base + 0x228#64) (hrun : s0.status = .Running)
    (h5 : s0.readReg32 .x5 = 1#32 <<< idx)
    (h6 : s0.readReg32 .x6 = (2#32 <<< g.lastIdx) - 1#32)
    (h7 : s0.readReg64 .x7 = tierCEnframeStoreAddrs.libc)
    (h19 : s0.readReg64 .x19 = g.metaPtr)
    (h20 : s0.readReg64 .x20 = (BitVec.ofNat 32 idx).zeroExtend 64) :
    let P := MallocngRoTablesA tierCEnframeStoreAddrs ∗
      MallocngCoreStInflightA 1 γ tierCEnframeStoreAddrs brkStart s0.brk bf.liveCost bf.peakCost st ∗ Rest
    SepWP (tierCFreePC24.rebase tierCFreePl24.base (fun _ => none))
      (tierCFreePl24.base + 0x2a0#64) s0 P
      (sepPost (fun sf => sf.sp = s0.sp ∧ sf.mem = s0.mem ∧
        sf.physMemAvail = s0.physMemAvail ∧ sf.brk = s0.brk ∧ MallocngProcPreserved s0 sf ∧
        CalleeSavedPreserved s0 sf ∧ sf.readReg64 .x19 = g.metaPtr ∧
        sf.readReg64 .x20 = (BitVec.ofNat 32 idx).zeroExtend 64) P) := by
  dsimp only
  unfold MallocngCoreStInflightA
  wp_focus_pure; intro hwf
  have hGWf := hwf.groups_wf g hg
  have hSWf := hGWf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 idx hIdx
  rw [hSlot] at hSWf
  have hIdxLe : idx ≤ g.lastIdx := by have := hGWf.2.2.1; unfold GroupDesc.cnt at this; omega
  have hAv0 : g.availMask.getLsbD idx = false :=
    Bool.eq_false_iff.mpr fun h => by have := hSWf.2.1.mp h; cases this
  have hFr0 : g.freedMask.getLsbD idx = false :=
    Bool.eq_false_iff.mpr fun h => by have := hSWf.2.2.1.mp h; cases this
  have hMP := freeSlot_mask_props hIdxLe hGWf.2.1
    hGWf.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hGWf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hAv0 hFr0
  have hAnd0 : (1#32 <<< idx) &&& (g.availMask ||| g.freedMask) = 0#32 := by
    rw [BitVec.and_comm]; exact hMP.2.1
  have h5' : (s0.readReg64 (.gpr 5#5)).truncate 32 = 1#32 <<< idx := h5
  have h6' : (s0.readReg64 (.gpr 6#5)).truncate 32 = (2#32 <<< g.lastIdx) - 1#32 := h6
  have h19' : s0.readReg64 (.gpr 19#5) = g.metaPtr := h19
  conv => arg 4; rw [focus_meta_of_mem_groups hwf hg]
  wp_steps 6
  wp_if hz
  · conv => arg 4; rw [← focus_meta_of_mem_groups hwf hg]
    apply SepWP.done (by simp only [arm64_norm]) (by simp only [arm64_norm, hrun])
    constructor
    · simp only [MallocngProcPreserved, CalleeSavedPreserved, arm64_norm, h19, h20, and_self]
    · rw [pure_sepConj_of_true hwf]
      sep_entail
  · wp_steps 3
    wp_if hall
    · conv => arg 4; rw [← focus_meta_of_mem_groups hwf hg]
      apply SepWP.done (by simp only [arm64_norm]) (by simp only [arm64_norm, hrun])
      constructor
      · simp only [MallocngProcPreserved, CalleeSavedPreserved, arm64_norm, h19, h20, and_self]
      · rw [pure_sepConj_of_true hwf]
        sep_entail
    · exfalso
      rcases hSlow with hzero | heq
      · apply hz
        simp only [arm64_norm, hzero]
      · apply hall
        rw [BitVec.add_comm] at heq
        exact heq

gen_placed_odd_sites tierCFreePC24 tierCFreeLib24 tierCFreeTree24
  tierCFree24_code_eq tierCFree24_tree_size
  via_placement tierCFreePl24 tierCFreePlaceable24 [680]

@[simp, arm64_norm, wp_norm] theorem lock_address [RlpTierCHeapPlaced] :
    tierCFreePl24.ρ "__malloc_lock" = tierCEnframeStoreAddrs.lock := rfl

@[simp, arm64_norm, wp_norm] theorem nontrivialFree_target [RlpTierCHeapPlaced] :
    tierCFreePl24.base + 704#64 +
      (tierCFreePl24.ρ "nontrivial_free [musl_heap]" - tierCFreePl24.base - 704#64) = nestedMpl.base 23 := by
  have hl : lookupBlockSym "nontrivial_free [musl_heap]" alloyRlpTierCHeapMultiLib.blocks = some (23, 0) := by decide
  have he : tierCFreePl24.ρ "nontrivial_free [musl_heap]" = nestedMpl.base 23 := by
    simp [tierCFreePl24, MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, hl]
  rw [he]
  bv_omega

/-- The real slow-path libc thread check, lock-address setup, exact slot
arguments and BL into the original nontrivial_free body. Every memory byte
and physical resource survives; the callee body remains the next obligation. -/
theorem free_slow_call_enter [RlpTierCHeapPlaced]
    (s0 : State) (tp metaPtr : BitVec 64) (idx : Nat) (hidx : idx ≤ 31)
    (hpc : s0.pc = tierCFreePl24.base + 0x2a0#64) (hrun : s0.status = .Running)
    (h19 : s0.readReg64 .x19 = metaPtr)
    (h20 : s0.readReg64 .x20 = (BitVec.ofNat 32 idx).zeroExtend 64) :
    SepWP (tierCFreePC24.rebase tierCFreePl24.base (fun _ => none)) (nestedMpl.base 23) s0
      (MallocngRuntime tierCEnframeStoreAddrs tp)
      (sepPost (fun sf => sf.sp = s0.sp ∧ sf.mem = s0.mem ∧
        sf.physMemAvail = s0.physMemAvail ∧ sf.brk = s0.brk ∧ MallocngProcPreserved s0 sf ∧
        CalleeSavedPreserved (s0.writeReg64 .x21 (pageOf tierCEnframeStoreAddrs.lock)) sf ∧
        sf.readReg64 .x0 = metaPtr ∧ sf.readReg64 .x1 = BitVec.ofNat 64 idx ∧
        sf.readReg64 .lr = tierCFreePl24.base + 0x2c4#64)
        (MallocngRuntime tierCEnframeStoreAddrs tp)) := by
  have hIdx64 : BitVec.setWidth 64 (BitVec.ofNat 32 idx) = BitVec.ofNat 64 idx := by bv_omega
  simp only [Reg.x19, Reg.x20] at h19 h20
  unfold MallocngRuntime
  wp_steps 10
  apply SepWP.done (by simp only [arm64_norm]) (by simp only [arm64_norm, hrun])
  constructor
  · simp only [MallocngProcPreserved, CalleeSavedPreserved, arm64_norm, h19, h20, hIdx64, and_self]
    bv_omega
  · sep_entail

end CaseStudies.AlloyRlp.Proofs.TierCFree
