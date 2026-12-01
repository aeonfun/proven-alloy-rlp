module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawMallocSmallClass

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- The actual null active-head branch reaches alloc_slot preparation
without modifying any caller resource, saved register or physical budget. -/
theorem raw_malloc_try_avail_null [RlpRawPlaced] (s0 : State)
    (hpc : s0.pc = rawPl27.base + 336#64) (hrun : s0.status = .Running)
    (hx22 : s0.readReg64 .x22 = 0#64) :
    SepWP (rawPC27.rebase rawPl27.base (fun _ => none)) (rawPl27.base + 756#64) s0 emp
      (sepPost (fun sf => sf = s0.setPC (rawPl27.base + 756#64)) emp) := by
  wp_step
  apply SepWP.done (by simp [arm64_norm]) (by simp [arm64_norm, hrun])
  exact ⟨rfl, Entails.refl _⟩

/-- The actual nonnull, zero-availability test reaches alloc_slot
preparation with its entire original core, context and caller state intact.
The zero mask is an internal case split, not a decoder restriction. -/
theorem raw_malloc_try_avail_empty [RlpRawPlaced] (s0 : State) (st : MallocngSt) (g : GroupDesc)
    (liveCost peakCost : Nat) (γ : GhostName)
    (hg : g ∈ st.groups) (hMetaNe : g.metaPtr ≠ 0#64) (hAvZero : g.availMask = 0#32)
    (hpc : s0.pc = rawPl27.base + 336#64) (hrun : s0.status = .Running)
    (hx22 : s0.readReg64 .x22 = g.metaPtr) :
    SepWP (rawPC27.rebase rawPl27.base (fun _ => none)) (rawPl27.base + 756#64) s0
      (MallocngCoreStInflightA 0 γ (rawAllocatorAddrs rawMpl)
        s0.brkStart s0.brk liveCost peakCost st)
      (sepPost (fun sf => sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧
        MallocngProcPreserved s0 sf ∧ sf.brk = s0.brk ∧ sf.mem = s0.mem ∧
        sf.physMemAvail = s0.physMemAvail)
        (MallocngCoreStInflightA 0 γ (rawAllocatorAddrs rawMpl)
          s0.brkStart s0.brk liveCost peakCost st)) := by
  have hremember := raw_malloc_core_remember_wf 0 γ (rawAllocatorAddrs rawMpl)
    s0.brkStart s0.brk liveCost peakCost st emp
  simp only [sepConj_emp] at hremember
  apply SepWP.weaken_pre hremember
  apply SepWP.pure_elim; intro hwf
  have hres : st.reservedMetas = [] := by
    have hi := hwf.inflight_wf
    have hl : st.reservedMetas.length = 0 := by omega
    simpa only [List.length_eq_zero_iff] using hl
  have hext := meta_extract hwf hres hg
  let A := rawAllocatorAddrs rawMpl
  let F := MallocngLiveAuth γ st.liveMap ∗ (A.ctx ↦ₛ st.ctx.toBytes) ∗ (A.lock ↦₃₂ 0#32) ∗
    (A.replaced ↦₃₂ 0#32) ∗ (A.aaReplaced ↦₃₂ 0#32) ∗
    ((A.libc + 8#64) ↦₆₄ st.auxvPtr) ∗ MallocngAuxvState γ st.auxvPtr st.auxvSnap ∗
    ByteMap st.masterDom (fun a => OwnedRwByte st a ∧ ¬ InRegion g.metaPtr 40 a) st.byteVal ∗
    ProtNoneByteMap st.masterDom (OwnedProtNoneByte st) st.byteVal ∗ MappedSet st.masterDom (OwnedMappedByte st)
  have hcore : MallocngCoreStInflightA 0 γ A s0.brkStart s0.brk liveCost peakCost st =
      (g.metaPtr ↦ₛ g.metaBytes) ∗ F := by
    unfold MallocngCoreStInflightA F
    rw [propext ⟨fun _ => trivial, fun _ => hwf⟩, pure_true, emp_sepConj, hext]
    ac_rfl
  rw [hcore]
  have hmLen : g.metaBytes.length = 40 := by simp [GroupDesc.metaBytes]
  have hpk := (metaBytes_ops g 0 0#32 .claimed).2.1
  have hpk0 := hpk.trans hAvZero
  wp_step
  wp_if hnull
  · exact False.elim (hMetaNe hnull)
  · wp_step
    try rw [hpk0]
    wp_steps 3
    apply SepWP.done (by simp [arm64_norm]) (by simp [arm64_norm, hrun])
    constructor
    · simp [arm64_norm, CalleeSavedPreserved, calleeSavedVRegs, MallocngProcPreserved]
    · exact Entails.refl _

end CaseStudies.AlloyRlp.Proofs.Raw
