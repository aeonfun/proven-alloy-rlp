module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawMallocClaim

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

set_option maxHeartbeats 8000000
set_option Elab.async false

abbrev rawMallocClaimGroup (g : GroupDesc) :=
  mkReplaceSlotGroup g (ctz32DeBruijn g.availMask)
    (g.availMask - ((-g.availMask) &&& g.availMask)) .claimed

abbrev rawMallocClaimState (st : MallocngSt) (g : GroupDesc) :=
  mkReplaceSlotSt st g (ctz32DeBruijn g.availMask)
    (g.availMask - ((-g.availMask) &&& g.availMask)) .claimed
    (writeBytesToMap st.byteVal g.metaPtr (rawMallocClaimGroup g).metaBytes) st.liveMap

/-- Full original-core availability claim, with actual mask store and
lookup followed by exact inflight1 core reseal. No saved frame, runtime,
mapping, live authority or unrelated heap ownership is consumed. -/
theorem raw_malloc_claim_core [RlpRawPlaced] (s0 : State) (st : MallocngSt) (g : GroupDesc)
    (liveCost peakCost : Nat) (γ : GhostName)
    (hg : g ∈ st.groups) (hMetaNe : g.metaPtr ≠ 0#64) (hAvNe : g.availMask ≠ 0#32)
    (hpc : s0.pc = rawPl27.base + 336#64) (hrun : s0.status = .Running)
    (hx22 : s0.readReg64 .x22 = g.metaPtr)
    (hx24 : s0.readReg64 .x24 = pageOf (rawAllocatorAddrs rawMpl).lock)
    (hx25 : s0.readReg64 .x25 = pageOf (rawAllocatorAddrs rawMpl).ctx)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl s0.mem) :
    SepWP (rawPC27.rebase rawPl27.base (fun _ => none)) (rawPl27.base + 416#64) s0
      (MallocngCoreStInflightA 0 γ (rawAllocatorAddrs rawMpl)
        s0.brkStart s0.brk liveCost peakCost st ∗ MallocngRoTablesA (rawAllocatorAddrs rawMpl))
      (sepPostState (fun sf => sf.sp = s0.sp ∧ sf.brk = s0.brk ∧ sf.mem.perm = s0.mem.perm ∧
        MallocngProcPreserved s0 sf ∧ RawMallocEnframePreserved s0 sf (s0.readReg64 .fp) s0.physMemAvail ∧
        sf.readReg64 .x0 = (rawAllocatorAddrs rawMpl).lock ∧
        sf.readReg64 .x19 = BitVec.zeroExtend 64 st.ctx.mmapCounter ∧
        sf.readReg64 .x20 = s0.readReg64 .x20 ∧ sf.readReg64 .x21 = BitVec.ofNat 64 (ctz32DeBruijn g.availMask) ∧
        sf.readReg64 .x22 = g.metaPtr ∧ sf.readReg64 .x23 = BitVec.ofNat 64 (ctz32DeBruijn g.availMask) ∧
        physPlusRw sf = physPlusRw s0 ∧
        MallocngNoOrphanMappings (dynamicRootRegions st)
          (dynamicRootRegions (rawMallocClaimState st g)) s0.mem sf.mem ∧
        alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl sf.mem)
        (fun sf => MallocngCoreStInflightA 1 γ (rawAllocatorAddrs rawMpl)
          s0.brkStart sf.brk liveCost peakCost (rawMallocClaimState st g) ∗
          MallocngRoTablesA (rawAllocatorAddrs rawMpl))) := by
  apply SepWP.weaken_pre (raw_malloc_core_remember_wf _ _ _ _ _ _ _ _ _)
  apply SepWP.pure_elim; intro hwf
  have hres : st.reservedMetas = [] := by
    have hi := hwf.inflight_wf
    have hl : st.reservedMetas.length = 0 := by omega
    simpa only [List.length_eq_zero_iff] using hl
  have hext := meta_extract hwf hres hg
  obtain ⟨_, hpkAv, _, _, _, _, hwriteAv⟩ := metaBytes_ops g (ctz32DeBruijn g.availMask)
    (g.availMask - ((-g.availMask) &&& g.availMask)) .claimed
  obtain ⟨_, _, _, _, _, hdyn, hwf1, _, _, habs, hpn, hmp⟩ := claimFreeAvail_absorb hwf hg hAvNe
  let A := rawAllocatorAddrs rawMpl
  let roTail := (A.sizeClasses ↦ᵣ mallocngSizeClassBytes) ∗
    (A.debruijnAlloc ↦ᵣ mallocngDebruijn32Table) ∗
    (A.medCntTab ↦ᵣ mallocngMedCntTabBytes) ∗ (A.smallCntTab ↦ᵣ mallocngSmallCntTabBytes)
  let coreTail := MallocngLiveAuth γ st.liveMap ∗ (A.lock ↦₃₂ 0#32) ∗
    (A.replaced ↦₃₂ 0#32) ∗ (A.aaReplaced ↦₃₂ 0#32) ∗
    ((A.libc + 8#64) ↦₆₄ st.auxvPtr) ∗ MallocngAuxvState γ st.auxvPtr st.auxvSnap ∗
    ByteMap st.masterDom (fun a => OwnedRwByte st a ∧ ¬ InRegion g.metaPtr 40 a) st.byteVal ∗
    ProtNoneByteMap st.masterDom (OwnedProtNoneByte st) st.byteVal ∗ MappedSet st.masterDom (OwnedMappedByte st)
  have hro : MallocngRoTablesA A = (A.debruijnFree ↦ᵣ mallocngDebruijn32Table) ∗ roTail := by
    unfold MallocngRoTablesA MallocngRoTablesAt roTail
    ac_rfl
  have hold : MallocngCoreStInflightA 0 γ A s0.brkStart s0.brk liveCost peakCost st =
      (g.metaPtr ↦ₛ g.metaBytes) ∗ (A.ctx ↦ₛ st.ctx.toBytes) ∗ coreTail := by
    unfold MallocngCoreStInflightA coreTail
    rw [propext ⟨fun _ => trivial, fun _ => hwf⟩, pure_true, emp_sepConj, hext]
    ac_rfl
  have hnew : MallocngCoreStInflightA 1 γ A s0.brkStart s0.brk liveCost peakCost
      (rawMallocClaimState st g) =
      (g.metaPtr ↦ₛ (rawMallocClaimGroup g).metaBytes) ∗ (A.ctx ↦ₛ st.ctx.toBytes) ∗ coreTail := by
    unfold MallocngCoreStInflightA
    rw [propext ⟨fun _ => trivial, fun _ => hwf1⟩, pure_true, emp_sepConj]
    rw [← habs, ← hpn, ← hmp]
    dsimp only [rawMallocClaimState, rawMallocClaimGroup, mkReplaceSlotSt, coreTail]
    ac_rfl
  have hctxlen : st.ctx.toBytes.length = 928 := raw_malloc_ctxBytes_length st.ctx
    hwf.ctx_lens.1 hwf.ctx_lens.2.1 hwf.ctx_lens.2.2.1 hwf.ctx_lens.2.2.2.1
    (by simp [hwf.ctx_lens.2.2.2.2.1])
  have hcounter := (ctxBytes_ops st.ctx hwf.ctx_lens.1 hwf.ctx_lens.2.1
    hwf.ctx_lens.2.2.1 hwf.ctx_lens.2.2.2.1 (by simp [hwf.ctx_lens.2.2.2.2.1])).1
  have hc := raw_malloc_claim_available s0 g.metaPtr g.metaBytes st.ctx.toBytes
    mallocngDebruijn32Table g.availMask st.ctx.mmapCounter (roTail ∗ coreTail)
    hMetaNe hAvNe (by simp [GroupDesc.metaBytes]) hctxlen debruijn32Table_length hpkAv hcounter
    hpc hrun hx22 hx24 hx25 hcl
  refine SepWP.weaken_pre ?_ (SepWP.mono hc ?_)
  · rw [hold, hro]
    sep_entail
  intro sf Q _ _ ⟨⟨hspF, hbrkF, hpF, hprocF, hcsF, h0F, h19F, h20F, h21F, h22F, h23F, hclF⟩, hQ⟩
  have hrw := rwBytes_congr (fun a => congrFun hpF a)
  refine ⟨⟨hspF, hbrkF, hpF, hprocF, hcsF, h0F, h19F, h20F, h21F, h22F, h23F,
    by simp only [physPlusRw, hrw, hcsF.2.2],
    mallocngNoOrphanMappings_of_perm_eq hdyn hpF, hclF⟩, Entails.trans hQ ?_⟩
  dsimp only
  rw [hbrkF, hnew, hro, ← hwriteAv]
  sep_entail

end CaseStudies.AlloyRlp.Proofs.Raw
