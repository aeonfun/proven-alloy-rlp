module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawMallocGroupCore

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Complete pure history of the actual large malloc prefix. These are
execution results, retained for final mapping and physical accounting. -/
structure RawMallocLargeGroupHistory [RlpRawPlaced] (entry sm sc sa sf : State)
    (st st' : MallocngSt) (m mb req : BitVec 64) (peakCount : Nat) : Prop where
  mmapStable : RawMallocLargeMmapStable entry sm req
  mapping : RawMallocLargeMapping entry sm req mb
  sequenceState : RawMallocMetaPrefix sm sc mb req.toNat
  metaReturn : rawMetaReturnStable sc sa
  metaRw : rwBytes sa.mem ≤ rwBytes sm.mem + 4096 + allocMetaPlacedByteBound peakCount
  metaPhysical : sm.physMemAvail ≤ sa.physMemAvail + 4096 + allocMetaPlacedByteBound peakCount
  metaX0 : sa.readReg64 .x0 = m
  caller : RawMetaCallerFields (updateSeqSt st) st' m peakCount
  metaNoOrphan : MallocngNoOrphanMappings (dynamicRootRegions (updateSeqSt st))
    (dynamicRootRegions st') sc.mem sa.mem
  metaDelta : MallocngMappedDelta 1 (allocMetaPlacedByteBound peakCount) sc.mem sa.mem
  metaUpgrade : RawMetaUpgrade (updateSeqSt st) sc sa
  groupMeta : sf.readReg64 .x22 = m
  groupCounter : sf.readReg64 .x19 = BitVec.zeroExtend 64 (st'.ctx.mmapCounter + 1#32)
  groupNoOrphan : MallocngNoOrphanMappings
    (dynamicRootRegions st' ++ [(mb, pageAlignUp (req.toNat + 20))])
    (dynamicRootRegions (mkLargeGroupSt st' m mb (pageAlignUp (req.toNat + 20)))) sa.mem sf.mem
  groupPerm : sf.mem.perm = sa.mem.perm
  groupPhysical : sf.physMemAvail = sa.physMemAvail
  groupBrk : sf.brk = sa.brk
  physical : entry.physMemAvail ≤ sf.physMemAvail + pageAlignUp (req.toNat + 20) +
    4096 + allocMetaPlacedByteBound peakCount

/-- Large mapping and metadata ownership after the actual group stores.
All704 caller bytes, runtime, authority and possible fresh brk token remain
owned; the pending mapping/slot are now absorbed into the next core. -/
def rawMallocLargeGroupStorage [RlpRawPlaced] (entry sf : State) (st : MallocngSt)
    (liveCost peakCost peakCount : Nat) (γ : GhostName) (tp req : BitVec 64) : SepProp :=
  ∃∗ sm : State, ∃∗ sc : State, ∃∗ sa : State, ∃∗ st' : MallocngSt,
  ∃∗ m : BitVec 64, ∃∗ mb : BitVec 64,
    ⌜RawMallocLargeGroupHistory entry sm sc sa sf st st' m mb req peakCount⌝ ∗
    MallocngCoreStInflightA 1 γ (rawAllocatorAddrs rawMpl)
      entry.brkStart sf.brk liveCost peakCost
      (mkLargeGroupSt st' m mb (pageAlignUp (req.toNat + 20))) ∗
    MallocngRuntime (rawAllocatorAddrs rawMpl) tp ∗
    memRegion (entry.sp - 704#64) 624 ∗
    rawMallocSavedRegs (entry.sp - 80#64) entry ∗ memRegion (entry.sp - 8#64) 8 ∗
    (if sf.brk = sc.brk then emp else
      memMapped sc.brk (if (updateSeqSt st).ctx.initDone = 0#32 then 8192 else 4096))

/-- Original malloc entry through successful large-group construction and
full core reseal, stopping immediately before the actual unlock call.
Inflight0 supplies the singleton reserved-slot result internally. -/
theorem raw_malloc_large_to_group [RlpRawPlaced] (s0 : State) (st : MallocngSt)
    (liveCost peakCost peakCount : Nat) (γ : GhostName) (tp req : BitVec 64)
    (hCount : totalLiveCount st ≤ peakCount)
    (hlarge : 131051 < req.toNat) (hmax : req.toNat ≤ MallocngMaxAllocSize)
    (hx0 : s0.readReg64 .x0 = req)
    (hpc : s0.pc = rawPl27.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (htp : s0.tpidrEl0 = tp)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl s0.mem) :
    SepWP (rawPC27.rebase rawPl27.base (fun _ => none)) (rawPl27.base + 416#64) s0
      (MallocngCoreStInflightA 0 γ (rawAllocatorAddrs rawMpl)
        s0.brkStart s0.brk liveCost peakCost st ∗
        MallocngRuntime (rawAllocatorAddrs rawMpl) tp ∗ stackFrame s0 704)
      (sepPostState (fun sf => sf.sp = s0.sp - 80#64 ∧
        sf.readReg64 .fp = s0.sp - 80#64 ∧ sf.readReg64 .x20 = req ∧
        sf.readReg64 .x0 = rawPl27.ρ "__malloc_lock" ∧
        sf.readReg64 .x21 = 0#64 ∧ sf.readReg64 .x23 = 0#64 ∧
        MallocImplUntouchedCS s0 sf ∧ MallocngProcPreserved s0 sf ∧
        physPlusRw s0 ≤ physPlusRw sf ∧
        alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl sf.mem)
        (fun sf => rawMallocLargeGroupStorage s0 sf st liveCost peakCost peakCount γ tp req))
      (fun sf => ⌜RawMallocLargeOom s0 sf req peakCount⌝) := by
  have hpre : (MallocngCoreStInflightA 0 γ (rawAllocatorAddrs rawMpl)
      s0.brkStart s0.brk liveCost peakCost st ∗
      MallocngRuntime (rawAllocatorAddrs rawMpl) tp ∗ stackFrame s0 704) ⊢
    ⌜MallocngWFInflight 0 (rawAllocatorAddrs rawMpl).base
      s0.brkStart s0.brk liveCost peakCost st⌝ ∗
    (MallocngCoreStInflightA 0 γ (rawAllocatorAddrs rawMpl)
      s0.brkStart s0.brk liveCost peakCost st ∗
      MallocngRuntime (rawAllocatorAddrs rawMpl) tp ∗ stackFrame s0 704) := by
    unfold MallocngCoreStInflightA
    simp only [sepConj_assoc]
    exact Entails.pure_left fun h => Entails.pure_right h (Entails.pure_right h (Entails.refl _))
  apply SepWP.weaken_pre hpre
  apply SepWP.pure_elim
  intro hwf
  have hres0 : st.reservedMetas = [] := by
    have h := hwf.inflight_wf
    have hl : st.reservedMetas.length = 0 := by omega
    simpa only [List.length_eq_zero_iff] using hl
  refine SepWP.seq (raw_malloc_large_to_meta s0 st 0 liveCost peakCost peakCount γ tp req
    (by decide) hCount hlarge hmax hx0 hpc hrun hsp htp hcl) ?_
  intro sa Q hpca hruna ⟨hstable, hQ⟩
  apply SepWP.weaken_pre hQ
  unfold rawMallocLargeMetaStorage rawMallocMetaStorage rawMetaCoreStorage
  simp only [sepExists_sepConj_left, sepConj_assoc]
  apply SepWP.exists_elim; intro sm
  apply SepWP.exists_elim; intro mb
  apply SepWP.pure_elim; rintro ⟨hmapStable, hmap, h19a, hcharge⟩
  apply SepWP.exists_elim; intro sc
  apply SepWP.pure_elim; rintro ⟨hprefix, hret, hmetarw, hmetaphys⟩
  apply SepWP.exists_elim; intro st'
  apply SepWP.exists_elim; intro m
  apply SepWP.pure_elim; rintro ⟨h0a, hcaller, hno, hdelta, hup⟩
  rcases hstable with ⟨hspa, hfpa, h20a, h21a, hcsa, hproca, hpota, hcla⟩
  have hres : st'.reservedMetas = [m] := by
    rw [hcaller.reserved]
    have he : (updateSeqSt st).reservedMetas = st.reservedMetas := by
      unfold updateSeqSt; split <;> rfl
    simp only [he, hres0]
  have h24a : sa.readReg64 .x24 = pageOf (rawPl27.ρ "__malloc_lock") :=
    hret.2.1.2.2.2.2.2.1.trans hprefix.2.2.2.2.2.2.2.1
  have h25a : sa.readReg64 .x25 = pageOf (rawPl27.ρ "__malloc_context") :=
    hret.2.1.2.2.2.2.2.2.1.trans hprefix.2.2.2.2.2.2.2.2.1
  have hc := raw_malloc_large_group_core sa st' liveCost peakCost γ m mb req.toNat hres
    hmap.2.1 hmap.2.2.2.1 hmap.2.2.2.2.1 hlarge hmax hcaller.slotBounds.1
    hpca hruna h0a h19a (by simpa using h20a) h24a h25a hcla
  have hc' := SepWP.mono hc (fun _ _ _ _ h => h)
    (oom' := fun sf => ⌜RawMallocLargeOom s0 sf req peakCount⌝)
  refine SepWP.weaken_pre ?_ (heapVecU8_seq_frame hc'
    (F := MallocngRuntime (rawAllocatorAddrs rawMpl) tp ∗ stackFrame sc 224 ∗
      (if sa.brk = sc.brk then emp else
        memMapped sc.brk (if (updateSeqSt st).ctx.initDone = 0#32 then 8192 else 4096)) ∗
      memRegion (s0.sp - 704#64) 400 ∗ rawMallocSavedRegs (s0.sp - 80#64) s0 ∗
      memRegion (s0.sp - 8#64) 8) ?_)
  · rw [hret.2.2.1.2.2.2.1]
    sep_entail
  intro sf Qf hpcf hrunf ⟨hpF, hQf⟩
  rcases hpF with ⟨hspF, hbrkF, hpermF, hprocF, hcsF, h0F, h19F, h20F, h21F,
    h22F, h23F, hpotF, hnoF, hclF⟩
  apply SepWP.weaken_pre (sepConj_mono_left hQf)
  apply SepWP.done hpcf hrunf
  refine ⟨⟨hspF.trans hspa, hcsF.2.1.trans hfpa, by simpa using h20F,
    h0F, h21F, h23F, ⟨hcsF.1.1.trans hcsa.1, hcsF.1.2.1.trans hcsa.2.1,
      hcsF.1.2.2.1.trans hcsa.2.2.1, hcsF.1.2.2.2.trans hcsa.2.2.2⟩,
    procPres_trans hproca hprocF, by rwa [hpotF] , hclF⟩, ?_⟩
  unfold rawMallocLargeGroupStorage
  apply Entails.sepExists_right sm
  apply Entails.sepExists_right sc
  apply Entails.sepExists_right sa
  apply Entails.sepExists_right st'
  apply Entails.sepExists_right m
  apply Entails.sepExists_right mb
  apply Entails.pure_right
    ⟨hmapStable, hmap, hprefix, hret, hmetarw, hmetaphys, h0a, hcaller,
      hno, hdelta, hup, h22F, h19F, hnoF, hpermF, hcsF.2.2, hbrkF, by rwa [hcsF.2.2]⟩
  have hbstart : sa.brkStart = s0.brkStart := hproca.2.2.2.1
  have hscsp : sc.sp = s0.sp - 80#64 := hret.1.symm.trans hspa
  have hs : memRegion (s0.sp - 704#64) 624 =
      memRegion (s0.sp - 704#64) 400 ∗ stackFrame sc 224 := by
    rw [stackFrame, hscsp]
    have he : s0.sp - 80#64 - 224#64 = s0.sp - 704#64 + BitVec.ofNat 64 400 := by bv_arith
    rw [he]
    exact memRegion_split' (n := 400) (k := 224) rfl rfl (by decide)
  rw [hbstart, hbrkF, hs]
  sep_entail

end CaseStudies.AlloyRlp.Proofs.Raw
