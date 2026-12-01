module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawSlotRootReturn

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
set_option Elab.async false

/-- Move the exact mmap history across the actual permission/physical
preserving preparation, keeping the original allocator entry as anchor. -/
theorem raw_slot_root_mapping_before_prepare {entry prepared sf : State}
    {mb : BitVec 64} {len : Nat} (hp : RawSlotPureStatePres entry prepared)
    (hm : RawSlotRootMapping prepared sf mb len) :
    RawSlotRootMapping entry sf mb len := by
  rcases hm with ⟨hne, hneg, hal, hfit, hbrk, hproc, hperm, hphys, hbudget, hcan, hd, _, _⟩
  have hperm' : sf.mem.perm = (entry.mem.mapZero mb len).perm := by
    rw [hperm]; funext a; simp only [Memory.perm_mapZero, hp.2.2]
  refine ⟨hne, hneg, hal, hfit, hbrk.trans hp.1.2.1,
    MallocngProcPreserved.trans hp.1.1 hproc, hperm', ?_, ?_, ?_,
    mappedDelta_perm_left hp.2.2 hd, rawAllocator_mmapRw_upgrade hperm' [],
    raw_malloc_mmap_no_orphan hperm'⟩
  · simpa only [hp.2.1] using hphys
  · simpa only [hp.2.1] using hbudget
  · simpa only [Memory.canMap_congr hp.2.2] using hcan

/-- Complete real root path from +860 through context preparation, sizing,
standard-SVC mmap, group construction and the restoring RET. Context sizes,
bounce bounds and the full-core decomposition come from owned WF. -/
theorem raw_slot_root_complete [RlpRawPlaced] (s0 saved : State) (st : MallocngSt)
    (sc req cnt inflight liveCost peakCost : Nat) (γ : GhostName) (m tp : BitVec 64)
    (tail : List (BitVec 64)) (F : SepProp)
    (hsc : sc < 48) (hscU : sc < st.ctx.usageByClass.length)
    (hReq : req ≤ nominalSlotCap sc) (hlo : 1 ≤ cnt) (hhi : cnt ≤ 32)
    (hgt : 2048 < cnt * slotStride sc + 16) (hprod : cnt * slotStride sc ≤ 1048575)
    (h25 : sc ≤ 25 → cnt * slotStride sc + 20 ≤ 65536)
    (hcnt : cnt = Cost.cntSel sc (st.ctx.usageByClass[sc]'hscU).toNat)
    (hAct : ∀ h : sc < st.ctx.active.length, st.ctx.active[sc]'h = 0#64)
    (hRes : st.reservedMetas = m :: tail)
    (hpc : s0.pc = rawPl26.base + allocSlotOff_root) (hrun : s0.status = .Running)
    (hsp : s0.sp = saved.sp - 96#64) (hsAl : s0.spAligned = true) (htp : s0.tpidrEl0 = tp)
    (hvr : calleeSavedVRegs s0 = calleeSavedVRegs saved)
    (hx0 : s0.readReg64 .x0 = BitVec.ofNat 64 (cnt * slotStride sc))
    (hx2 : s0.readReg64 .x2 = st.ctx.usageByClass[sc]'hscU)
    (hx4 : s0.readReg64 .x4 = 4096#64)
    (hx6 : s0.readReg64 .x6 = BitVec.ofNat 64 (4 * cnt))
    (hx19 : s0.readReg64 .x19 = m) (hx20 : s0.readReg64 .x20 = BitVec.ofNat 64 cnt)
    (hx21 : s0.readReg64 .x21 = BitVec.ofNat 64 sc)
    (hx22 : s0.readReg64 .x22 = pageOf (rawAllocatorAddrs rawMpl).ctx)
    (hx23 : s0.readReg64 .x23 = BitVec.ofNat 64 sc)
    (hx24 : s0.readReg64 .x24 = BitVec.ofNat 64 (slotStride sc))
    (hx25 : s0.readReg64 .x25 = BitVec.ofNat 64 req)
    (hx27 : s0.readReg64 .x27 = BitVec.ofNat 64 (slotStride sc))
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl s0.mem) :
    let A := rawAllocatorAddrs rawMpl
    let Saved := AllocSlotSaved12 saved.sp (saved.readReg64 .x29) (saved.readReg64 .x30)
      (saved.readReg64 .x19) (saved.readReg64 .x20) (saved.readReg64 .x21) (saved.readReg64 .x22)
      (saved.readReg64 .x23) (saved.readReg64 .x24) (saved.readReg64 .x25) (saved.readReg64 .x26)
      (saved.readReg64 .x27) (saved.readReg64 .x28)
    SepWP (rawPC26.rebase rawPl26.base (fun _ => none)) (saved.readReg64 .lr) s0
      (MallocngCoreStInflightA inflight γ A s0.brkStart s0.brk liveCost peakCost st ∗
       (m ↦ₛ List.replicate 40 0#8) ∗ MallocngRuntime A tp ∗ stackFrame s0 224 ∗ Saved ∗ F)
      (sepPostState (fun sf => sf.sp = saved.sp ∧ CalleeSavedPreserved saved sf ∧
        physPlusRw sf = physPlusRw s0 ∧ alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl sf.mem ∧
        sf.readReg64 .x0 = 0#64)
        (fun sf => ∃∗ cf : Nat, ∃∗ len : Nat, ∃∗ mb : BitVec 64, ∃∗ actB : BitVec 8,
          ∃∗ unmap : List (BitVec 8), ∃∗ bounces : List (BitVec 8), ∃∗ seq : BitVec 8,
          let next := rawSlotRootState st m mb sc (cf - 1) (len / 4096) actB
            (st.ctx.mmapCounter + 1#32) unmap bounces seq tail hscU
          ⌜RootMmapParamsOk sc cf len ∧ (cf = 1 → req + 20 ≤ len) ∧
            len ≤ Cost.rootBytesAt sc (st.ctx.usageByClass[sc]'hscU).toNat ∧
            RawSlotRootMapping s0 sf mb len ∧
            (actB &&& 0x1f#8).toNat = min (4080 / slotStride sc - 1) (cf - 1) ∧
            totalLiveEffCost next = totalLiveEffCost st ∧ totalLiveCount next = totalLiveCount st ∧
            (∀ a, InRegion ((rawSlotRootGroup m mb sc (cf - 1) (len / 4096) actB).slotStart 0)
              (rawSlotRootGroup m mb sc (cf - 1) (len / 4096) actB).stride a → next.byteVal a = 0#8)⌝ ∗
          MallocngCoreStInflightA inflight γ A s0.brkStart s0.brk liveCost peakCost next ∗
          MallocngRuntime A tp ∗ stackFrame s0 224 ∗ Saved ∗ F))
      (fun sf => ⌜∃ len, len ≤ Cost.rootBytesAt sc (st.ctx.usageByClass[sc]'hscU).toNat ∧
        len ≤ 1048576 ∧ RawSlotRootMapOom s0 sf len⌝) := by
  intro A Saved
  apply sepWP_coreSt_wf
  intro hwf
  obtain ⟨CtxRest, hCtxSp, hCtxFd⟩ := ctx_split_fields A.ctx st.ctx
    hwf.ctx_lens.1 hwf.ctx_lens.2.1 hwf.ctx_lens.2.2.1 hwf.ctx_lens.2.2.2.1
  let PrepF := (A.ctx + 12#64) ↦₃₂ st.ctx.mmapCounter ∗
    (A.ctx + 80#64) ↦₆₄* st.ctx.active ∗ CtxRest ∗ rawMallocSeqCoreRest γ A st ∗
    (m ↦ₛ List.replicate 40 0#8) ∗ MallocngRuntime A tp ∗ stackFrame s0 224 ∗ Saved ∗ F
  have hprep := raw_slot_root_prepare s0 sc req cnt (st.ctx.usageByClass[sc]'hscU)
    st.ctx.usageByClass st.ctx.unmapSeq st.ctx.bounces st.ctx.seq PrepF
    hsc hReq hlo hhi hgt hprod h25 hcnt hwf.ctx_lens.2.1 hwf.ctx_lens.2.2.1
    hwf.ctx_lens.2.2.2.1 hwf.bounces_wf hpc hrun hx0 hx2 hx4 hx6 hx20 hx21 hx22 hx24 hx25 hx27 hcl
  have hprep' := SepWP.mono hprep (fun _ _ _ _ h => h)
    (oom' := fun sf => ⌜∃ len, len ≤ Cost.rootBytesAt sc (st.ctx.usageByClass[sc]'hscU).toNat ∧
      len ≤ 1048576 ∧ RawSlotRootMapOom s0 sf len⌝) (by intro sf R _ ho; simp at ho)
  refine SepWP.weaken_pre ?_ (SepWP.seq hprep' ?_)
  · apply Entails.of_eq
    rw [raw_malloc_core_context _ _ _ _ _ _ _ _ hwf, hCtxSp]
    dsimp only [PrepF]
    ac_rfl
  rintro sp Q hpcr hrunr ⟨cf, len, bounces, unmap, seq, hOk, hRq, hRB, hBncL, hBnc,
    hUnmap, hspp, halp, hpres, h19p, h20p, h21p, h22p, h23p, h24p, h26p, hclp, rfl⟩
  have hwfp : MallocngWFInflight inflight A.base sp.brkStart sp.brk liveCost peakCost st := by
    rw [hpres.1.1.2.2.2.1, hpres.1.2.1]; exact hwf
  have hr := raw_slot_root_return sp saved st sc cf len inflight liveCost peakCost γ m tp
    st.ctx.mmapCounter unmap bounces seq tail F hwfp hsc hscU hAct hRes hOk
    (root_sc_pos hhi hgt) hUnmap hBncL hBnc hpcr hrunr (hspp.trans hsp) (halp.trans hsAl)
    (hpres.1.1.2.2.1.trans htp) (hpres.1.2.2.trans hvr) (h19p.trans hx19) h20p h21p h22p
    (h23p.trans hx23) h24p h26p hclp
  have hpot : physPlusRw sp = physPlusRw s0 := by
    simp only [physPlusRw, hpres.2.1, rwBytes_congr (fun a => congrFun hpres.2.2 a)]
  have hr' := SepWP.mono hr (fun _ _ _ _ h => h)
    (oom' := fun sf => ⌜∃ len, len ≤ Cost.rootBytesAt sc (st.ctx.usageByClass[sc]'hscU).toNat ∧
      len ≤ 1048576 ∧ RawSlotRootMapOom s0 sf len⌝) (by
      intro sf R _ ho
      rw [satisfies_pure_sepConj] at ho ⊢
      rcases ho.1 with ⟨hpotf, hpermf, hphysf, hshort⟩
      exact ⟨⟨len, hRB, hOk.2.2.2.2.1, hpotf.trans hpot, hpermf.trans hpres.2.2,
        hphysf.trans hpres.2.1, hshort⟩, ho.2⟩)
  refine SepWP.weaken_pre ?_ (SepWP.mono hr' ?_)
  · apply Entails.of_eq
    have hctx := hCtxFd st.ctx.mmapCounter st.ctx.active st.ctx.usageByClass unmap bounces seq
      hwf.ctx_lens.1 hwf.ctx_lens.2.1 hUnmap hBncL
    dsimp only [rawSlotRootPreparedCtx]
    rw [← hctx]
    dsimp only [PrepF, stackFrame, A, Saved]
    rw [hspp]
    ac_rfl
  rintro sf Qf _ _ ⟨⟨hspf, hcsf, hpotf, hclf, h0f⟩, hQf⟩
  refine ⟨⟨hspf, hcsf, hpotf.trans hpot, hclf, h0f⟩, Entails.trans hQf ?_⟩
  apply Entails.sepExists_elim; intro mb
  apply Entails.sepExists_elim; intro actB
  apply Entails.pure_left
  rintro ⟨hmap, hActB, hEff, hCount, hZero⟩
  apply Entails.sepExists_right cf
  apply Entails.sepExists_right len
  apply Entails.sepExists_right mb
  apply Entails.sepExists_right actB
  apply Entails.sepExists_right unmap
  apply Entails.sepExists_right bounces
  apply Entails.sepExists_right seq
  apply Entails.pure_right ⟨hOk, hRq, hRB,
    raw_slot_root_mapping_before_prepare hpres hmap, hActB, hEff, hCount, hZero⟩
  dsimp only [stackFrame]
  rw [hspp, hpres.1.1.2.2.2.1, hpres.1.2.1]
  exact Entails.refl _

end CaseStudies.AlloyRlp.Proofs.Raw
