module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawSlotRootPrepare
public import CaseStudies.AlloyRlp.Proofs.HeaderRawSlotRootAccounting

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
set_option Elab.async false

/-- Root mmap and group construction through actual RET, with the old
heap model and complete ownership retained. This starts after the proved
context/size preparation; its local guards are supplied by that execution. -/
theorem raw_slot_root_return [RlpRawPlaced] (s0 saved : State) (st : MallocngSt)
    (sc cnt len inflight liveCost peakCost : Nat) (γ : GhostName) (m tp : BitVec 64)
    (counter : BitVec 32) (unmap bounces : List (BitVec 8)) (seq : BitVec 8)
    (tail : List (BitVec 64)) (F : SepProp)
    (hwf : MallocngWFInflight inflight (rawAllocatorAddrs rawMpl).base
      s0.brkStart s0.brk liveCost peakCost st)
    (hsc : sc < 48) (hscU : sc < st.ctx.usageByClass.length)
    (hAct : ∀ h : sc < st.ctx.active.length, st.ctx.active[sc]'h = 0#64)
    (hRes : st.reservedMetas = m :: tail) (hOk : RootMmapParamsOk sc cnt len) (hscPos : 0 < sc)
    (hUnmap : unmap.length = 32) (hBounces : bounces.length = 32)
    (hBnc : ∀ b ∈ bounces, b.toNat ≤ 150)
    (hpc : s0.pc = rawPl26.base + allocSlotOff_mmap_go) (hrun : s0.status = .Running)
    (hsp : s0.sp = saved.sp - 96#64) (hsAl : s0.spAligned = true) (htp : s0.tpidrEl0 = tp)
    (hvr : calleeSavedVRegs s0 = calleeSavedVRegs saved)
    (hx19 : s0.readReg64 .x19 = m) (hx20 : s0.readReg64 .x20 = BitVec.ofNat 64 cnt)
    (hx21 : s0.readReg64 .x21 = BitVec.ofNat 64 sc)
    (hx22 : s0.readReg64 .x22 = pageOf (rawAllocatorAddrs rawMpl).ctx)
    (hx23 : s0.readReg64 .x23 = BitVec.ofNat 64 sc)
    (hx24 : s0.readReg64 .x24 = BitVec.ofNat 64 (slotStride sc))
    (hx26 : s0.readReg64 .x26 = BitVec.ofNat 64 len)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl s0.mem) :
    let A := rawAllocatorAddrs rawMpl
    let C := rawSlotRootPreparedCtx st counter unmap bounces seq
    let Saved := AllocSlotSaved12 saved.sp (saved.readReg64 .x29) (saved.readReg64 .x30)
      (saved.readReg64 .x19) (saved.readReg64 .x20) (saved.readReg64 .x21) (saved.readReg64 .x22)
      (saved.readReg64 .x23) (saved.readReg64 .x24) (saved.readReg64 .x25) (saved.readReg64 .x26)
      (saved.readReg64 .x27) (saved.readReg64 .x28)
    SepWP (rawPC26.rebase rawPl26.base (fun _ => none)) (saved.readReg64 .lr) s0
      ((A.ctx ↦ₛ C.toBytes) ∗ rawMallocSeqCoreRest γ A st ∗ (m ↦ₛ List.replicate 40 0#8) ∗
       MallocngRuntime A tp ∗ stackFrame s0 224 ∗ Saved ∗ F)
      (sepPostState (fun sf => sf.sp = saved.sp ∧ CalleeSavedPreserved saved sf ∧
        physPlusRw sf = physPlusRw s0 ∧ alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl sf.mem ∧
        sf.readReg64 .x0 = 0#64)
        (fun sf => ∃∗ mb : BitVec 64, ∃∗ actB : BitVec 8,
          let next := rawSlotRootState st m mb sc (cnt - 1) (len / 4096) actB (counter + 1#32)
            unmap bounces seq tail hscU
          ⌜RawSlotRootMapping s0 sf mb len ∧
            (actB &&& 0x1f#8).toNat = min (4080 / slotStride sc - 1) (cnt - 1) ∧
            totalLiveEffCost next = totalLiveEffCost st ∧ totalLiveCount next = totalLiveCount st ∧
            (∀ a, InRegion ((rawSlotRootGroup m mb sc (cnt - 1) (len / 4096) actB).slotStart 0)
              (rawSlotRootGroup m mb sc (cnt - 1) (len / 4096) actB).stride a → next.byteVal a = 0#8)⌝ ∗
          MallocngCoreStInflightA inflight γ A s0.brkStart s0.brk liveCost peakCost next ∗
          MallocngRuntime A tp ∗ stackFrame s0 224 ∗ Saved ∗ F))
      (fun sf => ⌜RawSlotRootMapOom s0 sf len⌝) := by
  intro A C Saved
  have hmp : len / 4096 * 4096 = len := Nat.div_mul_cancel hOk.2.2.2.1
  obtain ⟨CtxRest, hCtxSp, hCtxFd⟩ := ctx_split_fields A.ctx C
    (by simpa only [C, rawSlotRootPreparedCtx] using hwf.ctx_lens.1)
    (by simpa only [C, rawSlotRootPreparedCtx] using hwf.ctx_lens.2.1) hUnmap hBounces
  unfold MallocngRuntime
  simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  apply SepWP.exists_elim
  intro errnoVal
  let MapF := ((A.ctx + 80#64) ↦₆₄* st.ctx.active) ∗
    ((A.ctx + 464#64) ↦₆₄* st.ctx.usageByClass) ∗
    ((A.ctx + 848#64) ↦ₛ unmap) ∗ ((A.ctx + 880#64) ↦ₛ bounces) ∗
    ((A.ctx + 912#64) ↦₈ seq) ∗ CtxRest ∗ rawMallocSeqCoreRest γ A st ∗
    (m ↦₆₄ 0#64) ∗ (m + 8#64) ↦₆₄ 0#64 ∗ (m + 16#64) ↦₆₄ 0#64 ∗
    (m + 24#64) ↦₃₂ 0#32 ∗ (m + 28#64) ↦₃₂ 0#32 ∗
    (A.libc + 3#64) ↦₈ 0#8 ∗ (A.libc + 48#64) ↦₆₄ 4096#64 ∗ Saved ∗ F
  have hm := raw_slot_root_map s0 sc cnt len m tp counter errnoVal MapF hsc hOk hpc hrun hsAl htp
    hx19 hx20 hx22 hx24 hx26 hcl
  refine SepWP.weaken_pre ?_ (SepWP.seq hm ?_)
  · apply Entails.of_eq
    rw [hCtxSp, split_rep40_zero m]
    dsimp only [C, rawSlotRootPreparedCtx, MapF]
    ac_rfl
  rintro sm Q hpcm hrunm ⟨mb, hMapping, hspm, halm, hvm, hpotm, hclm,
    h0m, h1m, h2m, h19m, h20m, h21m, h22m, h23m, h28m, rfl⟩
  have hMapBrk := hMapping.2.2.2.2.1
  have hProc := hMapping.2.2.2.2.2.1
  have hwfm : MallocngWFInflight inflight A.base sm.brkStart sm.brk liveCost peakCost st := by
    rw [hProc.2.2.2.1, hMapBrk]; exact hwf
  let PubF := ((tp - 0xa4#64) ↦₃₂ errnoVal) ∗ (A.libc + 3#64) ↦₈ 0#8 ∗
    (A.libc + 48#64) ↦₆₄ 4096#64 ∗ stackFrame s0 224 ∗ F
  have hp := raw_slot_root_publish_core sm saved st sc cnt (len / 4096) inflight liveCost peakCost γ
    m mb (counter + 1#32) unmap bounces seq tail PubF hwfm hsc hscU hAct hRes
    (hmp.symm ▸ hOk) hscPos hMapping.1 hMapping.2.2.1 (by rw [hmp]; exact hMapping.2.2.2.1) hUnmap hBounces hBnc
    hpcm hrunm (hspm.trans hsp) halm (hvm.trans hvr) h19m h0m h1m h2m
    (h21m.trans hx21) h22m (h23m.trans hx23) h28m hclm
  have hp' := SepWP.mono hp (fun _ _ _ _ h => h)
    (oom' := fun sf => ⌜RawSlotRootMapOom s0 sf len⌝) (by intro sf R _ ho; simp at ho)
  refine SepWP.weaken_pre ?_ (SepWP.mono hp' ?_)
  · apply Entails.of_eq
    have hctx := hCtxFd (counter + 1#32) st.ctx.active st.ctx.usageByClass unmap bounces seq
      hwf.ctx_lens.1 hwf.ctx_lens.2.1 hUnmap hBounces
    dsimp only [C, rawSlotRootPreparedCtx] at hctx
    dsimp only [PubF, MapF, rawSlotRootPreparedCtx, A, Saved]
    dsimp only [A] at hctx
    rw [← hctx, hmp]
    ac_rfl
  rintro sf Qf _ _ ⟨⟨hspf, hcs, hpres, hclf, h0f⟩, hQf⟩
  refine ⟨⟨hspf, hcs, ?_, hclf, h0f⟩, ?_⟩
  · have hp : physPlusRw sf = physPlusRw sm := by
      simp only [physPlusRw, hpres.2.1, rwBytes_congr (fun a => congrFun hpres.2.2 a)]
    exact hp.trans hpotm
  apply Entails.trans hQf
  apply Entails.sepExists_elim
  intro actB
  apply Entails.pure_left
  rintro ⟨hActB, hCost, hCount, hZero⟩
  apply Entails.sepExists_right mb
  apply Entails.sepExists_right actB
  apply Entails.sepExists_right errnoVal
  apply Entails.pure_right ⟨raw_slot_root_mapping_after_publish hMapping hpres, hActB, hCost, hCount, hZero⟩
  simp only [hProc.2.2.2.1, hMapBrk, PubF]
  apply Entails.of_eq
  dsimp only [Saved, AllocSlotSaved12]
  ac_rfl

end CaseStudies.AlloyRlp.Proofs.Raw
