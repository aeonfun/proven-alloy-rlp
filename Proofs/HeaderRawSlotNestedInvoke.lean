module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawSlotRecursiveModel

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
set_option Elab.async false

/-- The actual nested request, recursive call and complete suffix through
RET. The local recursion hypothesis is at a strictly smaller depth and is
discharged by the surrounding depth induction. No decoder premise is added. -/
theorem raw_slot_nested_invoke [RlpRawPlaced]
    (saved entry sm sr count sn : State) (st0 st st1 : MallocngSt) (m tp : BitVec 64)
    (sc req cnt inflight liveCost peakCost peakCount : Nat) (γ : GhostName) (F : SepProp)
    (hsc : sc < 48) (hReq : req ≤ nominalSlotCap sc) (hv : ValidNestedCnt sc cnt)
    (hInflight : inflight + allocSlotDepthBound sc ≤ 6)
    (hCount : totalLiveCount st ≤ peakCount)
    (hh : RawSlotGroupCountHistory entry sm sr count st st1 m sc peakCount)
    (hcn : RawSlotPureStatePres count sn)
    (hp : RawSlotPureStatePres saved entry) (hPres : AllocSlotStPres sc st0 st)
    (hClaim : totalClaimedSlots st0 = 0 → totalClaimedSlots st = 0)
    (hAct : ∀ hi : sc < st.ctx.active.length, st.ctx.active[sc]'hi = 0#64)
    (hscA : sc < st.ctx.active.length)
    (hRec : RawSlotRecursiveStmt (sizeToClassUnits (cnt * sizeClass sc)))
    (hpc : sn.pc = rawPl26.base + allocSlotOff_nested) (hrun : sn.status = .Running)
    (hsp : sn.sp = saved.sp - 96#64) (hal : sn.spAligned = true)
    (htp : saved.tpidrEl0 = tp) (hvr : calleeSavedVRegs sn = calleeSavedVRegs saved)
    (h0 : sn.readReg64 .x0 = BitVec.ofNat 64 (cnt * slotStride sc))
    (h19 : sn.readReg64 .x19 = m) (h20 : sn.readReg64 .x20 = BitVec.ofNat 64 cnt)
    (h21 : sn.readReg64 .x21 = BitVec.ofNat 64 sc)
    (h22 : sn.readReg64 .x22 = pageOf (rawAllocatorAddrs rawMpl).ctx)
    (h23 : sn.readReg64 .x23 = BitVec.ofNat 64 sc)
    (h24 : sn.readReg64 .x24 = BitVec.ofNat 64 (slotStride sc))
    (h26 : sn.readReg64 .x26 = pageOf (rawAllocatorAddrs rawMpl).sizeClasses)
    (h28 : sn.readReg64 .x28 = BitVec.ofNat 64 cnt)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl sn.mem) :
    let A := rawAllocatorAddrs rawMpl
    let Saved := AllocSlotSaved12 saved.sp (saved.readReg64 .x29) (saved.readReg64 .x30)
      (saved.readReg64 .x19) (saved.readReg64 .x20) (saved.readReg64 .x21) (saved.readReg64 .x22)
      (saved.readReg64 .x23) (saved.readReg64 .x24) (saved.readReg64 .x25) (saved.readReg64 .x26)
      (saved.readReg64 .x27) (saved.readReg64 .x28)
    SepWP (rawPC26.rebase rawPl26.base (fun _ => none)) (saved.readReg64 .lr) sn
      (Saved ∗ stackFrameAt (saved.sp - 96#64) (allocSlotDepthBound sc * 96 + 224) ∗
        MallocngRoTablesA A ∗ (m ↦ₛ List.replicate 40 0#8) ∗
        MallocngCoreStInflightA (inflight + 1) γ A saved.brkStart sn.brk liveCost peakCost st1 ∗
        MallocngRuntime A tp ∗ F)
      (sepPostState (RawSlotRecursiveStable sc peakCount saved)
        (fun sf => rawSlotRecursivePost sc req inflight γ tp saved.brkStart liveCost peakCost peakCount st0 saved sf ∗ F))
      (fun sf => ⌜RawSlotRecursiveOom st0 saved sf sc peakCount⌝) := by
  intro A Saved
  let pSc := sizeToClassUnits (cnt * sizeClass sc)
  let needed := cnt * slotStride sc + 12
  obtain ⟨_, hLt, h24p, hFit, hDepth, hInflightP, hStackP⟩ :=
    raw_slot_nested_parent_bounds hsc hv hInflight
  have hpSc : pSc < 48 := by omega
  let RoRest := (A.medCntTab ↦ᵣ medCntTabBytes) ∗ (A.smallCntTab ↦ᵣ smallCntTabBytes) ∗
    (A.debruijnAlloc ↦ᵣ debruijn32Table)
  have hRo : MallocngRoTablesA A = (A.sizeClasses ↦ᵣ sizeClassBytes) ∗
      (A.debruijnFree ↦ᵣ debruijn32Table) ∗ RoRest := by
    dsimp only [MallocngRoTablesA, MallocngRoTablesAt, RoRest]
  let PrepF := RoRest ∗ Saved ∗ stackFrameAt (saved.sp - 96#64) (allocSlotDepthBound sc * 96 + 224) ∗
    (m ↦ₛ List.replicate 40 0#8) ∗
    MallocngCoreStInflightA (inflight + 1) γ A saved.brkStart sn.brk liveCost peakCost st1 ∗
    MallocngRuntime A tp ∗ F
  have hprep := SepWP.mono (raw_slot_nested_call_prep sn sc cnt PrepF hsc hv hpc hrun h0 h26)
    (fun _ _ _ _ h => h) (oom' := fun sf => ⌜RawSlotRecursiveOom st0 saved sf sc peakCount⌝)
    (by intro sf R _ ho; simp at ho)
  refine SepWP.weaken_pre (Entails.of_eq (by rw [hRo]; dsimp only [PrepF]; ac_rfl))
    (raw_slot_seq_loaded hcl hprep ?_)
  rintro call Q hpcC hrunC ⟨_, hspC, halC, hpC, hw0C, hx1C, hw25C, hlrC, hrC, hQ⟩ hclC
  apply SepWP.weaken_pre hQ
  let subFr := (allocSlotDepthBound pSc + 1) * 96 + 224
  let remFr := allocSlotDepthBound sc * 96 + 224 - subFr
  let Rest := stackFrameAt (saved.sp - 96#64 - BitVec.ofNat 64 subFr) remFr
  let CF := Saved ∗ Rest ∗ (m ↦ₛ List.replicate 40 0#8) ∗ F
  have hspCall : call.sp = saved.sp - 96#64 := hspC.trans hsp
  have halCall : call.spAligned = true := halC.trans hal
  have hStk : stackFrameAt (saved.sp - 96#64) (allocSlotDepthBound sc * 96 + 224) =
      stackFrame call subFr ∗ Rest := by
    have hd := allocSlotDepthBound_le_three sc
    have hdp := allocSlotDepthBound_le_three pSc
    rw [stackFrameAt_split_top (saved.sp - 96#64) subFr _ (by dsimp only [subFr]; omega) (by omega),
      solver_stackFrameAt_eq_memRegion (saved.sp - 96#64) subFr (by dsimp only [subFr]; omega)]
    dsimp only [stackFrame, Rest, remFr]
    rw [hspCall]
  obtain ⟨_, _, hc⟩ := hh.count
  have hcp := hc.2.2.2.2.2.2.2.2.2.1
  have hproc : MallocngProcPreserved saved call := MallocngProcPreserved.trans hp.1.1
    (MallocngProcPreserved.trans hh.entryCall.2.1.1.1 (MallocngProcPreserved.trans hh.metadata.2.2.1
      (MallocngProcPreserved.trans hcp.1.1 (MallocngProcPreserved.trans hcn.1.1 hpC.1.1))))
  have hRecCall := hRec needed (inflight + 1) hpSc hFit hInflightP γ tp liveCost peakCost peakCount st1
    (by rw [hh.caller.liveCount]; exact hCount) call hpcC hrunC halCall
    (hproc.2.2.1.trans htp)
    (by rw [hw0C, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega))
    (by rw [hx1C, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by have := hv.2.2.1; omega)) hclC
  rw [hlrC] at hRecCall
  have hRecCall' := SepWP.mono hRecCall (fun _ _ _ _ h => h)
    (oom' := fun sf => ⌜RawSlotRecursiveOom st0 saved sf sc peakCount⌝) (by
      intro sf R _ ho
      rw [satisfies_pure_sepConj] at ho ⊢
      exact ⟨.before hPres hp (.nested hh (hcn.trans hpC) hDepth ho.1), ho.2⟩)
  refine SepWP.weaken_pre ?_ (SepWP.seq (raw_slot_frame_state (F := CF) hRecCall') ?_)
  · apply Entails.of_eq
    dsimp only [PrepF, CF, A]
    rw [hStk, hRo, ← hpC.1.2.1, hproc.2.2.2.1]
    dsimp only [subFr, pSc, A]
    simp only [Nat.add_comm, Nat.mul_comm]
    ac_rfl
  rintro parent P hpcP hrunP ⟨⟨hspP, hcsP, hclP, hpotP, hrwP, hphysP⟩, hP⟩
  apply SepWP.weaken_pre hP
  conv =>
    arg 4
    dsimp only [rawSlotRecursivePost, rawSlotFullPostProp]
    simp only [sepExists_sepConj_left, sepConj_assoc]
  apply SepWP.exists_elim; intro Extra
  apply SepWP.exists_elim; intro st2
  apply SepWP.exists_elim; intro pIdx
  apply SepWP.pure_elim; intro hf
  change RawSlotFullFields pSc needed peakCount st1 st2 call parent pIdx at hf
  have hhist := raw_slot_nested_history hh (hcn.trans hpC) hLt (by omega)
    (by rw [hh.caller.active]; exact hscA) hf
  have hhist0 := raw_slot_nested_history_before hp hPres hClaim hAct hscA hhist
  obtain ⟨pg, hpg, hpScA, hpIdx, hpgSc, _, hPgMeta, hClaimed, _⟩ := hf.2.2.2.2.2.2.2.2.2.1
  have hspRet : parent.sp = saved.sp - 96#64 := hspP.trans hspCall
  have halRet : parent.spAligned = true := by
    simp only [State.spAligned, hspP]
    exact halCall
  have hvRet : calleeSavedVRegs parent = calleeSavedVRegs saved :=
    hcsP.2.2.2.2.2.2.2.2.2.2.2.trans (hpC.1.2.2.trans hvr)
  have h25Ret : parent.readReg32 .x25 = BitVec.ofNat 32 pSc := by
    simp only [State.readReg32, hcsP.2.2.2.2.2.2.1]
    exact hw25C
  have h19C := (hrC .x19 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h19
  have h20C := (hrC .x20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h20
  have h21C := (hrC .x21 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h21
  have h22C := (hrC .x22 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h22
  have h23C := (hrC .x23 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h23
  have h24C := (hrC .x24 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h24
  have h26C := (hrC .x26 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h26
  have h28C := (hrC .x28 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h28
  have hsuf := raw_slot_nested_full sc req cnt inflight peakCount hsc hv γ tp saved.brkStart m
    liveCost peakCost st0 st2 saved parent pSc pIdx pg (Extra ∗ F) h24p hLt hFit hpgSc hpg hpIdx
    hClaimed hpScA hPgMeta (hhist.activeZero hAct)
    hhist0.reserved hpcP hrunP hspRet halRet hvRet hf.2.2.2.2.2.2.2.1 h25Ret
    (hcsP.1.trans h19C) (hcsP.2.1.trans h20C) (hcsP.2.2.1.trans h21C)
    (hcsP.2.2.2.1.trans h22C) (hcsP.2.2.2.2.1.trans h23C)
    (hcsP.2.2.2.2.2.1.trans h24C) (hcsP.2.2.2.2.2.2.2.1.trans h26C)
    (hcsP.2.2.2.2.2.2.2.2.2.1.trans h28C) hclP hReq hhist0.relative hhist0.lowActive
    hhist0.noOrphan hhist0.delta hhist0.groups hhist0.process
  have hsuf' := SepWP.mono hsuf (fun _ _ _ _ h => h)
    (oom' := fun sf => ⌜RawSlotRecursiveOom st0 saved sf sc peakCount⌝) (by intro sf R _ ho; simp at ho)
  refine SepWP.weaken_pre ?_ (SepWP.mono hsuf' ?_)
  · apply Entails.of_eq
    dsimp only [CF, A, Saved]
    rw [hStk, hproc.2.2.2.1]
    dsimp only [subFr, pSc, A]
    simp only [Nat.add_comm, Nat.mul_comm]
    ac_rfl
  rintro sf Qf _ _ ⟨⟨hspF, hcsF, hpF, hclF⟩, hQf⟩
  have hpermCall : call.mem.perm = sr.mem.perm := hpC.2.2.trans (hcn.2.2.trans hcp.2.2)
  have hrwCall : rwBytes call.mem = rwBytes sr.mem := rwBytes_congr (fun a => congrFun hpermCall a)
  have hphysCall : call.physMemAvail = sr.physMemAvail := hpC.2.1.trans (hcn.2.1.trans hcp.2.1)
  have hrwF : rwBytes sf.mem = rwBytes parent.mem := rwBytes_congr (fun a => congrFun hpF.2.2 a)
  have hpotCall : physPlusRw call = physPlusRw sr := by simp only [physPlusRw, hphysCall, hrwCall]
  have hpotEntry : physPlusRw sm = physPlusRw saved := by
    simp only [physPlusRw, hh.entryCall.2.2.1, hh.entryCall.2.1.2.1, hp.2.1,
      rwBytes_congr (fun a => congrFun hp.2.2 a)]
  have hb := raw_slot_physical_bound_nested (peakCount := peakCount) hDepth
  refine ⟨⟨hspF, hcsF, hclF, ?_, ?_, ?_⟩, Entails.trans hQf ?_⟩
  · have hfPot : physPlusRw sf = physPlusRw parent := by simp only [physPlusRw, hrwF, hpF.2.1]
    rw [hfPot]
    have hmeta := hh.metadata.2.2.2.1
    omega
  · have hrwSaved : rwBytes entry.mem = rwBytes saved.mem := rwBytes_congr (fun a => congrFun hp.2.2 a)
    have hmeta := hh.rwGrowth
    omega
  · have hmeta := hh.physicalCharge
    have hfPhys := hpF.2.1
    have hentryPhys := hp.2.1
    omega
  · refine Entails.trans (Entails.of_eq (sepConj_assoc _ _ _).symm) ?_
    apply sepConj_mono_left
    exact Entails.sepExists_intro Extra

end CaseStudies.AlloyRlp.Proofs.Raw
