module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawSlotPotential
public import CaseStudies.AlloyRlp.Proofs.HeaderRawMallocSlotFields
public import CaseStudies.AlloyRlp.Proofs.HeaderRawMallocSlotResumeCore

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
set_option Elab.async false

def RawMallocPotentialReturned [RlpRawPlaced] (peakCount : Nat) (entry sf : State) : Prop :=
  sf.sp = entry.sp ∧ CalleeSavedPreserved entry sf ∧ MallocngProcPreserved entry sf ∧
    alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl sf.mem ∧ physPlusRw entry ≤ physPlusRw sf ∧
    entry.physMemAvail ≤ sf.physMemAvail + rawMallocPhysicalBound (entry.readReg64 .x0).toNat peakCount

abbrev rawMallocRetainedPost [RlpRawPlaced] (γ : GhostName) (tp brkStart : BitVec 64)
    (bud : MallocngBudget) (ivs : List (BitVec 64 × Nat)) (req : Nat) (entry sf : State) : SepProp :=
  ∃∗ Extra : SepProp, rawMallocSuccessPost γ tp brkStart bud ivs req entry sf ∗ Extra

/-- Actual small-malloc slow continuation: request, recursive call, resume,
unlock, slot framing, live authority update and restoring RET. The original
caller post and every extra accepted-brk mapping token are retained. -/
theorem raw_malloc_slow_return [RlpRawPlaced]
    (entry s : State) (st : MallocngSt) (bud : MallocngBudget) (γ : GhostName) (tp req : BitVec 64)
    (sc : Nat) (ivs : List (BitVec 64 × Nat))
    (hc : MallocngCountIvsWF bud ivs st) (hd : RawMallocSmallDispatch entry s req sc)
    (hsmall : req.toNat ≤ 131051) (hal : entry.spAligned = true) (htp : entry.tpidrEl0 = tp)
    (hpc : s.pc = rawPl27.base + 756#64) (hrun : s.status = .Running) :
    SepWP (rawPC27.rebase rawPl27.base (fun _ => none)) (entry.readReg64 .lr) s
      (rawMallocSmallStorage entry st bud γ tp)
      (sepPostState (RawMallocPotentialReturned bud.peakCount entry)
        (rawMallocRetainedPost γ tp entry.brkStart bud ivs req.toNat entry))
      (fun sf => ⌜∃ call : State, RawMallocSmallDispatch entry call req sc ∧
        RawSlotRecursiveOom st call sf sc bud.peakCount⌝) := by
  refine SepWP.seq (raw_malloc_slot_call entry s st bud γ tp req sc ivs hc hd hal htp hpc hrun) ?_
  rintro returned Q hpcR hrunR ⟨⟨hspR, hclR⟩, hQ⟩
  apply SepWP.weaken_pre hQ
  conv =>
    arg 4
    unfold rawMallocSlotCallStorage
    simp only [sepExists_sepConj_left, sepConj_assoc]
  apply SepWP.exists_elim; intro call
  apply SepWP.pure_elim; rintro ⟨hh, hwf0⟩
  conv =>
    arg 4
    dsimp only [rawSlotRecursivePost, rawSlotFullPostProp]
    simp only [sepExists_sepConj_left, sepConj_assoc]
  apply SepWP.exists_elim; intro Extra
  apply SepWP.exists_elim; intro st1
  apply SepWP.exists_elim; intro idx
  apply SepWP.pure_elim; intro hf
  change RawSlotFullFields sc req.toNat bud.peakCount st st1 call returned idx at hf
  obtain ⟨hRes, hCnt, hMeta, hGrp, hNo, hDelta⟩ := raw_malloc_slot_join_fields hwf0 hc hh.dispatch hf
  obtain ⟨g, hg, hAct, hIdx, hSc, hFit, hGMeta, hClaim, hZero⟩ := hf.2.2.2.2.2.2.2.2.2.1
  have hIdx31 := hf.2.2.2.2.2.2.2.2.1
  have h0Ret := hf.2.2.2.2.2.2.2.1
  have hProcRet : MallocngProcPreserved entry returned := MallocngProcPreserved.trans hh.dispatch.process hf.1
  have hCs := hh.stable.2.1
  have hHighRet : RawMallocEnframePreserved entry returned (entry.sp - 80#64) returned.physMemAvail := by
    refine ⟨⟨hCs.2.2.2.2.2.2.2.1.trans hh.dispatch.high.1.1,
      hCs.2.2.2.2.2.2.2.2.1.trans hh.dispatch.high.1.2.1,
      hCs.2.2.2.2.2.2.2.2.2.1.trans hh.dispatch.high.1.2.2.1,
      hCs.2.2.2.2.2.2.2.2.2.2.2.trans hh.dispatch.high.1.2.2.2⟩,
      hCs.2.2.2.2.2.2.2.2.2.2.1.trans hh.dispatch.high.2.1, rfl⟩
  let subFr := (allocSlotDepthBound sc + 1) * 96 + 224
  let Tail := stackFrameAt (entry.sp - 80#64 - BitVec.ofNat 64 subFr) (624 - subFr)
  have hSub : subFr ≤ 624 := by have := allocSlotDepthBound_le_three sc; dsimp only [subFr]; omega
  have hStack : stackFrameAt (entry.sp - 80#64) 624 = stackFrame call subFr ∗ Tail := by
    rw [stackFrameAt_split_top (entry.sp - 80#64) subFr 624 hSub (by decide),
      solver_stackFrameAt_eq_memRegion (entry.sp - 80#64) subFr (by omega)]
    dsimp only [stackFrame, Tail]
    rw [hh.dispatch.sp]
  let Core := MallocngCoreStInflightA 1 γ (rawAllocatorAddrs rawMpl) entry.brkStart returned.brk
    bud.liveCost bud.peakCost st1
  let Frame := MallocngRoTablesA (rawAllocatorAddrs rawMpl) ∗ MallocngRuntime (rawAllocatorAddrs rawMpl) tp ∗
    MallocImplSavedRegs entry (entry.sp - 80#64) ∗ stackFrameAt (entry.sp - 80#64) 624 ∗ Extra
  have hPre : (stackFrame call ((allocSlotDepthBound sc + 1) * 96 + 224) ∗
      MallocngRoTablesA (rawAllocatorAddrs rawMpl) ∗ MallocngRuntime (rawAllocatorAddrs rawMpl) tp ∗
      MallocngCoreStInflightA (0 + 1) γ (rawAllocatorAddrs rawMpl) entry.brkStart returned.brk
        bud.liveCost bud.peakCost st1 ∗ Extra ∗ MallocImplSavedRegs entry (entry.sp - 80#64) ∗ Tail) =
      Core ∗ Frame := by
    dsimp only [Core, Frame]
    rw [hStack]
    dsimp only [subFr]
    simp only [Nat.add_comm, Nat.mul_comm]
    ac_rfl
  refine SepWP.weaken_pre (Entails.of_eq hPre) ?_
  apply sepWP_coreSt_wf
  intro hwf1
  have hResume := raw_malloc_slot_resume_core returned st1 1 bud.liveCost bud.peakCost γ sc idx
    hh.dispatch.classBound hIdx31 hpcR hrunR h0Ret (hCs.1.trans hh.dispatch.classReg)
    (hCs.2.2.2.2.2.1.trans hh.dispatch.lock) (hCs.2.2.2.2.2.2.1.trans hh.dispatch.context)
  have hResume' := SepWP.mono hResume (fun _ _ _ _ h => h)
    (oom' := fun sf => ⌜∃ call : State, RawMallocSmallDispatch entry call req sc ∧
      RawSlotRecursiveOom st call sf sc bud.peakCount⌝) (by intro sf R _ ho; simp at ho)
  refine SepWP.weaken_pre ?_ (heapVecU8_seq_frame hResume' (F := Frame) ?_)
  · rw [hProcRet.2.2.2.1]
    exact Entails.refl _
  rintro unlock P hpcU hrunU ⟨⟨hspU, hbrkU, hmemU, hprocU, hhighU,
    h0U, h19U, h20U, h21U, h22U, h23U⟩, hP⟩
  apply SepWP.weaken_pre (sepConj_mono_left hP)
  have hclU : alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl unlock.mem := hmemU.symm ▸ hclR
  have halU : unlock.spAligned = true := by
    simpa only [State.spAligned, hspU, hspR] using spAligned_sub entry.sp 80#64 hal
  have hUnlock := raw_malloc_unlock_core unlock st1 1 bud.liveCost bud.peakCost γ
    hpcU hrunU halU h0U hclU
  have hUnlock' := SepWP.mono hUnlock (fun _ _ _ _ h => h)
    (oom' := fun sf => ⌜∃ call : State, RawMallocSmallDispatch entry call req sc ∧
      RawSlotRecursiveOom st call sf sc bud.peakCount⌝) (by intro sf R _ ho; simp at ho)
  refine SepWP.weaken_pre ?_ (heapVecU8_seq_frame hUnlock' (F := Frame) ?_)
  · rw [hprocU.2.2.2.1, hbrkU]
    exact Entails.refl _
  rintro joined PJ hpcJ hrunJ ⟨⟨hspJ, hcsJ, hprocJ, hbrkJ, hmemJ, hphysJ, hpotJ, hclJ⟩, hPJ⟩
  apply SepWP.weaken_pre (sepConj_mono_left hPJ)
  have hProcJ : MallocngProcPreserved entry joined :=
    MallocngProcPreserved.trans hProcRet (MallocngProcPreserved.trans hprocU hprocJ)
  have hHighU : RawMallocEnframePreserved entry unlock (entry.sp - 80#64) returned.physMemAvail :=
    raw_malloc_enframe_preserved_step hHighRet hhighU.1.1 hhighU.1.2.1 hhighU.1.2.2.1
      hhighU.1.2.2.2 hhighU.2.1 hhighU.2.2
  have hHighJ : RawMallocEnframePreserved entry joined (entry.sp - 80#64) returned.physMemAvail :=
    raw_malloc_enframe_preserved_step hHighU hcsJ.2.2.2.2.2.2.2.1 hcsJ.2.2.2.2.2.2.2.2.1
      hcsJ.2.2.2.2.2.2.2.2.2.1 hcsJ.2.2.2.2.2.2.2.2.2.2.2
      hcsJ.2.2.2.2.2.2.2.2.2.2.1 hphysJ
  have hpermJ : joined.mem.perm = returned.mem.perm := by rw [hmemJ, hmemU]
  have hnoJ := hNo
  have hdeltaJ := mappedDelta_perm_right hDelta hpermJ
  have hnoJ' : MallocngNoOrphanMappings ivs (dynamicRootRegions st1) entry.mem joined.mem := by
    simpa only [MallocngNoOrphanMappings, hpermJ] using hnoJ
  obtain ⟨hActJ, h22J⟩ := h22U
  have hJoin := raw_malloc_join_suffix (γ := γ) (s0 := entry) (s := joined) (st0 := st) (st1 := st1)
    (g := g) (phys := returned.physMemAvail)
    (oom := fun sf => ⌜∃ call : State, RawMallocSmallDispatch entry call req sc ∧
      RawSlotRecursiveOom st call sf sc bud.peakCount⌝)
    hclJ hc hCnt hMeta hGrp hnoJ' (by
      rw [hbrkJ, hbrkU]
      exact hwf1)
    hRes hg hIdx hClaim (by unfold MallocngMaxAllocSize; omega) hFit
    (by simpa only [hSc] using hh.dispatch.previous)
    (by simpa only [hSc] using hh.dispatch.special)
    (by simpa only [hSc] using hh.dispatch.specialCost)
    (fun he => by rw [hSc] at he; have := hh.dispatch.classBound; omega)
    (fun he => by rw [hSc] at he; have := hh.dispatch.classBound; omega)
    hZero htp rfl hdeltaJ hpcJ hrunJ (hspJ.trans (hspU.trans hspR))
    (by simpa only [State.spAligned, beq_iff_eq] using hal)
    hProcJ hHighJ (hcsJ.1.trans h19U)
    (by simpa using hcsJ.2.1.trans (h20U.trans (hCs.2.1.trans hh.dispatch.request)))
    (hcsJ.2.2.1.trans h21U) (hcsJ.2.2.2.1.trans (h22J.trans hGMeta.symm))
    (hcsJ.2.2.2.2.1.trans h23U)
  have hJoin' := SepWP.mono_frozen
    (post' := sepPostState (fun sf => sf.sp = entry.sp ∧ CalleeSavedPreserved entry sf ∧
      MallocngProcPreserved entry sf ∧ alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl sf.mem ∧
      sf.physMemAvail = returned.physMemAvail ∧ sf.mem.perm = returned.mem.perm)
      (rawMallocSuccessPost γ tp entry.brkStart bud ivs req.toNat entry))
    (Φ := alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl)
    (fun _ _ h hf => h.of_keepsFrozen hf) hclJ hJoin (by
      rintro sf Qf _ _ hclF ⟨hQf, hspF, hcsF, hphysF, hbrkF, hpermF, hprocF⟩
      exact ⟨⟨hspF, hcsF, hprocF, hclF, hphysF.trans hHighJ.2.2, hpermF.trans hpermJ⟩, hQf⟩)
  refine SepWP.weaken_pre ?_ (SepWP.mono (raw_slot_frame_state (F := Extra) hJoin') ?_)
  · apply Entails.of_eq
    dsimp only [Frame]
    rw [hprocU.2.2.2.1, hProcRet.2.2.2.1, hbrkJ, hbrkU]
    ac_rfl
  rintro sf Qf _ _ ⟨⟨hspF, hcsF, hprocF, hclF, hphysF, hpermF⟩, hQf⟩
  have hPotF : physPlusRw sf = physPlusRw returned := by
    simp only [physPlusRw, hphysF, rwBytes_congr (fun a => congrFun hpermF a)]
  have hPotCall : physPlusRw call = physPlusRw entry := by
    simp only [physPlusRw, hh.dispatch.high.2.2,
      rwBytes_congr (fun a => congrFun hh.dispatch.perm a)]
  refine ⟨⟨hspF, hcsF, hprocF, hclF, ?_, ?_⟩, Entails.trans hQf (Entails.sepExists_intro Extra)⟩
  · rw [hPotF, ← hPotCall]
    exact hh.stable.2.2.2.1
  · have hb := raw_slot_charge_le_malloc sc (entry.readReg64 .x0).toNat bud.peakCount
    have hc := hh.stable.2.2.2.2.2
    have he := hh.dispatch.high.2.2
    omega

end CaseStudies.AlloyRlp.Proofs.Raw
