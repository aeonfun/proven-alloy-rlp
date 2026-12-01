module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawSlotRootAbsorb

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
set_option Elab.async false

/-- Context immediately before root publication; actual earlier blocks
have already updated sequence history, bounces and the mmap counter. -/
def rawSlotRootPreparedCtx (st : MallocngSt) (counter : BitVec 32)
    (unmap bounces : List (BitVec 8)) (seq : BitVec 8) : CtxFields :=
  { st.ctx with mmapCounter := counter, unmapSeq := unmap, bounces := bounces, seq := seq }

/-- Actual root publication through RET, with the complete original heap
resealed around the real descriptor and fresh mapping. Root disjointness is
derived from owned bytes and mapping tokens, rather than a caller premise. -/
theorem raw_slot_root_publish_core [RlpRawPlaced] (s0 saved : State) (st : MallocngSt)
    (sc cnt maplen inflight liveCost peakCost : Nat) (γ : GhostName)
    (m mb : BitVec 64) (counter : BitVec 32) (unmap bounces : List (BitVec 8))
    (seq : BitVec 8) (tail : List (BitVec 64)) (F : SepProp)
    (hwf : MallocngWFInflight inflight (rawAllocatorAddrs rawMpl).base
      s0.brkStart s0.brk liveCost peakCost st)
    (hsc : sc < 48) (hscU : sc < st.ctx.usageByClass.length)
    (hAct : ∀ h : sc < st.ctx.active.length, st.ctx.active[sc]'h = 0#64)
    (hRes : st.reservedMetas = m :: tail) (hOk : RootMmapParamsOk sc cnt (maplen * 4096))
    (hscPos : 0 < sc) (hMbNe : mb ≠ 0#64) (hMbAl : 4096 ∣ mb.toNat)
    (hMbHi : mb.toNat + maplen * 4096 ≤ 2^48)
    (hUnmap : unmap.length = 32) (hBounces : bounces.length = 32)
    (hBnc : ∀ b ∈ bounces, b.toNat ≤ 150)
    (hpc : s0.pc = rawPl26.base + allocSlotOff_pub_add) (hrun : s0.status = .Running)
    (hsp : s0.sp = saved.sp - 96#64) (hsAl : s0.spAligned = true)
    (hvr : calleeSavedVRegs s0 = calleeSavedVRegs saved)
    (hx19 : s0.readReg64 .x19 = m) (hx0 : s0.readReg64 .x0 = mb)
    (hx1 : s0.readReg64 .x1 = BitVec.ofNat 64 (min (4080 / slotStride sc - 1) (cnt - 1)))
    (hx2 : s0.readReg64 .x2 = BitVec.ofNat 64 (cnt - 1))
    (hx21 : s0.readReg64 .x21 = BitVec.ofNat 64 sc)
    (hx22 : s0.readReg64 .x22 = pageOf (rawAllocatorAddrs rawMpl).ctx)
    (hx23 : s0.readReg64 .x23 = BitVec.ofNat 64 sc)
    (hx28 : s0.readReg64 .x28 = BitVec.ofNat 64 cnt)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl s0.mem) :
    let A := rawAllocatorAddrs rawMpl
    let C := rawSlotRootPreparedCtx st counter unmap bounces seq
    let Saved := AllocSlotSaved12 saved.sp (saved.readReg64 .x29) (saved.readReg64 .x30)
      (saved.readReg64 .x19) (saved.readReg64 .x20) (saved.readReg64 .x21) (saved.readReg64 .x22)
      (saved.readReg64 .x23) (saved.readReg64 .x24) (saved.readReg64 .x25) (saved.readReg64 .x26)
      (saved.readReg64 .x27) (saved.readReg64 .x28)
    SepWP (rawPC26.rebase rawPl26.base (fun _ => none)) (saved.readReg64 .lr) s0
      ((A.ctx ↦ₛ C.toBytes) ∗ rawMallocSeqCoreRest γ A st ∗
       (m ↦₆₄ 0#64) ∗ (m + 8#64) ↦₆₄ 0#64 ∗ (m + 16#64) ↦₆₄ 0#64 ∗
       (m + 24#64) ↦₃₂ 0#32 ∗ (m + 28#64) ↦₃₂ 0#32 ∗
       (m + 32#64) ↦₆₄ (BitVec.ofNat 64 maplen <<< 12) ∗
       (mb ↦ₛ List.replicate (maplen * 4096) 0#8) ∗ memMapped mb (maplen * 4096) ∗ Saved ∗ F)
      (sepPostState (fun sf => sf.sp = saved.sp ∧ CalleeSavedPreserved saved sf ∧
        RawSlotPureStatePres s0 sf ∧ alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl sf.mem ∧
        sf.readReg64 .x0 = 0#64)
        (fun _ => ∃∗ actB : BitVec 8,
          let next := rawSlotRootState st m mb sc (cnt - 1) maplen actB counter unmap bounces seq tail hscU
          ⌜(actB &&& 0x1f#8).toNat = min (4080 / slotStride sc - 1) (cnt - 1) ∧
            totalLiveEffCost next = totalLiveEffCost st ∧ totalLiveCount next = totalLiveCount st ∧
            (∀ a, InRegion ((rawSlotRootGroup m mb sc (cnt - 1) maplen actB).slotStart 0)
              (rawSlotRootGroup m mb sc (cnt - 1) maplen actB).stride a → next.byteVal a = 0#8)⌝ ∗
          MallocngCoreStInflightA inflight γ A s0.brkStart s0.brk liveCost peakCost next ∗ Saved ∗ F))
      (fun _ => ⌜False⌝) := by
  intro A C Saved
  obtain ⟨hlo, hhi, hlenLo, _, hlenHi, h25, hlast0, hcap⟩ := hOk
  have hmp : 0 < maplen := by omega
  have hscA : sc < st.ctx.active.length := by rw [hwf.ctx_lens.1]; exact hsc
  have hscL : sc < st.activeLists.length := by rw [hwf.ctx_lens.2.2.2.2.2]; exact hsc
  obtain ⟨CtxRest, hCtxSp, hCtxFd⟩ := ctx_split_fields A.ctx C
    (by simpa only [C, rawSlotRootPreparedCtx] using hwf.ctx_lens.1)
    (by simpa only [C, rawSlotRootPreparedCtx] using hwf.ctx_lens.2.1) hUnmap hBounces
  obtain ⟨ActRest, hActSp, hActUp⟩ := words64_focus_set (A.ctx + 80#64) st.ctx.active sc hscA
  obtain ⟨UseRest, hUseSp, hUseUp⟩ := words64_focus_set (A.ctx + 464#64) st.ctx.usageByClass sc hscU
  apply SepWP.with_sat
  rintro ⟨R, hm⟩
  have hmDisj : ∃ R', s0.mem ⊨ (mb ↦ₛ List.replicate (maplen * 4096) 0#8) ∗
      memMapped mb (maplen * 4096) ∗ ByteMap st.masterDom (OwnedRwByte st) st.byteVal ∗
      ProtNoneByteMap st.masterDom (OwnedProtNoneByte st) st.byteVal ∗
      MappedSet st.masterDom (OwnedMappedByte st) ∗ R' := by
    unfold rawMallocSeqCoreRest rawMetaCoreRest at hm
    exact ⟨?_, by revert R hm; sep_frame⟩
  obtain ⟨R', hdisjSat⟩ := hmDisj
  obtain ⟨hMbLo, hDisj⟩ := fresh_mmap_disjoint_placed hwf hmp hMbNe hMbAl hMbHi hdisjSat
  let PubF := rawMallocSeqCoreRest γ A st ∗
    (A.ctx + 12#64) ↦₃₂ counter ∗ ActRest ∗ UseRest ∗
    (A.ctx + 848#64) ↦ₛ unmap ∗ (A.ctx + 880#64) ↦ₛ bounces ∗
    (A.ctx + 912#64) ↦₈ seq ∗ CtxRest ∗
    (mb + 9#64) ↦ₛ List.replicate (maplen * 4096 - 9) 0#8 ∗ memMapped mb (maplen * 4096) ∗ F
  refine SepWP.weaken_pre (P' := (A.ctx + 80#64 + BitVec.ofNat 64 (8 * sc)) ↦₆₄ 0#64 ∗
    (A.ctx + 464#64 + BitVec.ofNat 64 (8 * sc)) ↦₆₄ st.ctx.usageByClass[sc]'hscU ∗
    (m ↦₆₄ 0#64) ∗ (m + 8#64) ↦₆₄ 0#64 ∗ (m + 16#64) ↦₆₄ 0#64 ∗
    (m + 24#64) ↦₃₂ 0#32 ∗ (m + 28#64) ↦₃₂ 0#32 ∗
    (m + 32#64) ↦₆₄ (BitVec.ofNat 64 maplen <<< 12) ∗
    (mb ↦₆₄ 0#64) ∗ (mb + 8#64) ↦₈ 0#8 ∗ Saved ∗ PubF) ?_ ?_
  · apply Entails.of_eq
    rw [hCtxSp]
    dsimp only [C, rawSlotRootPreparedCtx] at *
    rw [hActSp, hAct hscA, hUseSp, split_mmap_hdr9 mb (n := maplen * 4096) (by omega)]
    dsimp only [PubF]
    ac_rfl
  simp only [Saved, AllocSlotSaved12, sepConj_assoc]
  have hp := raw_slot_publish_new_group saved.sp (saved.readReg64 .x30) m mb
    (st.ctx.usageByClass[sc]'hscU) 0#64 0#64 0#32 0#32 0#8
    (saved.readReg64 .x19) (saved.readReg64 .x20) (saved.readReg64 .x21) (saved.readReg64 .x22)
    (saved.readReg64 .x23) (saved.readReg64 .x24) (saved.readReg64 .x25) (saved.readReg64 .x26)
    (saved.readReg64 .x27) (saved.readReg64 .x28) (saved.readReg64 .x29)
    sc (min (4080 / slotStride sc - 1) (cnt - 1)) (cnt - 1) maplen none 0 true PubF (fun _ => ⌜False⌝)
    hsc (by omega) (Nat.min_le_right _ _) hpc hrun hsp hsAl hx22 hx23 hx21 hx19 hx0 hx1 hx2
    (by simpa only [Nat.sub_add_cancel hlo] using hx28) hcl
  refine SepWP.mono_frozen (Φ := alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl)
    (fun _ _ h hf => h.of_keepsFrozen hf) hcl hp ?_
  rintro sf Q _ _ hclf ⟨_, hspf, _, hpres, _, h0f, h19f, h20f, h21f, h22f, h23f, h24f,
    h25f, h26f, h27f, h28f, h29f, _, actB, hActB, hQ⟩
  have ha := raw_slot_root_absorb inflight liveCost peakCost γ A s0.brkStart s0.brk st
    m mb sc (cnt - 1) maplen actB counter unmap bounces seq tail hwf hsc hscA hscL hscU (hAct hscA)
    hRes hmp hMbLo (Nat.mod_eq_zero_of_dvd hMbAl) hMbHi h25 hlenHi
    (fun h => hlast0 (by omega)) (by omega) (by rw [hActB]; exact Nat.min_le_right _ _)
    (fun _ => hscPos) (by simpa only [Nat.sub_add_cancel hlo, Nat.mul_div_cancel _ (by decide : 0 < (4096 : Nat))] using hcap) hDisj hUnmap hBounces hBnc
  rcases ha with ⟨_, hCost, hCount, hZero, hAbs⟩
  refine ⟨⟨hspf, calleeSaved_of_epilogue h19f h20f h21f h22f h23f h24f h25f h26f h27f h28f h29f
    (hpres.1.2.2.trans hvr), hpres, hclf, h0f⟩, ?_⟩
  apply Entails.trans (Entails.of_eq hQ)
  apply Entails.sepExists_right actB
  apply Entails.pure_right ⟨hActB, hCost, hCount, hZero⟩
  have hAbsF := sepConj_mono_left (Q := Saved ∗ F) hAbs
  simp only [Saved, AllocSlotSaved12, sepConj_assoc] at hAbsF
  refine Entails.trans ?_ hAbsF
  apply Entails.of_eq
  dsimp only [PubF, Saved, AllocSlotSaved12, rawSlotRootState, rawSlotRootGroup, GroupDesc.cnt]
  have hCtxEq := hCtxFd counter (st.ctx.active.set sc m)
    (st.ctx.usageByClass.set sc (st.ctx.usageByClass[sc]'hscU + BitVec.ofNat 64 (cnt - 1 + 1)))
    unmap bounces seq (by simp [hwf.ctx_lens.1]) (by simp [hwf.ctx_lens.2.1]) hUnmap hBounces
  dsimp only [C, rawSlotRootPreparedCtx] at hCtxEq
  rw [← hActUp m, ← hUseUp (st.ctx.usageByClass[sc]'hscU + BitVec.ofNat 64 (cnt - 1 + 1))] at hCtxEq
  rw [← hCtxEq, ← fold_mmap_hdr9 mb m actB (maplen * 4096 - 9)]
  rw [hActB]
  ac_rfl

end CaseStudies.AlloyRlp.Proofs.Raw
