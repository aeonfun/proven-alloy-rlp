module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawSlotCountCore

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
set_option Elab.async false

/-- History of the actual metadata call followed by actual count selection.
The metadata endpoint stays explicit because later count instructions change
callee-saved registers while preserving its mapping and physical effects. -/
structure RawSlotGroupCountHistory [RlpRawPlaced] (s0 sm sr sf : State)
    (st st' : MallocngSt) (m : BitVec 64) (sc peakCount : Nat) : Prop where
  entryCall : RawSlotGroupMetaPrefix s0 sm sc
  metadata : rawMetaReturnStable sm sr
  caller : RawMetaCallerFields st st' m peakCount
  noOrphan : MallocngNoOrphanMappings (dynamicRootRegions st) (dynamicRootRegions st') sm.mem sr.mem
  delta : MallocngMappedDelta 1 (allocMetaPlacedByteBound peakCount) sm.mem sr.mem
  upgrade : RawMetaUpgrade st sm sr
  rwGrowth : rwBytes sr.mem ≤ rwBytes s0.mem + 4096 + allocMetaPlacedByteBound peakCount
  physicalCharge : s0.physMemAvail ≤ sr.physMemAvail + 4096 + allocMetaPlacedByteBound peakCount
  count : ∃ hUse : sc < st'.ctx.usageByClass.length, ∃ cnt,
    RawSlotCountResult sr sf m (st'.ctx.usageByClass[sc]'hUse) sc cnt

def rawSlotGroupCountStorage [RlpRawPlaced] (s0 sf : State) (st : MallocngSt)
    (sc inflight liveCost peakCost peakCount : Nat) (γ : GhostName) (tp : BitVec 64) : SepProp :=
  ∃∗ sm : State, ∃∗ sr : State, ∃∗ st' : MallocngSt, ∃∗ m : BitVec 64,
    ⌜RawSlotGroupCountHistory s0 sm sr sf st st' m sc peakCount⌝ ∗
    (m ↦ₛ List.replicate 40 0#8) ∗
    MallocngCoreStInflightA (inflight + 1) γ (rawAllocatorAddrs rawMpl)
      sm.brkStart sf.brk liveCost peakCost st' ∗
    MallocngRuntime (rawAllocatorAddrs rawMpl) tp ∗ stackFrame sm 224 ∗
    (if sf.brk = sm.brk then emp else
      memMapped sm.brk (if st.ctx.initDone = 0#32 then 8192 else 4096)) ∗
    MallocngRoTablesA (rawAllocatorAddrs rawMpl)

/-- Original full-core group-allocation entry through every actual metadata
branch and both count-selection loops to block26+820. Metadata shortage is
the exact existing internal result. The class/inflight/live-count guards
are internal allocator bounds; initialization, syscalls and every callee
execute over the actual code. -/
theorem raw_slot_group_to_count [RlpRawPlaced] (s0 : State) (st : MallocngSt)
    (sc inflight liveCost peakCost peakCount : Nat) (γ : GhostName) (tp : BitVec 64)
    (hsc : sc < 48) (hInflight : inflight ≤ 7) (hCount : totalLiveCount st ≤ peakCount)
    (hpc : s0.pc = rawPl26.base + allocSlotOff_ag) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (htp : s0.tpidrEl0 = tp)
    (hx21 : s0.readReg64 .x21 = BitVec.ofNat 64 sc)
    (hx22 : s0.readReg64 .x22 = pageOf (rawAllocatorAddrs rawMpl).ctx)
    (hx23 : s0.readReg64 .x23 = BitVec.ofNat 64 sc)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl s0.mem) :
    SepWP (rawPC26.rebase rawPl26.base (fun _ => none))
      (rawPl26.base + allocSlotOff_cnt_join) s0
      (MallocngCoreStInflightA inflight γ (rawAllocatorAddrs rawMpl)
        s0.brkStart s0.brk liveCost peakCost st ∗
       MallocngRuntime (rawAllocatorAddrs rawMpl) tp ∗ stackFrame s0 224 ∗
       MallocngRoTablesA (rawAllocatorAddrs rawMpl))
      (sepPostState (fun sf => sf.sp = s0.sp ∧ MallocngProcPreserved s0 sf ∧
        physPlusRw s0 ≤ physPlusRw sf ∧ alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl sf.mem)
        (fun sf => rawSlotGroupCountStorage s0 sf st sc inflight liveCost peakCost peakCount γ tp))
      (fun sf => ⌜RawMetaOom s0 sf peakCount⌝) := by
  refine SepWP.seq (raw_slot_group_meta_call s0 st sc inflight liveCost peakCost peakCount γ tp
    hsc hInflight hCount hpc hrun hsp htp hx23 hcl) ?_
  rintro sr Q hpcr hrunr ⟨⟨hspr, hprocr, hpotr, hclr⟩, hQ⟩
  apply SepWP.weaken_pre hQ
  unfold rawSlotGroupMetaStorage
  apply SepWP.exists_elim; intro sm
  apply SepWP.pure_elim
  rintro ⟨hpref, hmeta, hrw, hphys⟩
  unfold rawMetaCoreStorage
  simp only [sepExists_sepConj_left, sepConj_assoc]
  apply SepWP.exists_elim; intro st'
  apply SepWP.exists_elim; intro m
  apply SepWP.pure_elim
  rintro ⟨hx0r, hcaller, hno, hdelta, hup⟩
  rcases hmeta.2.1 with ⟨h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, hfp, hv⟩
  have h21r : sr.readReg64 .x21 = BitVec.ofNat 64 sc :=
    h21.trans ((hpref.2.2.2.2.2.2.2 .x21 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)).trans hx21)
  have h22r : sr.readReg64 .x22 = pageOf (rawAllocatorAddrs rawMpl).ctx :=
    h22.trans ((hpref.2.2.2.2.2.2.2 .x22 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)).trans hx22)
  have h23r : sr.readReg64 .x23 = BitVec.ofNat 64 sc :=
    h23.trans ((hpref.2.2.2.2.2.2.2 .x23 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)).trans hx23)
  have hc := raw_slot_group_count_core sr st' sc (inflight + 1) liveCost peakCost γ tp m
    hsc hcaller.slotBounds.1 hpcr hrunr hx0r h22r h21r h23r
    (h24.trans hpref.2.2.2.1) (h27.trans hpref.2.2.2.2.2.1) hclr
  let F := (m ↦ₛ List.replicate 40 0#8) ∗ stackFrame sm 224 ∗
    (if sr.brk = sm.brk then emp else
      memMapped sm.brk (if st.ctx.initDone = 0#32 then 8192 else 4096))
  have hc' := SepWP.mono hc (fun _ _ _ _ h => h)
    (oom' := fun sf => ⌜RawMetaOom s0 sf peakCount⌝) (by intro _ _ _ hm; simp at hm)
  refine SepWP.weaken_pre ?_ (SepWP.mono (raw_slot_frame_state (F := F) hc') ?_)
  · rw [hmeta.2.2.1.2.2.2.1]
    dsimp only [F]
    sep_entail
  rintro sf Q _ _ ⟨⟨hUse, cnt, hcnt, hclf⟩, hQ⟩
  have hcnt' := hcnt
  rcases hcnt' with ⟨_, _, _, _, _, _, _, hspf, _, hpsp, _⟩
  have hrwf := rwBytes_congr (fun a => congrFun hpsp.2.2 a)
  have hpotf : physPlusRw sf = physPlusRw sr := by
    simp only [physPlusRw, hrwf, hpsp.2.1]
  refine ⟨⟨hspf.trans hspr, procPres_trans hprocr hpsp.1.1, by rwa [hpotf], hclf⟩,
    Entails.trans hQ ?_⟩
  unfold rawSlotGroupCountStorage
  apply Entails.sepExists_right sm
  apply Entails.sepExists_right sr
  apply Entails.sepExists_right st'
  apply Entails.sepExists_right m
  apply Entails.pure_right ⟨hpref, hmeta, hcaller, hno, hdelta, hup, hrw, hphys,
    hUse, cnt, hcnt⟩
  dsimp only [F]
  rw [hpsp.1.2.1, hmeta.2.2.1.2.2.2.1]
  sep_entail

end CaseStudies.AlloyRlp.Proofs.Raw
