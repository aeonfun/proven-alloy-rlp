module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawSlotGroupEntry

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
set_option Elab.async false

/-- Frame the state-indexed spatial post of an actual machine segment. -/
theorem raw_slot_frame_state {P : Program} {target : BitVec 64} {s : State}
    {pre F : SepProp} {R : State → Prop} {Q oom : State → SepProp}
    (h : SepWP P target s pre (sepPostState R Q) oom) :
    SepWP P target s (pre ∗ F) (sepPostState R (fun sf => Q sf ∗ F)) oom := by
  unfold SepWP at h ⊢
  intro Fr hm
  rw [sepConj_assoc] at hm
  refine reaches_pc_mono (h (F ∗ Fr) hm) ?_ (fun _ _ ho => Satisfies.drop_mid ho)
  intro sf _ _ ⟨Pf, hmf, hp, hQ⟩
  exact ⟨Pf ∗ F, by rwa [sepConj_assoc], hp, sepConj_mono_left hQ⟩

/-- Exact entry-to-metadata-call history for the inlined group allocator.
All stack bytes, readonly tables and the accepted-brk mapping token remain
in the spatial result. -/
def RawSlotGroupMetaPrefix [RlpRawPlaced] (s0 sm : State) (sc : Nat) : Prop :=
  sm.sp = s0.sp ∧ RawSlotPureStatePres s0 sm ∧ sm.mem = s0.mem ∧
  sm.readReg64 .x24 = BitVec.ofNat 64 (slotStride sc) ∧
  sm.readReg64 .x26 = pageOf (rawAllocatorAddrs rawMpl).sizeClasses ∧
  sm.readReg64 .x27 = BitVec.ofNat 64 (slotStride sc) ∧
  sm.readReg64 .lr = rawPl26.base + allocSlotOff_after_meta ∧
  (∀ r, r ≠ .x0 → r ≠ .x1 → r ≠ .x24 → r ≠ .x26 → r ≠ .x27 → r ≠ .x30 →
    sm.readReg64 r = s0.readReg64 r)

def rawSlotGroupMetaStorage [RlpRawPlaced] (s0 sf : State) (st : MallocngSt)
    (sc inflight liveCost peakCost peakCount : Nat) (γ : GhostName) (tp : BitVec 64) : SepProp :=
  ∃∗ sm : State,
    ⌜RawSlotGroupMetaPrefix s0 sm sc ∧ rawMetaReturnStable sm sf ∧
      rwBytes sf.mem ≤ rwBytes s0.mem + 4096 + allocMetaPlacedByteBound peakCount ∧
      s0.physMemAvail ≤ sf.physMemAvail + 4096 + allocMetaPlacedByteBound peakCount⌝ ∗
    rawMetaCoreStorage sm sf st inflight liveCost peakCost peakCount γ tp ∗
    MallocngRoTablesA (rawAllocatorAddrs rawMpl)

/-- Actual group-allocation entry, metadata BL, complete real metadata
function and restoring return to block26+664. No allocator-contract or
metadata-execution premise is used. The original full core supplies every
metadata initialization and slow-path branch. -/
theorem raw_slot_group_meta_call [RlpRawPlaced] (s0 : State) (st : MallocngSt)
    (sc inflight liveCost peakCost peakCount : Nat) (γ : GhostName) (tp : BitVec 64)
    (hsc : sc < 48) (hInflight : inflight ≤ 7) (hCount : totalLiveCount st ≤ peakCount)
    (hpc : s0.pc = rawPl26.base + allocSlotOff_ag) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (htp : s0.tpidrEl0 = tp)
    (hx23 : s0.readReg64 .x23 = BitVec.ofNat 64 sc)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl s0.mem) :
    SepWP (rawPC26.rebase rawPl26.base (fun _ => none))
      (rawPl26.base + allocSlotOff_after_meta) s0
      (MallocngCoreStInflightA inflight γ (rawAllocatorAddrs rawMpl)
        s0.brkStart s0.brk liveCost peakCost st ∗
       MallocngRuntime (rawAllocatorAddrs rawMpl) tp ∗ stackFrame s0 224 ∗
       MallocngRoTablesA (rawAllocatorAddrs rawMpl))
      (sepPostState (fun sf => sf.sp = s0.sp ∧
        MallocngProcPreserved s0 sf ∧ physPlusRw s0 ≤ physPlusRw sf ∧
        alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl sf.mem)
        (fun sf => rawSlotGroupMetaStorage s0 sf st sc inflight liveCost peakCost peakCount γ tp))
      (fun sf => ⌜RawMetaOom s0 sf peakCount⌝) := by
  let A := rawAllocatorAddrs rawMpl
  let Tables := (A.debruijnFree ↦ᵣ mallocngDebruijn32Table) ∗
    (A.debruijnAlloc ↦ᵣ mallocngDebruijn32Table) ∗
    (A.medCntTab ↦ᵣ mallocngMedCntTabBytes) ∗ (A.smallCntTab ↦ᵣ mallocngSmallCntTabBytes)
  let Frame := MallocngCoreStInflightA inflight γ A
    s0.brkStart s0.brk liveCost peakCost st ∗
    MallocngRuntime A tp ∗ stackFrame s0 224 ∗ Tables
  have htables : MallocngRoTablesA A = (A.sizeClasses ↦ᵣ sizeClassBytes) ∗ Tables := by
    unfold MallocngRoTablesA MallocngRoTablesAt Tables
    ac_rfl
  have hpre :
      (MallocngCoreStInflightA inflight γ A s0.brkStart s0.brk liveCost peakCost st ∗
       MallocngRuntime A tp ∗ stackFrame s0 224 ∗ MallocngRoTablesA A) =
      (A.sizeClasses ↦ᵣ sizeClassBytes) ∗ Frame := by
    rw [htables]
    dsimp only [Frame]
    ac_rfl
  rw [hpre]
  refine raw_slot_seq_loaded hcl
    (SepWP.mono (raw_slot_group_entry s0 sc Frame hsc hpc hrun hx23)
      (fun _ _ _ _ h => h)
      (oom' := fun sf => ⌜RawMetaOom s0 sf peakCount⌝)
      (fun _ _ _ hm => by simp at hm)) ?_
  rintro sm Q hpcm hrunm ⟨_, hspm, halm, hpspm, hmemm, h24m, h26m, h27m, hlrm, hrm, rfl⟩ hclm
  have hprefix : RawSlotGroupMetaPrefix s0 sm sc :=
    ⟨hspm, hpspm, hmemm, h24m, h26m, h27m, hlrm, hrm⟩
  have hpotm : physPlusRw sm = physPlusRw s0 := by
    simp only [physPlusRw, hmemm, hpspm.2.1]
  have hcall := raw_meta_core_call st inflight liveCost peakCost peakCount γ tp
    hInflight hCount (rawPC26.rebase rawPl26.base (fun _ => none))
    (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _) rfl
    sm hpcm hrunm (halm.trans hsp) (hpspm.1.1.2.2.1.trans htp) hclm
  have hcall' := SepWP.mono hcall (fun _ _ _ _ h => h)
    (oom' := fun sf => ⌜RawMetaOom s0 sf peakCount⌝) (by
      intro sf R _ hm
      rw [satisfies_pure_sepConj] at hm ⊢
      rcases hm.1 with ⟨hpot, hup, hsz, hphys⟩
      exact ⟨⟨hpot.trans hpotm, by simpa only [HeapRwUpgrade, hmemm] using hup, hsz, hphys.trans hpspm.2.1⟩, hm.2⟩)
  rw [hlrm] at hcall'
  refine SepWP.weaken_pre ?_ (SepWP.mono
    (raw_slot_frame_state (F := MallocngRoTablesA A) hcall') ?_)
  · rw [htables]
    dsimp only [Frame, stackFrame]
    rw [hspm, hpspm.1.2.1, hpspm.1.1.2.2.2.1]
    sep_entail
  intro sf Q _ _ ⟨⟨hstable, hrw, hphys⟩, hQ⟩
  refine ⟨⟨hstable.1.trans hspm,
    procPres_trans hpspm.1.1 hstable.2.2.1, by simpa only [hpotm] using hstable.2.2.2.1,
    hstable.2.2.2.2⟩, Entails.trans hQ ?_⟩
  unfold rawSlotGroupMetaStorage
  apply Entails.sepExists_right sm
  exact Entails.pure_right ⟨hprefix, hstable, by simpa only [hmemm] using hrw,
    by simpa only [hpspm.2.1] using hphys⟩ (Entails.refl _)

end CaseStudies.AlloyRlp.Proofs.Raw
