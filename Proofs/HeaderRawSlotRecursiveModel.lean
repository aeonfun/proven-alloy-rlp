module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawSlotNestedHistory
public import CaseStudies.AlloyRlp.Proofs.HeaderRawSlotNestedBounds
public import CaseStudies.AlloyRlp.Proofs.HeaderRawSlotDepthZero

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
set_option Elab.async false

/-- Internal terminal history for the actual recursive allocator. Each
recursive edge retains the real metadata/count history and the exact pure
request prefix. This is not an allowed outcome of the reviewed raw spec. -/
inductive RawSlotRecursiveOom [RlpRawPlaced] :
    MallocngSt → State → State → Nat → Nat → Prop
  | root {st entry sf sc peakCount} : RawSlotGroupRootOom st entry sf sc peakCount →
      RawSlotRecursiveOom st entry sf sc peakCount
  | before {st0 st saved entry sf sc peakCount} :
      AllocSlotStPres sc st0 st → RawSlotPureStatePres saved entry →
      RawSlotRecursiveOom st entry sf sc peakCount → RawSlotRecursiveOom st0 saved sf sc peakCount
  | nested {st0 st1 entry sm sr count call sf m sc pSc peakCount} :
      RawSlotGroupCountHistory entry sm sr count st0 st1 m sc peakCount →
      RawSlotPureStatePres count call → allocSlotDepthBound pSc < allocSlotDepthBound sc →
      RawSlotRecursiveOom st1 call sf pSc peakCount → RawSlotRecursiveOom st0 entry sf sc peakCount

/-- Physical charge bound counting one possible metadata-page promotion
per recursion level. Newly mapped bytes use the unchanged upstream bound. -/
def rawSlotPhysicalBound (sc peakCount : Nat) : Nat :=
  (allocSlotDepthBound sc + 1) * 4096 + allocSlotPlacedByteBound sc peakCount

def RawSlotRecursiveStable [RlpRawPlaced] (sc peakCount : Nat) (entry sf : State) : Prop :=
  sf.sp = entry.sp ∧ CalleeSavedPreserved entry sf ∧
    alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl sf.mem ∧ physPlusRw entry ≤ physPlusRw sf ∧
    rwBytes sf.mem ≤ rwBytes entry.mem + rawSlotPhysicalBound sc peakCount ∧
    entry.physMemAvail ≤ sf.physMemAvail + rawSlotPhysicalBound sc peakCount

/-- The recursive result keeps all extra mapping resources explicitly.
They include accepted-brk tokens from every actual recursive level. -/
abbrev rawSlotRecursivePost [RlpRawPlaced]
    (sc req inflight : Nat) (γ : GhostName) (tp brkStart : BitVec 64)
    (liveCost peakCost peakCount : Nat) (st : MallocngSt) (entry sf : State) : SepProp :=
  ∃∗ Extra : SepProp,
    rawSlotFullPostProp sc req inflight γ tp brkStart liveCost peakCost peakCount st entry sf ∗ Extra

/-- Induction statement for actual block26, with no allocator-correctness
assumption. It is internal proof vocabulary, not a public decoder premise. -/
def RawSlotRecursiveStmt [RlpRawPlaced] (sc : Nat) : Prop :=
  ∀ (req inflight : Nat), sc < 48 → req ≤ nominalSlotCap sc →
    inflight + allocSlotDepthBound sc ≤ 6 →
    ∀ (γ : GhostName) (tp : BitVec 64) (liveCost peakCost peakCount : Nat) (st : MallocngSt),
    totalLiveCount st ≤ peakCount →
    ∀ (s0 : State), s0.pc = rawPl26.base → s0.status = .Running → s0.spAligned = true →
      s0.tpidrEl0 = tp → (s0.readReg32 .x0).toNat = sc → (s0.readReg64 .x1).toNat = req →
      alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl s0.mem →
      SepWP (rawPC26.rebase rawPl26.base (fun _ => none)) (s0.readReg64 .lr) s0
        (stackFrame s0 ((allocSlotDepthBound sc + 1) * 96 + 224) ∗
          MallocngRoTablesA (rawAllocatorAddrs rawMpl) ∗
          MallocngCoreStInflightA inflight γ (rawAllocatorAddrs rawMpl)
            s0.brkStart s0.brk liveCost peakCost st ∗ MallocngRuntime (rawAllocatorAddrs rawMpl) tp)
        (sepPostState (RawSlotRecursiveStable sc peakCount s0)
          (rawSlotRecursivePost sc req inflight γ tp s0.brkStart liveCost peakCost peakCount st s0))
        (fun sf => ⌜RawSlotRecursiveOom st s0 sf sc peakCount⌝)

theorem raw_slot_physical_bound_nested {sc pSc peakCount : Nat}
    (hd : allocSlotDepthBound pSc < allocSlotDepthBound sc) :
    4096 + allocMetaPlacedByteBound peakCount + rawSlotPhysicalBound pSc peakCount ≤
      rawSlotPhysicalBound sc peakCount := by
  have hb := allocSlotPlacedByteBound_nested_add (peakCount := peakCount) (by omega :
    allocSlotDepthBound pSc + 1 ≤ allocSlotDepthBound sc)
  have hm := Nat.mul_le_mul_right 4096 (by omega :
    allocSlotDepthBound pSc + 2 ≤ allocSlotDepthBound sc + 1)
  unfold rawSlotPhysicalBound
  omega

/-- Transport the exact returned parent history across the actual original
entry/dequeue prefix, retaining the original saved-register anchor. -/
theorem raw_slot_nested_history_before {saved entry parent : State}
    {st0 st st2 : MallocngSt} {m : BitVec 64} {sc peakCount : Nat}
    (hp : RawSlotPureStatePres saved entry) (hs : AllocSlotStPres sc st0 st)
    (hc : totalClaimedSlots st0 = 0 → totalClaimedSlots st = 0)
    (hAct : ∀ h : sc < st.ctx.active.length, st.ctx.active[sc]'h = 0#64)
    (hscA : sc < st.ctx.active.length)
    (h : RawSlotNestedHistory entry parent st st2 m sc peakCount) :
    RawSlotNestedHistory saved parent st0 st2 m sc peakCount := by
  refine ⟨h.reserved.trans (congrArg (m :: ·) hs.1),
    ⟨h.relative.1.trans hs.2.1, h.relative.2.1.trans hs.2.2.1,
      h.relative.2.2.1.trans hs.2.2.2.1, ?_⟩,
    ?_, ?_, ?_, mappedDelta_perm_left hp.2.2 h.delta, ?_,
    MallocngProcPreserved.trans hp.1.1 h.process⟩
  · rw [← hs.2.2.2.2.1]; exact h.relative.2.2.2
  · intro k hk hk2 hk0
    have hks : k < st.ctx.active.length := by omega
    exact (h.lowActive k hk hk2 hks).trans (hs.2.2.2.2.2.2.2.1 k hk hks hk0)
  · intro _ hi
    exact h.activeZero hAct hi
  · intro a hm ho
    exact h.noOrphan a hm (by simpa only [hp.2.2, hs.2.2.2.2.2.1] using ho)
  · intro hCl U hUle hU
    exact h.groups (hc hCl) U hUle (hs.2.2.2.2.2.2.2.2 U hU)

theorem raw_slot_recursive_depth_zero [RlpRawPlaced] {sc : Nat}
    (hd : allocSlotDepthBound sc = 0) : RawSlotRecursiveStmt sc := by
  intro req inflight hsc hReq hi γ tp liveCost peakCost peakCount st hCount
    s0 hpc hrun hal htp hw0 hx1 hcl
  change SepWP _ _ _ _ (sepPostState (RawSlotRecursiveStable sc peakCount s0) _) _
  refine SepWP.mono (raw_slot_depth_zero_return hsc hReq hi hCount hd
    s0 hpc hrun hal htp hw0 hx1 hcl) ?_ ?_
  · rintro sf Q _ _ ⟨⟨hs, hcs, hc, hp, hr, hf⟩, hQ⟩
    have hb : rawSlotPhysicalBound sc peakCount = 4096 + allocSlotPlacedByteBound sc peakCount := by
      unfold rawSlotPhysicalBound
      rw [hd]
    refine ⟨⟨hs, hcs, hc, hp, ?_, ?_⟩, Entails.trans hQ ?_⟩
    · rw [hb]; omega
    · rw [hb]; omega
    · apply Entails.sepExists_right
        (if sf.brk = s0.brk then emp else memMapped s0.brk (if st.ctx.initDone = 0#32 then 8192 else 4096))
      exact Entails.refl _
  · intro sf R _ ho
    rw [satisfies_pure_sepConj] at ho ⊢
    exact ⟨.root ho.1, ho.2⟩

end CaseStudies.AlloyRlp.Proofs.Raw
