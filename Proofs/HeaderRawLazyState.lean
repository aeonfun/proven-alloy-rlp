module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawLazyInitialize

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs
open VerifiedLibraries.Mallocng.Proofs.AllocMetaFullH

set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Every context cell beyond secret/initDone is framed by lazy init. -/
def rawLazyCtxRest (ctx : BitVec 64) (c : CtxFields) : SepProp :=
  ((ctx + 12#64) ↦₃₂ c.mmapCounter) ∗ ((ctx + 16#64) ↦₆₄ c.freeMetaHead) ∗
    ((ctx + 24#64) ↦₆₄ c.availMeta) ∗ ((ctx + 32#64) ↦₆₄ c.availMetaCount) ∗
    ((ctx + 40#64) ↦₆₄ c.availMetaAreaCount) ∗ ((ctx + 48#64) ↦₆₄ c.metaAllocShift) ∗
    ((ctx + 56#64) ↦₆₄ c.metaAreaHead) ∗ ((ctx + 64#64) ↦₆₄ c.metaAreaTail) ∗
    ((ctx + 72#64) ↦₆₄ c.availMetaAreas) ∗ ((ctx + 80#64) ↦ₛ ctxMiddleBytes c) ∗
    ((ctx + 920#64) ↦₆₄ c.brk)

theorem raw_lazy_ctx_cells (ctx : BitVec 64) (c : CtxFields) :
    CtxCells ctx c = (ctx ↦₆₄ c.secret) ∗ ((ctx + 8#64) ↦₃₂ c.initDone) ∗
      rawLazyCtxRest ctx c := rfl

theorem raw_lazy_ctx_rest_update (ctx : BitVec 64) (c : CtxFields) (sec : BitVec 64) :
    rawLazyCtxRest ctx {c with secret := sec, initDone := 1#32} = rawLazyCtxRest ctx c := rfl

def rawLazyEntryStable [RlpRawPlaced] (s0 sf : State) : Prop :=
  sf.sp = s0.sp - 80#64 ∧
    sf.readReg64 .x20 + lo12Of (rawPl25.ρ "__malloc_context") =
      rawPl25.ρ "__malloc_context" ∧ Cs21Preserved s0 sf ∧
    MallocngProcPreserved s0 sf ∧ sf.brk = s0.brk ∧ sf.mem.perm = s0.mem.perm ∧
    sf.physMemAvail = s0.physMemAvail ∧ physPlusRw sf = physPlusRw s0 ∧
    HeapRwUpgrade s0.mem sf.mem [] ∧ alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl sf.mem

/-- Preserve the complete allocator context, changing exactly secret and
initDone as proved by the actual lazy-initialization instructions. -/
theorem raw_meta_lazy_ctx_entry [RlpRawPlaced] (s0 : State) (c : CtxFields)
    (hzero : c.initDone = 0#32) (ptr rand nullVal value : BitVec 64)
    (pre suf : List (BitVec 64 × BitVec 64))
    (hpre : ∀ e ∈ pre, e.1 ≠ 0#64 ∧ e.1 ≠ 25#64)
    (hsuf : ∀ e ∈ suf, e.1 ≠ 0#64 ∧ e.1 ≠ 25#64)
    (hpc : s0.pc = rawPl25.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl s0.mem) :
    let ctx := rawPl25.ρ "__malloc_context"
    let vector := ptr ↦₆₄*
      ((pre ++ [(25#64, rand)] ++ suf ++ [(0#64, nullVal)]).flatMap fun (t, v) => [t, v])
    SepWP (rawPC25.rebase rawPl25.base (fun _ => none)) (rawPl25.base + 28#64) s0
      (CtxCells ctx c ∗ stackFrame s0 80 ∗
        ((rawPl25.ρ "__libc" + 8#64) ↦₆₄ ptr) ∗ vector ∗ ((rand + 8#64) ↦₆₄ value))
      (sepPost (rawLazyEntryStable s0)
        (rawMetaFastSaved (s0.sp - 80#64) s0 ∗ memRegion (s0.sp - 48#64) 48 ∗
          CtxCells ctx {c with secret := value, initDone := 1#32} ∗
          ((rawPl25.ρ "__libc" + 8#64) ↦₆₄ ptr) ∗ vector ∗
          ((rand + 8#64) ↦₆₄ value))) := by
  dsimp only
  refine SepWP.done_sepPost
    (raw_meta_lazy_initialized_entry s0 ptr rand nullVal value c.secret pre suf
      hpre hsuf hpc hrun hsp hcl)
    (F := rawLazyCtxRest (rawPl25.ρ "__malloc_context") c)
    (by rw [raw_lazy_ctx_cells, hzero]; sep_entail)
    (fun _ _ _ hp => hp) ?_
  rw [raw_lazy_ctx_cells, raw_lazy_ctx_rest_update]
  sep_entail

def rawLazyStateStorage [RlpRawPlaced] (γ : GhostName) (ptr : BitVec 64)
    (snap : Option MallocngAuxvSnap) (c : CtxFields) (s0 : State) (sec : BitVec 64) : SepProp :=
  rawMetaFastSaved (s0.sp - 80#64) s0 ∗ memRegion (s0.sp - 48#64) 48 ∗
    CtxCells (rawPl25.ρ "__malloc_context") {c with secret := sec, initDone := 1#32} ∗
    ((rawPl25.ρ "__libc" + 8#64) ↦₆₄ ptr) ∗ MallocngAuxvState γ ptr snap

/-- Frame and reseal concrete auxiliary ownership after actual execution. -/
theorem raw_meta_lazy_ctx_seal [RlpRawPlaced] (s0 : State) (c : CtxFields)
    (hzero : c.initDone = 0#32) (γ : GhostName) (ptr : BitVec 64)
    (snap : Option MallocngAuxvSnap) (rand nullVal value : BitVec 64)
    (pre suf : List (BitVec 64 × BitVec 64)) (G : SepProp)
    (hpre : ∀ e ∈ pre, e.1 ≠ 0#64 ∧ e.1 ≠ 25#64)
    (hsuf : ∀ e ∈ suf, e.1 ≠ 0#64 ∧ e.1 ≠ 25#64)
    (hseal : (((ptr ↦₆₄*
        ((pre ++ [(25#64, rand)] ++ suf ++ [(0#64, nullVal)]).flatMap fun (t, v) => [t, v])) ∗
        ((rand + 8#64) ↦₆₄ value)) ∗ G) ⊢ MallocngAuxvState γ ptr snap)
    (hpc : s0.pc = rawPl25.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl s0.mem) :
    SepWP (rawPC25.rebase rawPl25.base (fun _ => none)) (rawPl25.base + 28#64) s0
      (CtxCells (rawPl25.ρ "__malloc_context") c ∗ stackFrame s0 80 ∗
        ((rawPl25.ρ "__libc" + 8#64) ↦₆₄ ptr) ∗
        ((ptr ↦₆₄* ((pre ++ [(25#64, rand)] ++ suf ++ [(0#64, nullVal)]).flatMap
          fun (t, v) => [t, v])) ∗ ((rand + 8#64) ↦₆₄ value)) ∗ G)
      (sepPost (rawLazyEntryStable s0)
        (∃∗ sec : BitVec 64, rawLazyStateStorage γ ptr snap c s0 sec)) := by
  refine SepWP.done_sepPost
    (raw_meta_lazy_ctx_entry s0 c hzero ptr rand nullVal value pre suf hpre hsuf
      hpc hrun hsp hcl) (F := G) (by sep_entail) (fun _ _ _ hp => hp) ?_
  apply Entails.sepExists_right value
  unfold rawLazyStateStorage
  refine Entails.trans (Q :=
    rawMetaFastSaved (s0.sp - 80#64) s0 ∗ memRegion (s0.sp - 48#64) 48 ∗
      CtxCells (rawPl25.ρ "__malloc_context") {c with secret := value, initDone := 1#32} ∗
      ((rawPl25.ρ "__libc" + 8#64) ↦₆₄ ptr) ∗
      (((ptr ↦₆₄* ((pre ++ [(25#64, rand)] ++ suf ++ [(0#64, nullVal)]).flatMap
        fun (t, v) => [t, v])) ∗ ((rand + 8#64) ↦₆₄ value)) ∗ G)) (by sep_entail) ?_
  exact sepConj_mono_right (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right hseal)))

/-- Complete actual lazy initialization with the original allocator auxv
ownership predicate, including untracked and concrete ghost snapshots.
The table tags and copied word are derived from that ownership; the
snapshot and all other context cells are returned unchanged. -/
theorem raw_meta_lazy_state_entry [RlpRawPlaced] (s0 : State) (c : CtxFields)
    (hzero : c.initDone = 0#32) (γ : GhostName) (ptr : BitVec 64)
    (snap : Option MallocngAuxvSnap)
    (hpc : s0.pc = rawPl25.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl s0.mem) :
    SepWP (rawPC25.rebase rawPl25.base (fun _ => none)) (rawPl25.base + 28#64) s0
      (CtxCells (rawPl25.ρ "__malloc_context") c ∗ stackFrame s0 80 ∗
        ((rawPl25.ρ "__libc" + 8#64) ↦₆₄ ptr) ∗ MallocngAuxvState γ ptr snap)
      (sepPost (rawLazyEntryStable s0)
        (∃∗ sec : BitVec 64, rawLazyStateStorage γ ptr snap c s0 sec)) := by
  cases snap with
  | none =>
    conv => arg 4; unfold MallocngAuxvState MallocngAuxvAt
    simp only [sepExists_sepConj_right]
    apply SepWP.exists_elim; intro pre
    apply SepWP.exists_elim; intro suf
    apply SepWP.exists_elim; intro rand
    apply SepWP.exists_elim; intro nullVal
    apply SepWP.exists_elim; intro secretBytes
    simp only [show ∀ (P : SepProp) (φ : Prop) (Q : SepProp),
      P ∗ (⌜φ⌝ ∗ Q) = ⌜φ⌝ ∗ (P ∗ Q) from
        fun P _ _ => by rw [← sepConj_assoc, sepConj_comm P, sepConj_assoc]]
    apply SepWP.pure_elim
    rintro ⟨hpre, hsuf, hlen, hfit, hrand, hbytes⟩
    let sec := pack64 (secretBytes.getD 0 0#8) (secretBytes.getD 1 0#8)
      (secretBytes.getD 2 0#8) (secretBytes.getD 3 0#8) (secretBytes.getD 4 0#8)
      (secretBytes.getD 5 0#8) (secretBytes.getD 6 0#8) (secretBytes.getD 7 0#8)
    have hword : ((rand + 8#64) ↦ₛ secretBytes) = ((rand + 8#64) ↦₆₄ sec) := by
      have ht : (secretBytes.drop 0).take 8 = secretBytes := by
        rw [List.drop_zero, List.take_of_length_le (by omega)]
      simpa only [ht] using pointsToBytes_take8_eq_pointsTo64 (rand + 8#64) secretBytes 0 (by omega)
    have hpack : ((ptr ↦₆₄*
        ((pre ++ [(25#64, rand)] ++ suf ++ [(0#64, nullVal)]).flatMap fun (t, v) => [t, v])) ∗
        ((rand + 8#64) ↦₆₄ sec)) ⊢ MallocngAuxvAt ptr := by
      rw [← hword]
      unfold MallocngAuxvAt
      exact Entails.sepExists_right pre (Entails.sepExists_right suf (Entails.sepExists_right rand
        (Entails.sepExists_right nullVal (Entails.sepExists_right secretBytes
          (Entails.pure_right ⟨hpre, hsuf, hlen, hfit, hrand, hbytes⟩ (Entails.refl _))))))
    have hseal : (((ptr ↦₆₄*
        ((pre ++ [(25#64, rand)] ++ suf ++ [(0#64, nullVal)]).flatMap fun (t, v) => [t, v])) ∗
        ((rand + 8#64) ↦₆₄ sec)) ∗
        ghostMapAuth (auxvGhost γ) (MallocngAuxvAuthMap ptr none)) ⊢ MallocngAuxvState γ ptr none := by
      unfold MallocngAuxvState
      exact Entails.trans (by sep_frame) (sepConj_mono_right hpack)
    refine SepWP.weaken_pre ?_
      (raw_meta_lazy_ctx_seal s0 c hzero γ ptr none rand nullVal sec pre suf
        (ghostMapAuth (auxvGhost γ) (MallocngAuxvAuthMap ptr none))
        hpre hsuf hseal hpc hrun hsp hcl)
    rw [hword]
    sep_entail
  | some snap =>
    rcases snap with ⟨pre, rand, suf, nullVal, sec⟩
    conv => arg 4; unfold MallocngAuxvState
    simp only [show ∀ (P : SepProp) (φ : Prop) (Q : SepProp),
      P ∗ (⌜φ⌝ ∗ Q) = ⌜φ⌝ ∗ (P ∗ Q) from
        fun P _ _ => by rw [← sepConj_assoc, sepConj_comm P, sepConj_assoc]]
    apply SepWP.pure_elim
    intro hwf
    have hseal : (((ptr ↦₆₄*
        ((pre ++ [(25#64, rand)] ++ suf ++ [(0#64, nullVal)]).flatMap fun (t, v) => [t, v])) ∗
        ((rand + 8#64) ↦₆₄ sec)) ∗
        ghostMapAuth (auxvGhost γ) (MallocngAuxvAuthMap ptr (some (pre, rand, suf, nullVal, sec)))) ⊢
        MallocngAuxvState γ ptr (some (pre, rand, suf, nullVal, sec)) := by
      unfold MallocngAuxvState
      dsimp only
      rw [pure_sepConj_of_true hwf]
      sep_frame
    refine SepWP.weaken_pre (by sep_entail)
      (raw_meta_lazy_ctx_seal s0 c hzero γ ptr (some (pre, rand, suf, nullVal, sec))
        rand nullVal sec pre suf
        (ghostMapAuth (auxvGhost γ) (MallocngAuxvAuthMap ptr (some (pre, rand, suf, nullVal, sec))))
        hwf.1 hwf.2.1 hseal hpc hrun hsp hcl)

/-- Use the actual context byte ownership from the inflight allocator
invariant. Its existing shape facts justify the cell view; no independent
array-layout or auxiliary-table premise is introduced. -/
theorem raw_meta_lazy_bytes_entry [RlpRawPlaced] (s0 : State) (st : MallocngSt)
    (inflight liveCost peakCost : Nat) (base brkStart brk : BitVec 64)
    (hzero : st.ctx.initDone = 0#32) (γ : GhostName)
    (hpc : s0.pc = rawPl25.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl s0.mem) :
    let ctx := rawPl25.ρ "__malloc_context"
    SepWP (rawPC25.rebase rawPl25.base (fun _ => none)) (rawPl25.base + 28#64) s0
      (⌜MallocngWFInflight inflight base brkStart brk liveCost peakCost st⌝ ∗
        (ctx ↦ₛ st.ctx.toBytes) ∗ stackFrame s0 80 ∗
        ((rawPl25.ρ "__libc" + 8#64) ↦₆₄ st.auxvPtr) ∗
        MallocngAuxvState γ st.auxvPtr st.auxvSnap)
      (sepPost (rawLazyEntryStable s0)
        (∃∗ sec : BitVec 64,
          rawMetaFastSaved (s0.sp - 80#64) s0 ∗ memRegion (s0.sp - 48#64) 48 ∗
            (ctx ↦ₛ {st.ctx with secret := sec, initDone := 1#32}.toBytes) ∗
            ((rawPl25.ρ "__libc" + 8#64) ↦₆₄ st.auxvPtr) ∗
            MallocngAuxvState γ st.auxvPtr st.auxvSnap)) := by
  dsimp only
  apply SepWP.pure_elim
  intro hwf
  obtain ⟨hact, huse, hunmap, hbounce, hpad, _⟩ := hwf.ctx_lens
  have hpadLen : st.ctx.seqPad.length = 7 := by rw [hpad]; rfl
  have hctx := ctx_toBytes_eq_cells (rawPl25.ρ "__malloc_context") st.ctx
    hact huse hunmap hbounce hpadLen
  rw [hctx]
  refine SepWP.mono
    (raw_meta_lazy_state_entry s0 st.ctx hzero γ st.auxvPtr st.auxvSnap hpc hrun hsp hcl) ?_
  intro sf Q _ _ ⟨hp, hQ⟩
  refine ⟨hp, Entails.trans hQ ?_⟩
  apply Entails.sepExists_elim
  intro sec
  apply Entails.sepExists_right sec
  have hupdated := ctx_toBytes_eq_cells (rawPl25.ρ "__malloc_context")
    {st.ctx with secret := sec, initDone := 1#32} hact huse hunmap hbounce hpadLen
  rw [hupdated]
  exact Entails.refl _

end CaseStudies.AlloyRlp.Proofs.Raw
