module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawMallocSmallDispatch

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
set_option Elab.async false

/-- Dispatch facts survive the actual empty-mask test, which changes only
caller scratch registers and PC. -/
theorem raw_malloc_small_dispatch_preserved [RlpRawPlaced]
    {entry s sf : State} {req : BitVec 64} {sc : Nat}
    (h : RawMallocSmallDispatch entry s req sc)
    (hsp : sf.sp = s.sp) (hcs : CalleeSavedPreserved s sf)
    (hproc : MallocngProcPreserved s sf) (hbrk : sf.brk = s.brk)
    (hmem : sf.mem = s.mem) (hphys : sf.physMemAvail = s.physMemAvail) :
    RawMallocSmallDispatch entry sf req sc := by
  refine ⟨hsp.trans h.sp, hbrk.trans h.brk, by rw [hmem]; exact h.perm,
    procPres_trans h.process hproc, ?_, hcs.1.trans h.classReg, hcs.2.1.trans h.request,
    hcs.2.2.2.2.2.1.trans h.lock, hcs.2.2.2.2.2.2.1.trans h.context,
    h.classBound, h.fits, h.previous, h.special, h.specialCost, by simpa only [hmem] using h.loaded⟩
  exact ⟨⟨hcs.2.2.2.2.2.2.2.1.trans h.high.1.1,
    hcs.2.2.2.2.2.2.2.2.1.trans h.high.1.2.1,
    hcs.2.2.2.2.2.2.2.2.2.1.trans h.high.1.2.2.1,
    hcs.2.2.2.2.2.2.2.2.2.2.2.trans h.high.1.2.2.2⟩,
    hcs.2.2.2.2.2.2.2.2.2.2.1.trans h.high.2.1, hphys.trans h.high.2.2⟩

/-- Common concrete malloc accounting, allowing real slow-path mappings
and metadata promotion. The available-slot path proves the zero-growth case. -/
def RawMallocReturned [RlpRawPlaced] (entry sf : State) (req peak : Nat)
    (ivs : List (BitVec 64 × Nat)) : Prop :=
  sf.sp = entry.sp ∧ CalleeSavedPreserved entry sf ∧ MallocngProcPreserved entry sf ∧
  physPlusRw entry ≤ physPlusRw sf ∧
  entry.physMemAvail ≤ sf.physMemAvail + MallocngStepBound req peak ∧
  rwBytes sf.mem ≤ rwBytes entry.mem + MallocngStepBound req peak ∧
  HeapRwUpgrade entry.mem sf.mem ivs ∧
  MallocngMappedDelta 16 (MallocngTightStepBound req peak) entry.mem sf.mem ∧
  alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl sf.mem

/-- Actual selected active-head dispatch. Nonzero availability is proved
through RET; null-head and zero-mask executions are proved to reach the one
explicit alloc_slot continuation with full original core and accounting.
This is an internal composition lemma, not a replacement decoder theorem. -/
theorem raw_malloc_small_try [RlpRawPlaced] {entry s : State} {st : MallocngSt}
    {bud : MallocngBudget} {γ : GhostName} {tp req : BitVec 64}
    {ivs : List (BitVec 64 × Nat)} {sc : Nat} {hAct : sc < st.ctx.active.length}
    {oom : State → SepProp}
    (hcount : MallocngCountIvsWF bud ivs st)
    (hsmall : req.toNat ≤ 131051) (htp : entry.tpidrEl0 = tp) (hspa : entry.spAligned = true)
    (hpc : s.pc = rawPl27.base + 336#64) (hrun : s.status = .Running)
    (hd : RawMallocSmallDispatch entry s req sc)
    (hx22 : s.readReg64 .x22 = st.ctx.active[sc]'hAct)
    (hSlow : ∀ sf : State, sf.pc = rawPl27.base + 756#64 → sf.status = .Running →
      RawMallocSmallDispatch entry sf req sc →
      SepWP (rawPC27.rebase rawPl27.base (fun _ => none)) (entry.readReg64 .lr) sf
        (rawMallocSmallStorage entry st bud γ tp)
        (sepPostState (fun sf => RawMallocReturned entry sf req.toNat bud.peakCount ivs)
          (fun sf => rawMallocSuccessPost γ tp entry.brkStart bud ivs req.toNat entry sf)) oom) :
    SepWP (rawPC27.rebase rawPl27.base (fun _ => none)) (entry.readReg64 .lr) s
      (rawMallocSmallStorage entry st bud γ tp)
      (sepPostState (fun sf => RawMallocReturned entry sf req.toNat bud.peakCount ivs)
        (fun sf => rawMallocSuccessPost γ tp entry.brkStart bud ivs req.toNat entry sf)) oom := by
  by_cases hzero : st.ctx.active[sc]'hAct = 0#64
  · have hc := SepWP.mono (raw_malloc_try_avail_null s hpc hrun (hx22.trans hzero))
      (fun _ _ _ _ h => h) (oom' := oom)
    refine SepWP.weaken_pre ?_ (heapVecU8_seq_frame hc
      (F := rawMallocSmallStorage entry st bud γ tp) ?_)
    · simp only [emp_sepConj]
      exact Entails.refl _
    intro sf Q hpcF hrunF ⟨heq, hQ⟩
    subst sf
    apply SepWP.weaken_pre (sepConj_mono_left hQ)
    simp only [emp_sepConj]
    apply hSlow _ hpcF hrunF
    exact ⟨hd.sp, hd.brk, hd.perm, hd.process, hd.high, hd.classReg, hd.request,
      hd.lock, hd.context, hd.classBound, hd.fits, hd.previous, hd.special, hd.specialCost, hd.loaded⟩
  · have he : rawMallocSmallStorage entry st bud γ tp =
        MallocngCoreStInflightA 0 γ (rawAllocatorAddrs rawMpl)
          entry.brkStart entry.brk bud.liveCost bud.peakCost st ∗
        MallocngRoTablesA (rawAllocatorAddrs rawMpl) ∗ MallocngRuntime (rawAllocatorAddrs rawMpl) tp ∗
        MallocImplSavedRegs entry (entry.sp - 80#64) ∗ stackFrameAt (entry.sp - 80#64) 624 := by
      unfold rawMallocSmallStorage
      ac_rfl
    rw [he]
    apply SepWP.weaken_pre (raw_malloc_core_remember_wf _ _ _ _ _ _ _ _ _)
    apply SepWP.pure_elim; intro hwf
    have hActL : sc < st.activeLists.length := by
      have hl := hwf.ctx_lens.2.2.2.2.2
      have ha := hwf.ctx_lens.1
      omega
    obtain ⟨g, hg, hmeta, hgsc, _⟩ := active_head_group_of_nonzero hwf hAct hActL hzero
    have hmetane : g.metaPtr ≠ 0#64 := hmeta ▸ hzero
    by_cases hav : g.availMask = 0#32
    · have hc := SepWP.mono
        (raw_malloc_try_avail_empty s st g bud.liveCost bud.peakCost γ hg hmetane hav
          hpc hrun (hx22.trans hmeta.symm)) (fun _ _ _ _ h => h) (oom' := oom)
      refine SepWP.weaken_pre ?_ (heapVecU8_seq_frame hc
        (F := MallocngRoTablesA (rawAllocatorAddrs rawMpl) ∗ MallocngRuntime (rawAllocatorAddrs rawMpl) tp ∗
          MallocImplSavedRegs entry (entry.sp - 80#64) ∗ stackFrameAt (entry.sp - 80#64) 624) ?_)
      · rw [hd.process.2.2.2.1, hd.brk]
        sep_entail
      intro sf Q hpcF hrunF ⟨⟨hspF, hcsF, hprocF, hbrkF, hmemF, hphysF⟩, hQ⟩
      apply SepWP.weaken_pre (sepConj_mono_left hQ)
      have hdF := raw_malloc_small_dispatch_preserved hd hspF hcsF hprocF hbrkF hmemF hphysF
      refine SepWP.weaken_pre ?_ (hSlow sf hpcF hrunF hdF)
      unfold rawMallocSmallStorage
      rw [hd.process.2.2.2.1, hd.brk]
      sep_entail
    · have hmax : req.toNat ≤ MallocngMaxAllocSize := by unfold MallocngMaxAllocSize; omega
      have hc := raw_malloc_claim_return (entry := entry) (s := s) (st := st) (γ := γ)
        hcount hg hmetane hav hmax (hgsc ▸ hd.classBound) (hgsc ▸ hd.fits)
        (by simpa only [hgsc] using hd.previous) (by simpa only [hgsc] using hd.special)
        (by simpa only [hgsc] using hd.specialCost) hpc hrun hd.sp hspa htp hd.process hd.high hd.perm
        (by simpa using hd.request) (hx22.trans hmeta.symm) hd.lock hd.context hd.loaded
      refine SepWP.weaken_pre ?_ (SepWP.mono hc ?_)
      · rw [hd.brk]
        sep_entail
      intro sf Q _ _ ⟨⟨hspF, hcsF, hprocF, hbrkF, hpermF, hphysF, hpotF, hUpgrade, hclF⟩, hQ⟩
      have hrw := rwBytes_congr (fun a => congrFun hpermF a)
      refine ⟨⟨hspF, hcsF, hprocF, Nat.le_of_eq hpotF.symm,
        by rw [hphysF]; omega, by rw [hrw]; omega,
        heapRwUpgrade_of_perm _ _ ivs (fun a => congrFun hpermF a),
        ⟨[], Nat.zero_le _, Nat.zero_le _, fun a ha => Or.inl (hpermF ▸ ha)⟩, hclF⟩, hQ⟩

end CaseStudies.AlloyRlp.Proofs.Raw
