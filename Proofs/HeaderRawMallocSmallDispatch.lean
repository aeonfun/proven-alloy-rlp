module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawMallocEmptyAvail

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
set_option Elab.async false

/-- Facts derived by actual small/medium malloc dispatch, retaining the
original physical budget, frame pointer and selected-class bounds. -/
structure RawMallocSmallDispatch [RlpRawPlaced] (entry sf : State) (req : BitVec 64) (sc : Nat) : Prop where
  sp : sf.sp = entry.sp - 80#64
  brk : sf.brk = entry.brk
  perm : sf.mem.perm = entry.mem.perm
  process : MallocngProcPreserved entry sf
  high : RawMallocEnframePreserved entry sf (entry.sp - 80#64) entry.physMemAvail
  classReg : sf.readReg64 .x19 = BitVec.ofNat 64 sc
  request : sf.readReg64 .x20 = req
  lock : sf.readReg64 .x24 = pageOf (rawAllocatorAddrs rawMpl).lock
  context : sf.readReg64 .x25 = pageOf (rawAllocatorAddrs rawMpl).ctx
  classBound : sc < 48
  fits : req.toNat ≤ nominalSlotCap sc
  previous : 2 ≤ sc ∧ sc < 48 → nominalSlotCap (sc - 2) < max req.toNat 16
  special : sc = 24 → nominalSlotCap 23 < req.toNat
  specialCost : sc = 24 → nominalSlotCap 23 < max req.toNat VerifiedLibraries.Mallocng.MallocngMinBlockCost
  loaded : alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl sf.mem

/-- Original malloc entry through complete small/medium dispatch. Both
actual continuation cuts are explicit: availability testing and alloc_slot
preparation. No class, depth, lock mode or successful return is assumed.
The continuations are internal composition obligations, never a decoder
contract premise. -/
theorem raw_malloc_small_dispatch [RlpRawPlaced] (s0 : State) (st : MallocngSt)
    (bud : MallocngBudget) (γ : GhostName) (tp req target : BitVec 64)
    (post : State → SepProp → Prop) (oom : State → SepProp)
    (hsmall : req.toNat ≤ 131051) (hx0 : s0.readReg64 .x0 = req)
    (hpc : s0.pc = rawPl27.base) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl s0.mem)
    (hTry : ∀ (sc : Nat) (hAct : sc < st.ctx.active.length) (sf : State),
      sf.pc = rawPl27.base + 336#64 → sf.status = .Running →
      RawMallocSmallDispatch s0 sf req sc → sf.readReg64 .x22 = st.ctx.active[sc]'hAct →
      SepWP (rawPC27.rebase rawPl27.base (fun _ => none)) target sf
        (rawMallocSmallStorage s0 st bud γ tp) post oom)
    (hSlow : ∀ (sc : Nat) (sf : State),
      sf.pc = rawPl27.base + 756#64 → sf.status = .Running →
      RawMallocSmallDispatch s0 sf req sc →
      SepWP (rawPC27.rebase rawPl27.base (fun _ => none)) target sf
        (rawMallocSmallStorage s0 st bud γ tp) post oom) :
    SepWP (rawPC27.rebase rawPl27.base (fun _ => none)) target s0
      (MallocngCoreStInflightA 0 γ (rawAllocatorAddrs rawMpl)
        s0.brkStart s0.brk bud.liveCost bud.peakCost st ∗
        MallocngRuntime (rawAllocatorAddrs rawMpl) tp ∗ stackFrame s0 704 ∗
        MallocngRoTablesA (rawAllocatorAddrs rawMpl)) post oom := by
  apply SepWP.weaken_pre (raw_malloc_core_remember_wf _ _ _ _ _ _ _ _ _)
  apply SepWP.pure_elim; intro hwf
  have hc := SepWP.mono (raw_malloc_small_class s0 st bud γ tp req
    hsmall hx0 hpc hrun hsp hcl) (fun _ _ _ _ h => h) (oom' := oom)
  refine SepWP.seq hc ?_
  intro s1 Q1 hpc1 hrun1 ⟨⟨hsp1, hbrk1, hperm1, hproc1, hcs1,
    h19_1, h20_1, h21_1, h24_1, _, _, hcl1⟩, hQ1⟩
  apply SepWP.weaken_pre hQ1
  let A := rawAllocatorAddrs rawMpl
  let F := MallocngLiveAuth γ st.liveMap ∗ (A.lock ↦₃₂ 0#32) ∗
    (A.replaced ↦₃₂ 0#32) ∗ (A.aaReplaced ↦₃₂ 0#32) ∗
    ((A.libc + 8#64) ↦₆₄ st.auxvPtr) ∗ MallocngAuxvState γ st.auxvPtr st.auxvSnap ∗
    ProtNoneByteMap st.masterDom (OwnedProtNoneByte st) st.byteVal ∗ MappedSet st.masterDom (OwnedMappedByte st) ∗
    MallocngRoTablesA A ∗ MallocngRuntime A tp ∗
    MallocImplSavedRegs s0 (s0.sp - 80#64) ∗ stackFrameAt (s0.sp - 80#64) 624
  have hsplit : rawMallocSmallStorage s0 st bud γ tp =
      (A.ctx ↦ₛ st.ctx.toBytes) ∗ ByteMap st.masterDom (OwnedRwByte st) st.byteVal ∗ F := by
    unfold rawMallocSmallStorage MallocngCoreStInflightA F
    rw [propext ⟨fun _ => trivial, fun _ => hwf⟩, pure_true, emp_sepConj]
    ac_rfl
  rw [hsplit]
  have hwf1 : MallocngWF A.base s0.brkStart s1.brk bud.liveCost bud.peakCost st := by
    simpa only [hbrk1] using hwf
  have hsc0 := (sizeToClass_spec hsmall).1
  refine raw_malloc_coarse_step (req := req.toNat) hwf1 hsc0 hpc1 hrun1 hsp1 hproc1 hcs1 h19_1
    (by simpa using h20_1) h21_1 h24_1 ?_ ?_
  · intro sc sf Q hchoice hsc hAct hpcF hrunF hspF hbrkF hmemF hprocF hcsF
      h19F h20F h22F h24F h25F hQ
    obtain ⟨_, hfit, hprev, hspecial, hcost⟩ := coarseBump_sc_props hsmall hchoice
    have hd : RawMallocSmallDispatch s0 sf req sc :=
      ⟨hspF, hbrkF.trans hbrk1, by rw [hmemF]; exact hperm1,
        hprocF, hcsF, h19F, by simpa using h20F, h24F, h25F,
        hsc, hfit, hprev, hspecial, hcost, by simpa only [hmemF] using hcl1⟩
    apply SepWP.weaken_pre (Entails.trans hQ (Entails.of_eq hsplit.symm))
    exact hTry sc hAct sf hpcF hrunF hd h22F
  · intro sc sf Q hchoice hsc hpcF hrunF hspF hbrkF hmemF hprocF hcsF
      h19F h20F h24F h25F hQ
    obtain ⟨_, hfit, hprev, hspecial, hcost⟩ := coarseBump_sc_props hsmall hchoice
    have hd : RawMallocSmallDispatch s0 sf req sc :=
      ⟨hspF, hbrkF.trans hbrk1, by rw [hmemF]; exact hperm1,
        hprocF, hcsF, h19F, by simpa using h20F, h24F, h25F,
        hsc, hfit, hprev, hspecial, hcost, by simpa only [hmemF] using hcl1⟩
    apply SepWP.weaken_pre (Entails.trans hQ (Entails.of_eq hsplit.symm))
    exact hSlow sc sf hpcF hrunF hd

end CaseStudies.AlloyRlp.Proofs.Raw
