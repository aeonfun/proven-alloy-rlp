module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawMallocSeqCore

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

@[simp, arm64_norm, wp_norm] theorem raw_malloc_meta_target [RlpRawPlaced] :
    rawPl27.base + 576#64 + (rawPl27.ρ "__malloc_alloc_meta" - rawPl27.base - 576#64) =
      rawPl25.base := by
  have hl : lookupBlockSym "__malloc_alloc_meta" alloyRlpTierCHeapMultiLib.blocks = some (25, 0) := by decide
  have ha : rawPl27.ρ "__malloc_alloc_meta" = rawPl25.base := by
    simp [rawPl27, rawPl25, MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, hl]
  rw [ha]
  bv_arith

/-- The actual sequence-preparation result immediately before metadata
entry. LR/PC are left out so the real BL preserves these facts. -/
def RawMallocMetaPrefix [RlpRawPlaced] (s0 sm : State) (mb : BitVec 64) (req : Nat) : Prop :=
  sm.sp = s0.sp ∧ sm.brk = s0.brk ∧ sm.mem.perm = s0.mem.perm ∧
    MallocngProcPreserved s0 sm ∧ RawMallocSeqPreserved s0 sm ∧
    sm.readReg64 .x19 = mb ∧ sm.readReg64 .x20 = BitVec.ofNat 64 req ∧
    sm.readReg64 .x24 = pageOf (rawPl27.ρ "__malloc_lock") ∧
    sm.readReg64 .x25 = pageOf (rawPl27.ρ "__malloc_context") ∧
    physPlusRw sm = physPlusRw s0 ∧
    alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl sm.mem

/-- Anchor the complete metadata storage at its actual call state. The
pending large mapping can remain in an arbitrary separate caller frame. -/
def rawMallocMetaStorage [RlpRawPlaced] (s0 sf : State) (st : MallocngSt)
    (inflight liveCost peakCost peakCount : Nat) (γ : GhostName) (tp mb : BitVec 64)
    (req : Nat) : SepProp :=
  ∃∗ sm : State, ⌜RawMallocMetaPrefix s0 sm mb req ∧ rawMetaReturnStable sm sf ∧
    rwBytes sf.mem ≤ rwBytes s0.mem + 4096 + allocMetaPlacedByteBound peakCount ∧
    s0.physMemAvail ≤ sf.physMemAvail + 4096 + allocMetaPlacedByteBound peakCount⌝ ∗
    rawMetaCoreStorage sm sf (updateSeqSt st) inflight liveCost peakCost peakCount γ tp

/-- Sequence preparation and the actual metadata BL/call/RET, starting
from arbitrary original inflight core ownership. No metadata branch,
initialization mode, syscall success or allocator contract is assumed. -/
theorem raw_malloc_large_meta_call [RlpRawPlaced] (s0 : State) (st : MallocngSt)
    (inflight liveCost peakCost peakCount : Nat) (γ : GhostName) (tp mb : BitVec 64) (req : Nat)
    (hInflight : inflight ≤ 7) (hCount : totalLiveCount st ≤ peakCount)
    (hne : mb ≠ BitVec.allOnes 64)
    (hpc : s0.pc = rawPl27.base + 512#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (htp : s0.tpidrEl0 = tp)
    (hx0 : s0.readReg64 .x0 = mb) (hx20 : s0.readReg64 .x20 = BitVec.ofNat 64 req)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl s0.mem) :
    SepWP (rawPC27.rebase rawPl27.base (fun _ => none)) (rawPl27.base + 580#64) s0
      (MallocngCoreStInflightA inflight γ (rawAllocatorAddrs rawMpl)
        s0.brkStart s0.brk liveCost peakCost st ∗
        MallocngRuntime (rawAllocatorAddrs rawMpl) tp ∗ stackFrame s0 224)
      (sepPostState (fun sf => sf.sp = s0.sp ∧
        sf.readReg64 .x19 = mb ∧ sf.readReg64 .x20 = BitVec.ofNat 64 req ∧
        sf.readReg64 .x21 = s0.readReg64 .x21 ∧
        sf.readReg64 .x22 = s0.readReg64 .x22 ∧
        sf.readReg64 .x23 = s0.readReg64 .x23 ∧
        sf.readReg64 .x24 = pageOf (rawPl27.ρ "__malloc_lock") ∧
        sf.readReg64 .x25 = pageOf (rawPl27.ρ "__malloc_context") ∧
        sf.readReg64 .fp = s0.readReg64 .fp ∧ MallocImplUntouchedCS s0 sf ∧
        MallocngProcPreserved s0 sf ∧ physPlusRw s0 ≤ physPlusRw sf ∧
        alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl sf.mem)
        (fun sf => rawMallocMetaStorage s0 sf st inflight liveCost peakCost peakCount γ tp mb req))
      (fun sf => ⌜RawMetaOom s0 sf peakCount⌝) := by
  refine SepWP.bind_sepPost (SepWP.mono
    (raw_malloc_large_seq_core s0 st inflight liveCost peakCost γ tp mb req
      hne hpc hrun hx0 hx20 hcl) (fun _ _ _ _ h => h))
    (F := stackFrame s0 224) (by sep_entail) ?_
  intro sq hpcq hrunq hpq
  rcases hpq with ⟨hspq, hbrkq, hpermq, hprocq, hcsq, h19q, h20q, h24q, h25q, hpotq, hclq⟩
  let sm := (sq.writeReg64 .lr (rawPl27.base + 580#64)).setPC rawPl25.base
  have hprefix : RawMallocMetaPrefix s0 sm mb req := by
    simp only [RawMallocMetaPrefix, sm, arm64_norm]
    exact ⟨hspq, hbrkq, hpermq, hprocq, hcsq, h19q, h20q, h24q, h25q, hpotq, hclq⟩
  have hcount : totalLiveCount (updateSeqSt st) ≤ peakCount := by
    rwa [raw_malloc_seq_count]
  have hcall := raw_meta_core_call (updateSeqSt st) inflight liveCost peakCost peakCount γ tp
    hInflight hcount (rawPC27.rebase rawPl27.base (fun _ => none))
    (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _) rfl
    sm rfl (by simp [sm, arm64_norm, hrunq])
    (by simpa only [sm, State.spAligned, arm64_norm, hspq] using hsp)
    (by simpa only [sm, arm64_norm] using hprocq.2.2.1.trans htp) hclq
  have hcall' := SepWP.mono hcall (fun _ _ _ _ h => h)
    (oom' := fun sf => ⌜RawMetaOom s0 sf peakCount⌝) (by
      intro sf R _ hm
      rw [satisfies_pure_sepConj] at hm ⊢
      rcases hm.1 with ⟨hpot, hup, hsz, hphys⟩
      refine ⟨⟨hpot.trans hpotq, ?_, hsz, ?_⟩, hm.2⟩
      · simpa only [HeapRwUpgrade, sm, arm64_norm, hpermq] using hup
      · have hrw := rwBytes_congr (fun a => congrFun hpermq a)
        dsimp only [sm, State.setPC, State.writeReg64, State.writeReg] at hphys
        unfold physPlusRw at hpotq
        omega)
  have he : sm.readReg64 .lr = rawPl27.base + 580#64 := by simp [sm, arm64_norm]
  rw [he] at hcall'
  wp_step
  change SepWP _ _ sm _ _ _
  refine SepWP.weaken_pre ?_ (SepWP.mono hcall' ?_)
  · have hbstart := hprocq.2.2.2.1
    simp only [sm, arm64_norm, hbrkq, hbstart, stackFrame, hspq]
    sep_entail
  intro sf Q _ _ ⟨⟨⟨hspF, hcsF, hprocF, hpotF, hclF⟩, hrw, hphys⟩, hQ⟩
  rcases hcsF with ⟨h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, hfp, hv⟩
  have hrwq := rwBytes_congr (fun a => congrFun hpermq a)
  change physPlusRw sq ≤ physPlusRw sf at hpotF
  have hproc0 := procPres_trans hprocq hprocF
  have hcs0 : MallocImplUntouchedCS s0 sf :=
    ⟨h26.trans hcsq.1.1, h27.trans hcsq.1.2.1, h28.trans hcsq.1.2.2.1,
      hv.trans hcsq.1.2.2.2⟩
  refine ⟨⟨hspF.trans hspq, h19.trans h19q, h20.trans h20q,
    h21.trans hcsq.2.1, h22.trans hcsq.2.2.1, h23.trans hcsq.2.2.2.1,
    h24.trans h24q, h25.trans h25q, hfp.trans hcsq.2.2.2.2.1, hcs0,
    hproc0, by rwa [hpotq] at hpotF, hclF⟩, ?_⟩
  apply Entails.trans hQ
  unfold rawMallocMetaStorage
  apply Entails.sepExists_right sm
  apply Entails.pure_right
    ⟨hprefix, ⟨hspF, ⟨h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, hfp, hv⟩,
      hprocF, hpotF, hclF⟩, by simpa only [sm, arm64_norm, hrwq] using hrw,
      by simpa only [sm, arm64_norm, hcsq.2.2.2.2.2] using hphys⟩
  exact Entails.refl _

end CaseStudies.AlloyRlp.Proofs.Raw
