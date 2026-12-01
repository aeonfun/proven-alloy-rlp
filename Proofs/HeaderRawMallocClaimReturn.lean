module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawMallocClaimFields

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
set_option Elab.async false

/-- Actual available-slot path from the small malloc dispatch cut through
claim, real unlock, all slot-framing branches, ghost allocation and RET.
The original caller saves, full core and all704 stack bytes are recovered.
All size/class facts are internal dispatch obligations. -/
theorem raw_malloc_claim_return [RlpRawPlaced] {entry s : State} {st : MallocngSt}
    {bud : MallocngBudget} {γ : GhostName} {tp : BitVec 64}
    {ivs : List (BitVec 64 × Nat)} {g : GroupDesc} {req : Nat}
    (hcount : MallocngCountIvsWF bud ivs st)
    (hg : g ∈ st.groups) (hMetaNe : g.metaPtr ≠ 0#64) (hAvNe : g.availMask ≠ 0#32)
    (hmax : req ≤ MallocngMaxAllocSize) (hsc : g.sc < 48) (hfit : req ≤ nominalSlotCap g.sc)
    (hsc2 : 2 ≤ g.sc ∧ g.sc < 48 → nominalSlotCap (g.sc - 2) < max req 16)
    (hsc24 : g.sc = 24 → nominalSlotCap 23 < req)
    (hsc24m : g.sc = 24 → nominalSlotCap 23 < max req VerifiedLibraries.Mallocng.MallocngMinBlockCost)
    (hpc : s.pc = rawPl27.base + 336#64) (hrun : s.status = .Running)
    (hsp : s.sp = entry.sp - 80#64) (hspa : entry.spAligned = true)
    (htp : entry.tpidrEl0 = tp) (hproc : MallocngProcPreserved entry s)
    (hcs : RawMallocEnframePreserved entry s (entry.sp - 80#64) entry.physMemAvail)
    (hperm : s.mem.perm = entry.mem.perm)
    (hx20 : s.readReg64 .x20 = BitVec.ofNat 64 req)
    (hx22 : s.readReg64 .x22 = g.metaPtr)
    (hx24 : s.readReg64 .x24 = pageOf (rawAllocatorAddrs rawMpl).lock)
    (hx25 : s.readReg64 .x25 = pageOf (rawAllocatorAddrs rawMpl).ctx)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl s.mem) :
    SepWP (rawPC27.rebase rawPl27.base (fun _ => none)) (entry.readReg64 .lr) s
      (MallocngCoreStInflightA 0 γ (rawAllocatorAddrs rawMpl)
        entry.brkStart s.brk bud.liveCost bud.peakCost st ∗ MallocngRoTablesA (rawAllocatorAddrs rawMpl) ∗
        MallocngRuntime (rawAllocatorAddrs rawMpl) tp ∗
        MallocImplSavedRegs entry (entry.sp - 80#64) ∗ stackFrameAt (entry.sp - 80#64) 624)
      (sepPostState (fun sf => sf.sp = entry.sp ∧ CalleeSavedPreserved entry sf ∧
        MallocngProcPreserved entry sf ∧ sf.brk = s.brk ∧ sf.mem.perm = entry.mem.perm ∧
        sf.physMemAvail = entry.physMemAvail ∧ physPlusRw sf = physPlusRw entry ∧
        HeapRwUpgrade entry.mem sf.mem [] ∧
        alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl sf.mem)
        (fun sf => rawMallocSuccessPost γ tp entry.brkStart bud ivs req entry sf)) := by
  apply SepWP.weaken_pre (raw_malloc_core_remember_wf _ _ _ _ _ _ _ _ _)
  apply SepWP.pure_elim; intro hwf
  obtain ⟨hres, hcnt, hdyn, hmeta, hgrp, hmem, hidx, hclaimed, hfit', hmm⟩ :=
    raw_malloc_claim_fields hwf hcount hg hAvNe hsc hfit
  let st' := rawMallocClaimState st g
  let g' := rawMallocClaimGroup g
  have hclaim := raw_malloc_claim_core s st g bud.liveCost bud.peakCost γ hg hMetaNe hAvNe
    hpc hrun hx22 hx24 hx25 hcl
  refine SepWP.weaken_pre ?_ (heapVecU8_seq_frame hclaim
    (F := MallocngRuntime (rawAllocatorAddrs rawMpl) tp ∗
      MallocImplSavedRegs entry (entry.sp - 80#64) ∗ stackFrameAt (entry.sp - 80#64) 624) ?_)
  · rw [hproc.2.2.2.1]
    sep_entail
  intro sq Q hpcq hrunq ⟨⟨hspq, hbrkq, hpermq, hprocq, hcsq,
    h0q, h19q, h20q, h21q, h22q, h23q, hpotq, hnoq, hclq⟩, hQ⟩
  apply SepWP.weaken_pre (sepConj_mono_left hQ)
  dsimp only
  simp only [sepConj_assoc]
  apply SepWP.weaken_pre (raw_malloc_core_remember_wf _ _ _ _ _ _ _ _ _)
  apply SepWP.pure_elim; intro hwfq
  have hspaq : sq.spAligned = true := by
    simpa only [State.spAligned, hspq, hsp] using spAligned_sub entry.sp 80#64 hspa
  have hunlock := raw_malloc_unlock_core sq st' 1 bud.liveCost bud.peakCost γ
    hpcq hrunq hspaq (by simpa only [raw_malloc_lock_addr] using h0q) hclq
  refine SepWP.weaken_pre ?_ (heapVecU8_seq_frame hunlock
    (F := MallocngRoTablesA (rawAllocatorAddrs rawMpl) ∗ MallocngRuntime (rawAllocatorAddrs rawMpl) tp ∗
      MallocImplSavedRegs entry (entry.sp - 80#64) ∗ stackFrameAt (entry.sp - 80#64) 624) ?_)
  · sep_entail
  intro su Qu hpcu hrunu ⟨⟨hspu, hcsu, hprocu, hbrku, hmemu, hphysu, hpotu, hclu⟩, hQu⟩
  apply SepWP.weaken_pre (sepConj_mono_left hQu)
  have hpermU : su.mem.perm = entry.mem.perm := by rw [hmemu]; exact hpermq.trans hperm
  have hprocU := procPres_trans (procPres_trans hproc hprocq) hprocu
  have hcsU : RawMallocEnframePreserved entry su (entry.sp - 80#64) entry.physMemAvail := by
    refine ⟨?_, ?_, hphysu.trans (hcsq.2.2.trans hcs.2.2)⟩
    · exact ⟨hcsu.2.2.2.2.2.2.2.1.trans (hcsq.1.1.trans hcs.1.1),
        hcsu.2.2.2.2.2.2.2.2.1.trans (hcsq.1.2.1.trans hcs.1.2.1),
        hcsu.2.2.2.2.2.2.2.2.2.1.trans (hcsq.1.2.2.1.trans hcs.1.2.2.1),
        hcsu.2.2.2.2.2.2.2.2.2.2.2.trans (hcsq.1.2.2.2.trans hcs.1.2.2.2)⟩
    · exact hcsu.2.2.2.2.2.2.2.2.2.2.1.trans (hcsq.2.1.trans hcs.2.1)
  have hnoU : MallocngNoOrphanMappings ivs (dynamicRootRegions st') entry.mem su.mem :=
    mallocngNoOrphanMappings_of_perm_eq hdyn hpermU
  have hdelta : MallocngMappedDelta 16 (MallocngTightStepBound req bud.peakCount) entry.mem su.mem :=
    ⟨[], Nat.zero_le _, Nat.zero_le _, fun a ha => Or.inl (hpermU ▸ ha)⟩
  have hjoin := raw_malloc_join_suffix (γ := γ) (s0 := entry) (s := su) (st0 := st) (st1 := st')
    (g := g') (oom := fun _ => ⌜False⌝) hclu hcount hcnt hmeta hgrp hnoU
    (by simpa only [hbrku, hprocq.2.2.2.1, hproc.2.2.2.1] using hwfq)
    hres hmem hidx hclaimed hmax hfit' hsc2 hsc24 hsc24m
    (fun h => by change g.sc = 63 at h; omega)
    (fun h => by change g.sc = 63 at h; omega)
    (fun h => by rw [hmm] at h; cases h) htp rfl hdelta hpcu hrunu
    (hspu.trans (hspq.trans hsp)) (by simpa only [State.spAligned, beq_iff_eq] using hspa)
    hprocU hcsU (hcsu.1.trans h19q) (hcsu.2.1.trans (h20q.trans hx20))
    (hcsu.2.2.1.trans h21q) (hcsu.2.2.2.1.trans h22q) (hcsu.2.2.2.2.1.trans h23q)
  have hjoinLoaded := SepWP.mono_frozen
    (post' := fun sf Q => alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl sf.mem ∧
      (Q ⊢ rawMallocSuccessPost γ tp entry.brkStart bud ivs req entry sf) ∧
      sf.sp = entry.sp ∧ CalleeSavedPreserved entry sf ∧ sf.physMemAvail = su.physMemAvail ∧
      sf.brk = su.brk ∧ sf.mem.perm = su.mem.perm ∧ MallocngProcPreserved entry sf)
    (Φ := alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl)
    (fun _ _ h hf => h.of_keepsFrozen hf) hclu hjoin
    (fun sf Q _ _ hclF hp => ⟨hclF, hp⟩)
  refine SepWP.weaken_pre ?_ (SepWP.mono hjoinLoaded ?_)
  · rw [hprocq.2.2.2.1, hproc.2.2.2.1, hbrku]
    sep_entail
  intro sf Qf _ _ ⟨hclF, hpost, hspF, hcsF, hphysF, hbrkF, hpermF, hprocF⟩
  have hpF : sf.mem.perm = entry.mem.perm := hpermF.trans hpermU
  have hphF : sf.physMemAvail = entry.physMemAvail := hphysF.trans hcsU.2.2
  have hrw := rwBytes_congr (fun a => congrFun hpF a)
  exact ⟨⟨hspF, hcsF, hprocF, hbrkF.trans (hbrku.trans hbrkq), hpF, hphF,
    by simp only [physPlusRw, hphF, hrw],
    heapRwUpgrade_of_perm _ _ [] (fun a => congrFun hpF a), hclF⟩, hpost⟩

end CaseStudies.AlloyRlp.Proofs.Raw
