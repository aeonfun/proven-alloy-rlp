module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawLazyCopy

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs
open VerifiedLibraries.Mallocng.Proofs.AllocMetaFullH

set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Execute the actual AT_RANDOM call site, complete stock memcpy and the
actual auxiliary-vector reload/index increment. All arguments come from
the owned vector and existing lazy-initialization registers. -/
theorem raw_meta_lazy_random_copy [RlpRawPlaced] (s0 : State)
    (ptr rand old value : BitVec 64) (idx : Nat)
    (hpc : s0.pc = rawPl25.base + 172#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hx0 : s0.readReg64 .x0 = ptr)
    (hx19 : s0.readReg64 .x19 = BitVec.ofNat 64 (16 * idx))
    (hx21 : s0.readReg64 .x21 = s0.sp + 72#64)
    (hx22 : s0.readReg64 .x22 = rawPl25.ρ "__libc")
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl s0.mem) :
    let tag := ptr + BitVec.ofNat 64 (16 * idx)
    SepWP (rawPC25.rebase rawPl25.base (fun _ => none)) (rawPl25.base + 172#64) s0
      (((tag ↦₆₄ 25#64) ∗ ((tag + 8#64) ↦₆₄ rand)) ∗
        (((s0.sp + 72#64) ↦₆₄ old) ∗ ((rand + 8#64) ↦₆₄ value) ∗
          ((rawPl25.ρ "__libc" + 8#64) ↦₆₄ ptr)))
      (sepPost (fun sf => sf.sp = s0.sp ∧ sf.readReg64 .x0 = ptr ∧
        sf.readReg64 .x19 = BitVec.ofNat 64 (16 * (idx + 1)) ∧
        sf.readReg64 .x20 = s0.readReg64 .x20 ∧
        sf.readReg64 .x21 = s0.sp + 72#64 ∧
        sf.readReg64 .x22 = rawPl25.ρ "__libc" ∧ Cs23Preserved s0 sf ∧
        MallocngProcPreserved s0 sf ∧ sf.brk = s0.brk ∧
        sf.mem.perm = s0.mem.perm ∧ sf.physMemAvail = s0.physMemAvail ∧
        physPlusRw sf = physPlusRw s0 ∧ HeapRwUpgrade s0.mem sf.mem [] ∧
        alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl sf.mem)
        (((tag ↦₆₄ 25#64) ∗ ((tag + 8#64) ↦₆₄ rand)) ∗
          (((s0.sp + 72#64) ↦₆₄ value) ∗ ((rand + 8#64) ↦₆₄ value) ∗
            ((rawPl25.ρ "__libc" + 8#64) ↦₆₄ ptr)))) := by
  dsimp only
  refine heapVecU8_seq_frame
    (raw_meta_lazy_random_request s0 ptr rand (s0.sp + 72#64) idx hpc hrun hx0 hx19 hx21) ?_
  intro sm Q hpcm hrunm
    ⟨⟨hspM, h0M, h1M, h2M, hlrM, h19M, h20M, h21M, h22M, hcsM,
      hprocM, hbrkM, hmemM, hphysM⟩, hQ⟩
  apply SepWP.weaken_pre (sepConj_mono_left hQ)
  have hclM : alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl sm.mem := by rwa [hmemM]
  have hspAM : sm.spAligned = true := by simpa only [State.spAligned, hspM] using hsp
  have hcopy := raw_meta_memcpy8 sm (s0.sp + 72#64) (rand + 8#64) old value
    hpcm hrunm hspAM h0M h1M h2M hclM
  rw [hlrM] at hcopy
  have hreorder :
      (((ptr + BitVec.ofNat 64 (16 * idx)) ↦₆₄ 25#64) ∗
        ((ptr + BitVec.ofNat 64 (16 * idx) + 8#64) ↦₆₄ rand)) ∗
        (((s0.sp + 72#64) ↦₆₄ old) ∗ ((rand + 8#64) ↦₆₄ value) ∗
          ((rawPl25.ρ "__libc" + 8#64) ↦₆₄ ptr)) =
      (((s0.sp + 72#64) ↦₆₄ old) ∗ ((rand + 8#64) ↦₆₄ value)) ∗
        (((ptr + BitVec.ofNat 64 (16 * idx)) ↦₆₄ 25#64) ∗
          ((ptr + BitVec.ofNat 64 (16 * idx) + 8#64) ↦₆₄ rand)) ∗
        ((rawPl25.ρ "__libc" + 8#64) ↦₆₄ ptr) := by sep_frame
  rw [hreorder]
  refine heapVecU8_seq_frame hcopy ?_
  intro sn T hpcn hrunn
    ⟨⟨hspN, hcsN, h0N, hprocN, hbrkN, hpermN, hphysN, hpotN, hupN, hclN⟩, hT⟩
  apply SepWP.weaken_pre (sepConj_mono_left hT)
  have h19N : sn.readReg64 .x19 = BitVec.ofNat 64 (16 * idx) := hcsN.1.trans h19M
  have h22N : sn.readReg64 .x22 = rawPl25.ρ "__libc" :=
    hcsN.2.2.2.1.trans (h22M.trans hx22)
  have htail := raw_meta_lazy_copy_resume sn (rawPl25.ρ "__libc") ptr idx
    hpcn hrunn h19N h22N
  have hreorderN :
      (((s0.sp + 72#64) ↦₆₄ value) ∗ ((rand + 8#64) ↦₆₄ value)) ∗
        (((ptr + BitVec.ofNat 64 (16 * idx)) ↦₆₄ 25#64) ∗
          ((ptr + BitVec.ofNat 64 (16 * idx) + 8#64) ↦₆₄ rand)) ∗
        ((rawPl25.ρ "__libc" + 8#64) ↦₆₄ ptr) =
      ((rawPl25.ρ "__libc" + 8#64) ↦₆₄ ptr) ∗
        (((s0.sp + 72#64) ↦₆₄ value) ∗ ((rand + 8#64) ↦₆₄ value)) ∗
        (((ptr + BitVec.ofNat 64 (16 * idx)) ↦₆₄ 25#64) ∗
          ((ptr + BitVec.ofNat 64 (16 * idx) + 8#64) ↦₆₄ rand)) := by sep_frame
  rw [hreorderN]
  refine heapVecU8_seq_frame htail ?_
  intro sf U hpcf hrunf ⟨⟨hspF, h0F, h19F, h20F, h21F, h22F, hcsF,
      hprocF, hbrkF, hmemF, hphysF⟩, hU⟩
  apply SepWP.done hpcf hrunf
  have hperm : sf.mem.perm = s0.mem.perm := by rw [hmemF, hpermN, hmemM]
  have hphys : sf.physMemAvail = s0.physMemAvail := hphysF.trans (hphysN.trans hphysM)
  have hpot : physPlusRw sf = physPlusRw s0 := by
    simp only [physPlusRw, hphys, rwBytes_congr (fun a => congrFun hperm a)]
  refine ⟨⟨hspF.trans (hspN.trans hspM), h0F, h19F,
    h20F.trans (hcsN.2.1.trans h20M),
    h21F.trans (hcsN.2.2.1.trans h21M), h22F, ?_,
    procPreserved_trans hprocM (procPreserved_trans hprocN hprocF),
    hbrkF.trans (hbrkN.trans hbrkM), hperm, hphys, hpot,
    heapRwUpgrade_of_perm _ _ [] (fun a => congrFun hperm a),
    by rwa [hmemF]⟩, Entails.trans (sepConj_mono_left hU) (by sep_frame)⟩
  simp only [Cs23Preserved, Cs25Preserved, CalleeSavedPreserved] at hcsM hcsN hcsF ⊢
  rcases hcsM with ⟨h23, h24, h25, h26, h27, h28, hv⟩
  rcases hcsN with ⟨_, _, _, _, g23, g24, g25, g26, g27, g28, _, gv⟩
  rcases hcsF with ⟨f23, f24, f25, f26, f27, f28, fv⟩
  exact ⟨f23.trans (g23.trans h23), f24.trans (g24.trans h24),
    f25.trans (g25.trans h25), f26.trans (g26.trans h26),
    f27.trans (g27.trans h27), f28.trans (g28.trans h28), fv.trans (gv.trans hv)⟩

end CaseStudies.AlloyRlp.Proofs.Raw
