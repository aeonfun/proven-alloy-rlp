module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawMallocPotentialDecoderCall
public import CaseStudies.AlloyRlp.Proofs.HeaderRawAllocatorInvoke
import all ProofLib.SepLogic.WP.Defs

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

/-- Permission-preserving instruction segments preserve the physical potential. -/
theorem raw_potential_of_perm {s0 sf : State} (hp : sf.mem.perm = s0.mem.perm)
    (hf : sf.physMemAvail = s0.physMemAvail) : physPlusRw sf = physPlusRw s0 := by
  simp only [physPlusRw, hf, rwBytes_congr (fun a => congrFun hp a)]

theorem raw_potential_of_pure {s0 sf : State} (h : ProofLib.NonSyscallPreserved s0 sf) :
    physPlusRw sf = physPlusRw s0 :=
  raw_potential_of_perm h.2.1 h.2.2.2.2.1

/-- The complete real malloc supplies the usual normal call postcondition and
physical potential. Extra allocator mapping ownership is trimmed only at the
memory-satisfaction boundary, preserving the caller's entire frame. -/
theorem raw_allocator_charged_call [RlpRawPlaced] (γ : GhostName)
    (req tp brkStart : BitVec 64) (b : MallocngBudget)
    (ivs : List (BitVec 64 × Nat)) (s0 : State)
    (hreq : req.toNat ≤ MallocngMaxAllocSize)
    (hpc : s0.pc = rawMpl.base 22) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx0 : s0.readReg64 .x0 = req)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl s0.mem) :
    let J := VerifiedLibraries.Mallocng.Proofs.mallocngIface
    let A := rawAllocatorAddrs rawMpl
    SepWP (rawPC16.rebase rawPl16.base (fun _ => none)) (s0.readReg64 .lr) s0
      (MallocngEnv J γ A tp brkStart b ivs s0 ∗ stackFrameAt s0.sp mallocngStackBytes)
      (fun sf Q =>
        physPlusRw s0 ≤ physPlusRw sf ∧
        s0.physMemAvail ≤ sf.physMemAvail + rawMallocPhysicalBound req.toNat b.peakCount ∧
        sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧ MallocngProcPreserved s0 sf ∧
        (Q ⊢
          ⌜sf.readReg64 .x0 ≠ 0#64 ∧ 16 ∣ (sf.readReg64 .x0).toNat ∧
            (sf.readReg64 .x0).toNat + req.toNat < 2^64 ∧
            MallocngCallAccounting 16 (MallocngStepBound req.toNat b.peakCount) s0 sf⌝ ∗
          J.Block γ (sf.readReg64 .x0) req.toNat ∗ memRegion (sf.readReg64 .x0) req.toNat ∗
          MallocngPostEnv J γ A tp brkStart (mallocngAllocBudget true req.toNat b) ivs s0 sf ∗
          stackFrameAt s0.sp mallocngStackBytes))
      (fun sf => ⌜physPlusRw s0 ≤ physPlusRw sf ∧
        s0.physMemAvail ≤ sf.physMemAvail + rawMallocPhysicalBound req.toNat b.peakCount⌝) := by
  dsimp only
  have hc := raw_malloc_potential_decoder_call b γ tp brkStart req ivs hreq s0 hpc hrun hsp hx0 hcl
  unfold SepWP reaches_pc at hc ⊢
  intro R hm hcode
  obtain ⟨sf, hs, hout⟩ := hc R hm hcode
  refine ⟨sf, hs, ?_⟩
  rcases hout with ⟨hpcF, hrunF, Q, hQ, hp, hpost⟩ | ho
  · left
    have hh := Satisfies.mono (sepConj_mono_left hpost) hQ
    dsimp only at hh
    unfold rawMallocPotentialEnvStorage at hh
    rw [sepExists_sepConj_left, sepExists_sepConj_left, satisfies_sepExists] at hh
    obtain ⟨Extra, hh⟩ := hh
    simp only [sepConj_assoc, satisfies_pure_sepConj] at hh
    obtain ⟨⟨hwf, haccount⟩, hh⟩ := hh
    let B := VerifiedLibraries.Mallocng.Proofs.mallocngIface.Block γ (sf.readReg64 .x0) req.toNat ∗
      memRegion (sf.readReg64 .x0) req.toNat ∗
      MallocngPostEnv VerifiedLibraries.Mallocng.Proofs.mallocngIface γ (rawAllocatorAddrs rawMpl)
        tp brkStart (mallocngAllocBudget true req.toNat b) ivs s0 sf ∗
      stackFrameAt s0.sp mallocngStackBytes
    have hmem : sf.mem ⊨ B ∗ R := by
      have hstack : stackFrameAt s0.sp mallocngStackBytes =
          stackFrame s0 704 ∗ stackFrameAt (s0.sp - 704#64) 320 := by
        change stackFrameAt s0.sp (704 + 320) = _
        rw [stackFrameAt_split s0.sp 704 320, stackFrameAt_eq_memRegion _ 704 (by decide)]
      have he : (VerifiedLibraries.Mallocng.Proofs.mallocngIface.Block γ (sf.readReg64 .x0) req.toNat ∗
          memRegion (sf.readReg64 .x0) req.toNat ∗
          MallocngPostEnv VerifiedLibraries.Mallocng.Proofs.mallocngIface γ (rawAllocatorAddrs rawMpl)
            tp brkStart (mallocngAllocBudget true req.toNat b) ivs s0 sf ∗ stackFrame s0 704 ∗
          Extra ∗ stackFrameAt (s0.sp - 704#64) 320 ∗ R) = (B ∗ R) ∗ Extra := by
        dsimp only [B]; rw [hstack]; ac_rfl
      rw [he] at hh
      exact Satisfies.of_sep_left hh
    refine ⟨hpcF, hrunF, B, hmem, hp.2.2.2.2.1, by simpa only [hx0] using hp.2.2.2.2.2, hp.1, hp.2.1, hp.2.2.1, ?_⟩
    apply Entails.pure_right
    exact ⟨hwf.1, hwf.2.1, (by have h := hwf.2.2.1; omega), haccount.1,
      MallocngMappedDelta.mono (Nat.le_refl _) (MallocngTightStepBound_le_stepBound _ _) haccount.2⟩
    exact Entails.refl _
  · exact Or.inr ho

theorem raw_allocator_potential_call [RlpRawPlaced] (γ : GhostName)
    (req tp brkStart : BitVec 64) (b : MallocngBudget)
    (ivs : List (BitVec 64 × Nat)) (s0 : State)
    (hreq : req.toNat ≤ MallocngMaxAllocSize)
    (hpc : s0.pc = rawMpl.base 22) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (hx0 : s0.readReg64 .x0 = req)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl s0.mem) :
    let J := VerifiedLibraries.Mallocng.Proofs.mallocngIface
    let A := rawAllocatorAddrs rawMpl
    SepWP (rawPC16.rebase rawPl16.base (fun _ => none)) (s0.readReg64 .lr) s0
      (MallocngEnv J γ A tp brkStart b ivs s0 ∗ stackFrameAt s0.sp mallocngStackBytes)
      (fun sf Q =>
        physPlusRw s0 ≤ physPlusRw sf ∧
        sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧ MallocngProcPreserved s0 sf ∧
        (Q ⊢
          ⌜sf.readReg64 .x0 ≠ 0#64 ∧ 16 ∣ (sf.readReg64 .x0).toNat ∧
            (sf.readReg64 .x0).toNat + req.toNat < 2^64 ∧
            MallocngCallAccounting 16 (MallocngStepBound req.toNat b.peakCount) s0 sf⌝ ∗
          J.Block γ (sf.readReg64 .x0) req.toNat ∗ memRegion (sf.readReg64 .x0) req.toNat ∗
          MallocngPostEnv J γ A tp brkStart (mallocngAllocBudget true req.toNat b) ivs s0 sf ∗
          stackFrameAt s0.sp mallocngStackBytes))
      (fun sf => ⌜physPlusRw s0 ≤ physPlusRw sf⌝) := by
  dsimp only
  refine SepWP.mono (raw_allocator_charged_call γ req tp brkStart b ivs s0 hreq hpc hrun hsp hx0 hcl) ?_ ?_
  · rintro sf Q _ _ ⟨hpot, hcharge, hspF, hcs, hproc, hQ⟩
    exact ⟨hpot, hspF, hcs, hproc, hQ⟩
  · intro sf R _ ho
    rw [satisfies_pure_sepConj] at ho ⊢
    exact ⟨ho.1.1, ho.2⟩

end CaseStudies.AlloyRlp.Proofs.Raw
