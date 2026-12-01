module
public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorReallocMremapInvoke

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.TierCRealloc
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs
set_option maxHeartbeats 2000000
set_option Elab.async false

/-- The exact owned mapping at the real realloc decision join. -/
def ReallocMremapBufferResult (tp addr : BitVec 64) (errno : BitVec 32)
    (bs : List (BitVec 8)) (oldLen needed : Nat) (before after : State) : SepProp :=
  if after.readReg64 .x0 = BitVec.allOnes 64 then
    ⌜after.mem.perm = before.mem.perm ∧ after.physMemAvail = before.physMemAvail⌝ ∗
    ((tp - 0xa4#64) ↦₃₂ 12#32) ∗ (addr ↦ₛ bs) ∗ memMapped addr oldLen
  else
    ∃∗ newBase : BitVec 64,
      ⌜after.readReg64 .x0 = newBase ∧ newBase ≠ 0#64 ∧ newBase ≠ BitVec.allOnes 64 ∧
        4096 ∣ newBase.toNat ∧ newBase.toNat + needed ≤ 2^48 ∧
        after.mem.perm = (before.mem.remapRw addr oldLen newBase needed).perm ∧
        after.physMemAvail = before.physMemAvail + oldLen - needed ∧
        (before.mem.unmapNonFrozen addr oldLen).canMap newBase needed = true⌝ ∗
      ((tp - 0xa4#64) ↦₃₂ errno) ∗
      (newBase ↦ₛ (bs.take needed ++ List.replicate (needed - oldLen) 0#8)) ∗
      memMapped newBase needed

/-- The actual funded MAYMOVE call and branch back to +0x35c, with the full
720-byte realloc scratch restored and arbitrary owned resources retained.
The syscall's exact permission transition and physical conservation are
threaded together with all saved registers to the original decision join. -/
theorem realloc_mremap_buffer [RlpTierCHeapPlaced]
    (s0 : State) (addr : BitVec 64) (errno : BitVec 32) (bs : List (BitVec 8))
    (oldLen needed : Nat) (Rest : SepProp)
    (hbs : bs.length = oldLen) (hpos : 0 < oldLen) (halOld : 4096 ∣ oldLen)
    (halAddr : 4096 ∣ addr.toNat) (hfit : addr.toNat + oldLen ≤ 2^48)
    (hnew : 0 < needed) (halNew : 4096 ∣ needed)
    (hfund : needed ≤ s0.physMemAvail + oldLen)
    (hpc : s0.pc = tierCReallocPl31.base + 988#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (h0 : s0.readReg64 .x0 = addr) (h1 : (s0.readReg64 .x1).toNat = oldLen)
    (h2 : (s0.readReg64 .x2).toNat = needed) (h3 : s0.readReg32 .x3 = 1#32)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem) :
    SepWP (tierCReallocPC31.rebase tierCReallocPl31.base (fun _ => none))
      (tierCReallocPl31.base + 860#64) s0
      (stackFrameAt s0.sp 720 ∗ ((s0.tpidrEl0 - 0xa4#64) ↦₃₂ errno) ∗
        (addr ↦ₛ bs) ∗ memMapped addr oldLen ∗ Rest)
      (fun sf Q => sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧
        alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl sf.mem ∧
        MallocngProcPreserved s0 sf ∧ sf.brk = s0.brk ∧
        physPlusRw sf = physPlusRw s0 ∧
        (Q ⊢ stackFrameAt s0.sp 720 ∗
          ReallocMremapBufferResult s0.tpidrEl0 addr errno bs oldLen needed s0 sf ∗ Rest)) := by
  have hPA := pageAlignUp_of_dvd_4096 halNew
  have hStack : stackFrameAt s0.sp 720 =
      stackFrame s0 144 ∗ stackFrameAt (s0.sp - 144#64) 576 := by
    rw [show (720 : Nat) = 144 + 576 from rfl,
      stackFrameAt_split _ _ _ (by decide), stackFrame,
      stackFrameAt_eq_memRegion s0.sp 144]
  have hCall := realloc_mremap_invoke s0 addr errno bs oldLen needed hbs hpos halOld
    halAddr hfit hnew (by rwa [hPA]) hpc hrun hsp h0 h1 h2 h3 hcl
  refine SepWP.weaken_pre ?_ (SepWP.seq (heapVecU8_frame hCall
    (F := stackFrameAt (s0.sp - 144#64) 576 ∗ Rest)) ?_)
  · rw [hStack]; sep_entail
  · rintro sf Q hpcf hrunf ⟨Q0, ⟨hspf, hcsf, hclf, hQ0⟩, hQ⟩
    apply SepWP.weaken_pre (Entails.trans hQ (sepConj_mono_left hQ0))
    simp only [tierCAllocatorVmMremapSpec, hPA]
    wp_focus_pure
    rintro ⟨hproc, hbrk, hcon⟩
    apply SepWP.done hpcf hrunf
    refine ⟨hspf, hcsf, hclf, hproc, hbrk, hcon, ?_⟩
    rw [hStack]
    unfold ReallocMremapBufferResult
    by_cases hFail : sf.readReg64 .x0 = BitVec.allOnes 64
    · simp only [hFail, ↓reduceIte]
      apply Entails.trans (Q :=
        ⌜MallocngMappedDelta 0 0 s0.mem sf.mem ∧ sf.mem.perm = s0.mem.perm ∧
          sf.physMemAvail = s0.physMemAvail⌝ ∗
        (stackFrame s0 144 ∗ stackFrameAt (s0.sp - 144#64) 576 ∗
          ((s0.tpidrEl0 - 0xa4#64) ↦₃₂ 12#32) ∗ (addr ↦ₛ bs) ∗
          memMapped addr oldLen ∗ Rest)) (Entails.of_eq (by dsimp only [stackFrame]; ac_rfl))
      apply Entails.pure_left; rintro ⟨_, hp, hf⟩
      apply Entails.trans (Q := ⌜sf.mem.perm = s0.mem.perm ∧
        sf.physMemAvail = s0.physMemAvail⌝ ∗ _)
        (Entails.pure_right ⟨hp, hf⟩ (Entails.refl _))
      sep_entail
    · simp only [hFail, ↓reduceIte, sepExists_sepConj_left, sepExists_sepConj_right]
      apply Entails.sepExists_mono; intro newBase
      apply Entails.trans (Q :=
        ⌜sf.readReg64 .x0 = newBase ∧ newBase ≠ 0#64 ∧ newBase ≠ BitVec.allOnes 64 ∧
          4096 ∣ newBase.toNat ∧ newBase.toNat + needed ≤ 2^48 ∧
          MallocngMappedDelta 1 needed s0.mem sf.mem ∧
          sf.mem.perm = (s0.mem.remapRw addr oldLen newBase needed).perm ∧
          sf.physMemAvail = s0.physMemAvail + oldLen - needed ∧
          (s0.mem.unmapNonFrozen addr oldLen).canMap newBase needed = true⌝ ∗
        (stackFrame s0 144 ∗ stackFrameAt (s0.sp - 144#64) 576 ∗
          ((s0.tpidrEl0 - 0xa4#64) ↦₃₂ errno) ∗
          (newBase ↦ₛ (bs.take needed ++ List.replicate (needed - oldLen) 0#8)) ∗
          memMapped newBase needed ∗ Rest)) (Entails.of_eq (by dsimp only [stackFrame]; ac_rfl))
      apply Entails.pure_left
      rintro ⟨h0f, hn0, hn1, ha, hfitf, _, hp, hf, hcan⟩
      apply Entails.trans (Q := ⌜sf.readReg64 .x0 = newBase ∧ newBase ≠ 0#64 ∧
        newBase ≠ BitVec.allOnes 64 ∧ 4096 ∣ newBase.toNat ∧
        newBase.toNat + needed ≤ 2^48 ∧
        sf.mem.perm = (s0.mem.remapRw addr oldLen newBase needed).perm ∧
        sf.physMemAvail = s0.physMemAvail + oldLen - needed ∧
        (s0.mem.unmapNonFrozen addr oldLen).canMap newBase needed = true⌝ ∗ _)
        (Entails.pure_right ⟨h0f, hn0, hn1, ha, hfitf, hp, hf, hcan⟩ (Entails.refl _))
      sep_entail

end CaseStudies.AlloyRlp.Proofs.TierCRealloc
