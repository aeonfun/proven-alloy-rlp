module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawBrkReturn
public import CaseStudies.AlloyRlp.Proofs.HeaderRawBrkFallbackReturn
public import CaseStudies.AlloyRlp.Proofs.HeaderRawBrkGrow

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs
open VerifiedLibraries.Mallocng.Proofs.AllocMetaFullH

set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Exact owned normal alternatives after trying ordinary metadata brk growth. -/
def rawMetaGrowStorage [RlpRawPlaced] (entry : State) (origin : Memory)
    (sp ctx oldBrk shift tp secret head tail : BitVec 64) (errnoVal : BitVec 32)
    (len : Nat) (sf : State) : SepProp :=
  ∃∗ usedBrk : Bool, if usedBrk then
  (⌜sf.brk = oldBrk + 4096#64 ∧ sf.readReg64 .x0 = oldBrk + 24#64 ∧
    oldBrk.toNat + 4096 ≤ 2^48 ∧ origin.canMap oldBrk 4096 = true ∧
    (∀ a, (sf.mem.perm a).mapped = true → (origin.perm a).mapped = true ∨
      InRegion oldBrk 4096 a)⌝ ∗
    rawMetaBrkReturnStorage entry sp ctx oldBrk (oldBrk + 4096#64) secret head tail ∗
    memMapped oldBrk 4096 ∗ ((ctx + 48#64) ↦₆₄ shift) ∗
    memRegion (sp - 64#64) 64 ∗ ((tp - 0xa4#64) ↦₃₂ errnoVal) ∗
    ((rawMpl.ρ "__libc" + 48#64) ↦₆₄ 4096#64)) else
  (∃∗ mb : BitVec 64,
    ⌜sf.brk = oldBrk ∧ sf.readReg64 .x0 = mb + 4096#64 + 24#64 ∧
      origin.canMap mb len = true ∧
      (∀ a, (sf.mem.perm a).mapped = true → (origin.perm a).mapped = true ∨
        InRegion mb len a)⌝ ∗
    rawMetaReserveReturnStorage entry sp ctx mb (2#64 <<< (shift.toNat % 64)) shift tp
      secret head tail errnoVal len ∗ ((ctx + 920#64) ↦₆₄ (-1#64)))

/-- The origin used for freshness and mapping accounting depends only on
permissions, so actual prologue stores do not change this storage view. -/
theorem raw_meta_grow_storage_perm [RlpRawPlaced] (entry : State) {m0 m1 : Memory}
    (hperm : m0.perm = m1.perm)
    (sp ctx oldBrk shift tp secret head tail : BitVec 64) (errnoVal : BitVec 32)
    (len : Nat) (sf : State) :
    rawMetaGrowStorage entry m0 sp ctx oldBrk shift tp secret head tail errnoVal len sf =
      rawMetaGrowStorage entry m1 sp ctx oldBrk shift tp secret head tail errnoVal len sf := by
  unfold rawMetaGrowStorage
  simp only [Memory.canMap_congr hperm, hperm]

/-- Actual ordinary one-page brk growth, all success/collision/terminal
outcomes, fallback mmap activation if needed, metadata commit and RET.
Every syscall uses the real standard handler; no success premise is used. -/
theorem raw_meta_brk_grow_return [RlpRawPlaced] (entry s0 : State)
    (ctx shift priorArea tp secret head tail priorNext priorAvail : BitVec 64)
    (errnoVal : BitVec 32) (len : Nat)
    (hge : 8192 ≤ len) (hmax : len ≤ 2^63 - 2) (hdiv : 4096 ∣ len)
    (hlen : (4096#64 * (2#64 <<< (shift.toNat % 64))).toNat = len)
    (hold : 4096 ∣ s0.brk.toNat) (hmin : s0.brkStart.toNat ≤ s0.brk.toNat)
    (hfit : s0.brk.toNat ≤ 2^48)
    (hpc : s0.pc = rawPl25.base + 284#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (htp : s0.tpidrEl0 = tp)
    (hctx20 : s0.readReg64 .x20 + lo12Of (rawPl25.ρ "__malloc_context") = ctx)
    (hpage : s0.readReg64 .x24 = 4096#64)
    (hap : s0.readReg64 .x21 = s0.brk)
    (hnew : s0.readReg64 .x22 = s0.brk + 4096#64)
    (hcs : Cs25Preserved entry s0)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl s0.mem) :
    SepWP (rawPC25.rebase rawPl25.base (fun _ => none)) (entry.readReg64 .lr) s0
      ((((ctx + 40#64) ↦₆₄ 0#64) ∗ ((ctx + 920#64) ↦₆₄ s0.brk)) ∗
        (((ctx + 48#64) ↦₆₄ shift) ∗ ((ctx + 72#64) ↦₆₄ priorArea) ∗
          stackFrame s0 64 ∗ ((tp - 0xa4#64) ↦₃₂ errnoVal) ∗
          ((rawMpl.ρ "__libc" + 48#64) ↦₆₄ 4096#64) ∗
          (ctx ↦₆₄ secret) ∗ ((ctx + 56#64) ↦₆₄ head) ∗ ((ctx + 64#64) ↦₆₄ tail) ∗
          (if tail = 0#64 then emp else (tail + 8#64) ↦₆₄ priorNext) ∗
          rawMetaSavedRegs s0.sp entry ∗ ((ctx + 24#64) ↦₆₄ priorAvail) ∗
          ((ctx + 32#64) ↦₆₄ 0#64)))
      (sepPostState (fun sf => sf.sp = s0.sp + 80#64 ∧ CalleeSavedPreserved entry sf ∧
        MallocngProcPreserved s0 sf ∧ physPlusRw s0 ≤ physPlusRw sf ∧
        HeapRwUpgrade s0.mem sf.mem [] ∧
        alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl sf.mem)
        (fun sf => rawMetaGrowStorage entry s0.mem s0.sp ctx s0.brk shift tp secret head tail errnoVal len sf))
      (fun sf => ⌜physPlusRw sf = physPlusRw s0 ∧ HeapRwUpgrade s0.mem sf.mem [] ∧
        (sf.physMemAvail < 4096 ∨ ¬ MallocngHasGap sf.mem len) ∧ sf.physMemAvail = s0.physMemAvail⌝) := by
  have hn : (s0.brk + 4096#64).toNat = s0.brk.toNat + 4096 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hdelta : (s0.brk + 4096#64).toNat - s0.brk.toNat = 4096 := by omega
  have hreq := raw_meta_brk_grow_complete s0 (s0.brk + 4096#64) hpc hrun hnew
    (by intro hz; rw [hz] at hn; simp at hn)
    (by omega) (by omega) hold (by
      rw [hn]; obtain ⟨k, hk⟩ := hold; exact ⟨k + 1, by omega⟩)
  have hreq' := SepWP.mono hreq (fun _ _ _ _ hp => hp)
    (oom' := fun sf => ⌜physPlusRw sf = physPlusRw s0 ∧ HeapRwUpgrade s0.mem sf.mem [] ∧
      (sf.physMemAvail < 4096 ∨ ¬ MallocngHasGap sf.mem len) ∧ sf.physMemAvail = s0.physMemAvail⌝) (by
        intro sf R _ hm
        rw [satisfies_pure_sepConj] at hm ⊢
        rcases hm with ⟨⟨hmem, hphys, hpot, hshort⟩, hR⟩
        exact ⟨⟨hpot, by rw [hmem]; exact heapRwUpgrade_of_perm _ _ [] (fun _ => rfl),
          Or.inl (by rw [hphys]; simpa only [hdelta] using hshort), hphys⟩, hR⟩)
  rw [← emp_sepConj ((((ctx + 40#64) ↦₆₄ 0#64) ∗ ((ctx + 920#64) ↦₆₄ s0.brk)) ∗
    (((ctx + 48#64) ↦₆₄ shift) ∗ ((ctx + 72#64) ↦₆₄ priorArea) ∗
      stackFrame s0 64 ∗ ((tp - 0xa4#64) ↦₃₂ errnoVal) ∗
      ((rawMpl.ρ "__libc" + 48#64) ↦₆₄ 4096#64) ∗
      (ctx ↦₆₄ secret) ∗ ((ctx + 56#64) ↦₆₄ head) ∗ ((ctx + 64#64) ↦₆₄ tail) ∗
      (if tail = 0#64 then emp else (tail + 8#64) ↦₆₄ priorNext) ∗
      rawMetaSavedRegs s0.sp entry ∗ ((ctx + 24#64) ↦₆₄ priorAvail) ∗
      ((ctx + 32#64) ↦₆₄ 0#64)))]
  refine heapVecU8_seq_frame hreq' ?_
  intro sm Q hpcm hrunm ⟨hspm, hproc, hcsM, hpot, hup, hout⟩
  have hspA : sm.spAligned = true := by simpa only [State.spAligned, hspm] using hsp
  have hctxM : sm.readReg64 .x20 + lo12Of (rawPl25.ρ "__malloc_context") = ctx := by
    rw [hcsM.2.1]; exact hctx20
  have hpageM : sm.readReg64 .x24 = 4096#64 := hcsM.2.2.2.2.2.1.trans hpage
  have hapM : sm.readReg64 .x21 = s0.brk := hcsM.2.2.1.trans hap
  have hnewM : sm.readReg64 .x22 = s0.brk + 4096#64 := hcsM.2.2.2.1.trans hnew
  have hcs0 := raw_meta_cs25_trans hcs (raw_meta_cs25_of_callee hcsM)
  have htpM : sm.tpidrEl0 = tp := hproc.2.2.1.trans htp
  have hprocEq (sf : State) : MallocngProcPreserved sm sf = MallocngProcPreserved s0 sf := by
    rcases hproc with ⟨hf, ht, hp, hb, ho, hs, ha⟩
    simp only [MallocngProcPreserved, hf, ht, hp, hb, ho, hs, ha]
  rcases hout with ⟨hx0, hbrk, hmem, hfitM, hfresh, hQ⟩ | ⟨hx0, hbrk, hmem, hQ⟩
  · apply SepWP.weaken_pre (sepConj_mono_left hQ)
    rw [hdelta]
    have hclM : alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl sm.mem := by
      rw [hmem]; exact hcl.of_keepsFrozen (Memory.keepsFrozen_mapZero _ _ _)
    have hcall := raw_meta_brk_grow_accepted_return entry sm ctx s0.brk (s0.brk + 4096#64)
      s0.brk priorArea secret head tail priorNext priorAvail hpcm hrunm hspA
      (hnewM.trans hx0.symm) hctxM hpageM hnewM hapM hcs0 hclM
    refine SepWP.weaken_pre ?_ (heapVecU8_seq_frame
      (SepWP.mono hcall (fun _ _ _ _ hp => hp))
      (F := memMapped s0.brk 4096 ∗ ((ctx + 48#64) ↦₆₄ shift) ∗
        stackFrame s0 64 ∗ ((tp - 0xa4#64) ↦₃₂ errnoVal) ∗
        ((rawMpl.ρ "__libc" + 48#64) ↦₆₄ 4096#64)) ?_)
    · simp only [hspm]; sep_entail
    · intro sf T hpcf hrunf
        ⟨⟨h0F, hspF, hcsF, hprocF, hbrkF, hpermF, _, hpotF, _, hclF⟩, hT⟩
      apply SepWP.done hpcf hrunf
      refine ⟨⟨hspF.trans (congrArg (· + 80#64) hspm), hcsF,
        (hprocEq sf).mp hprocF, by rw [hpotF, hpot]; exact Nat.le_refl _,
        by simpa only [HeapRwUpgrade, hpermF] using hup, hclF⟩, ?_⟩
      apply Entails.trans (sepConj_mono_left hT)
      unfold rawMetaGrowStorage
      apply Entails.sepExists_right true
      apply Entails.pure_right ⟨hbrkF.trans hbrk, h0F, by omega,
        by simpa only [hdelta] using hfresh, by
          intro a hmapped
          by_cases hin : InRegion s0.brk 4096 a
          · exact Or.inr hin
          · apply Or.inl
            rw [hpermF, hmem, Memory.perm_mapZero] at hmapped
            simpa only [hdelta, show decide ((a - s0.brk).toNat < 4096) = false from
              decide_eq_false hin, Bool.false_and, Bool.false_eq_true, ite_false] using hmapped⟩
      simp only [hspm, stackFrame]; sep_entail
  · apply SepWP.weaken_pre (sepConj_mono_left hQ)
    rw [emp_sepConj]
    have hclM : alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl sm.mem := by rwa [hmem]
    have hcall := raw_meta_brk_grow_rejected_return entry sm ctx shift s0.brk priorArea tp
      secret head tail priorNext priorAvail errnoVal len hge hmax hdiv hlen hpcm hrunm
      (by rw [hnewM, hx0]; intro he; bv_arith) hspA htpM hpageM hctxM hcs0 hclM
    have hcall' := SepWP.mono hcall (fun _ _ _ _ hp => hp)
      (oom' := fun sf => ⌜physPlusRw sf = physPlusRw s0 ∧ HeapRwUpgrade s0.mem sf.mem [] ∧
        (sf.physMemAvail < 4096 ∨ ¬ MallocngHasGap sf.mem len) ∧ sf.physMemAvail = s0.physMemAvail⌝) (by
          intro sf R _ hm
          rw [satisfies_pure_sepConj] at hm ⊢
          rcases hm with ⟨⟨hpotF, hupF, hshort, hphysF⟩, hR⟩
          exact ⟨⟨hpotF.trans hpot, by simpa only [HeapRwUpgrade, hmem] using hupF,
            hshort, hphysF.trans (by unfold physPlusRw at hpot; rw [hmem] at hpot; omega)⟩, hR⟩)
    simp only [stackFrame, hspm, hbrk, sepConj_assoc] at hcall' ⊢
    refine SepWP.mono hcall' ?_
    intro sf T _ _ ⟨mb, h0F, hspF, hcsF, hprocF, hbrkF, hpotF, hupF, hclF, hfresh, hnewMap, hT⟩
    refine ⟨⟨hspF, hcsF, (hprocEq sf).mp hprocF, by rwa [hpot] at hpotF,
      by simpa only [HeapRwUpgrade, hmem] using hupF, hclF⟩, ?_⟩
    apply Entails.trans hT
    unfold rawMetaGrowStorage
    apply Entails.sepExists_right false
    apply Entails.sepExists_right mb
    apply Entails.pure_right ⟨hbrkF, h0F, by rwa [hmem] at hfresh,
      by simpa only [hmem] using hnewMap⟩
    exact Entails.refl _

end CaseStudies.AlloyRlp.Proofs.Raw
