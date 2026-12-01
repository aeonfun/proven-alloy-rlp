module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawInitialBranches
public import CaseStudies.AlloyRlp.Proofs.HeaderRawBrkInitialSaved

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs
open VerifiedLibraries.Mallocng.Proofs.AllocMetaFullH

set_option maxHeartbeats 8000000
set_option Elab.async false

/-- Exact newly mapped-byte cover of the first metadata allocation.
The returned slot identifies the mmap reservation; accepted brk uses the
original two-page interval, including its subsequently decommitted guard. -/
def RawMetaInitialMapping (s0 sf : State) (len : Nat) : Prop :=
  ∀ a, (sf.mem.perm a).mapped = true → (s0.mem.perm a).mapped = true ∨
    InRegion (if sf.brk = s0.brk then sf.readReg64 .x0 - 4120#64 else s0.brk)
      (if sf.brk = s0.brk then len else 8192) a

theorem raw_meta_initial_mapping_perm {s0 sm sf : State} {len : Nat}
    (hperm : sm.mem.perm = s0.mem.perm) (hbrk : sm.brk = s0.brk)
    (h : RawMetaInitialMapping sm sf len) : RawMetaInitialMapping s0 sf len := by
  simpa only [RawMetaInitialMapping, hperm, hbrk] using h

/-- Exact initial metadata page/guard versus full fallback reservation. -/
def rawMetaInitialStorage [RlpRawPlaced] (entry : State)
    (sp ctx oldBrk shift tp secret head tail : BitVec 64) (errnoVal : BitVec 32)
    (len : Nat) (sf : State) : SepProp :=
  ∃∗ usedBrk : Bool, if usedBrk then
  (⌜sf.brk = oldBrk + 8192#64 ∧ sf.readReg64 .x0 = oldBrk + 4096#64 + 24#64 ∧
      oldBrk.toNat + 8192 ≤ 2^48⌝ ∗
    rawMetaBrkReturnStorage entry sp ctx (oldBrk + 4096#64) (oldBrk + 8192#64) secret head tail ∗
    (oldBrk ↦ₙ List.replicate 4096 0#8) ∗ memMapped oldBrk 4096 ∗
    memMapped (oldBrk + 4096#64) 4096 ∗ ((ctx + 48#64) ↦₆₄ shift) ∗
    memRegion (sp - 64#64) 64 ∗ ((tp - 0xa4#64) ↦₃₂ errnoVal) ∗
    ((rawMpl.ρ "__libc" + 48#64) ↦₆₄ 4096#64)) else
  (∃∗ mb : BitVec 64,
    ⌜sf.brk = oldBrk ∧ sf.readReg64 .x0 = mb + 4096#64 + 24#64⌝ ∗
    rawMetaReserveReturnStorage entry sp ctx mb (2#64 <<< (shift.toNat % 64)) shift tp
      secret head tail errnoVal len ∗ ((ctx + 920#64) ↦₆₄ (-1#64)))

/-- Actual initial query and two-page growth, guard decommit or collision
fallback, metadata commit and RET. All request arguments and saved-register
facts are proved from the real execution; no successful syscall is assumed. -/
theorem raw_meta_brk_initial_return [RlpRawPlaced] (entry s0 : State)
    (ctx shift priorBrk priorArea tp secret head tail priorNext priorAvail : BitVec 64)
    (errnoVal : BitVec 32) (len : Nat)
    (hge : 8192 ≤ len) (hmax : len ≤ 2^63 - 2) (hdiv : 4096 ∣ len)
    (hlen : (4096#64 * (2#64 <<< (shift.toNat % 64))).toNat = len)
    (hold : 4096 ∣ s0.brk.toNat) (hmin : s0.brkStart.toNat ≤ s0.brk.toNat)
    (hfit : s0.brk.toNat ≤ 2^48) (hlow : 65536 ≤ s0.brk.toNat)
    (hpc : s0.pc = rawPl25.base + 424#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true) (htp : s0.tpidrEl0 = tp)
    (hx1 : s0.readReg64 .x1 = ctx)
    (hctx20 : s0.readReg64 .x20 + lo12Of (rawPl25.ρ "__malloc_context") = ctx)
    (hpage : s0.readReg64 .x24 = 4096#64)
    (hcs : Cs25Preserved entry s0)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl s0.mem) :
    SepWP (rawPC25.rebase rawPl25.base (fun _ => none)) (entry.readReg64 .lr) s0
      (((ctx + 920#64) ↦₆₄ priorBrk) ∗
        (((ctx + 40#64) ↦₆₄ 0#64) ∗ ((ctx + 48#64) ↦₆₄ shift) ∗
          ((ctx + 72#64) ↦₆₄ priorArea) ∗ stackFrame s0 64 ∗
          ((tp - 0xa4#64) ↦₃₂ errnoVal) ∗
          ((rawMpl.ρ "__libc" + 48#64) ↦₆₄ 4096#64) ∗
          (ctx ↦₆₄ secret) ∗ ((ctx + 56#64) ↦₆₄ head) ∗ ((ctx + 64#64) ↦₆₄ tail) ∗
          (if tail = 0#64 then emp else (tail + 8#64) ↦₆₄ priorNext) ∗
          rawMetaSavedRegs s0.sp entry ∗ ((ctx + 24#64) ↦₆₄ priorAvail) ∗
          ((ctx + 32#64) ↦₆₄ 0#64)))
      (sepPostState (fun sf => sf.sp = s0.sp + 80#64 ∧ CalleeSavedPreserved entry sf ∧
        MallocngProcPreserved s0 sf ∧ physPlusRw s0 ≤ physPlusRw sf ∧
        HeapRwUpgrade s0.mem sf.mem [] ∧
        alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl sf.mem ∧
        RawMetaInitialMapping s0 sf len)
        (fun sf => rawMetaInitialStorage entry s0.sp ctx s0.brk shift tp secret head tail errnoVal len sf))
      (fun sf => ⌜physPlusRw sf = physPlusRw s0 ∧ HeapRwUpgrade s0.mem sf.mem [] ∧
        (sf.physMemAvail < 8192 ∨ ¬ MallocngHasGap sf.mem len) ∧ sf.physMemAvail = s0.physMemAvail⌝) := by
  have hreq := raw_meta_brk_initial_complete_saved s0 ctx priorBrk hpc hrun hx1 hpage
    hold hmin hfit hcl
  have hreq' := SepWP.mono hreq (fun _ _ _ _ hp => hp)
    (oom' := fun sf => ⌜physPlusRw sf = physPlusRw s0 ∧ HeapRwUpgrade s0.mem sf.mem [] ∧
      (sf.physMemAvail < 8192 ∨ ¬ MallocngHasGap sf.mem len) ∧ sf.physMemAvail = s0.physMemAvail⌝) (by
        intro sf R _ hm
        rw [satisfies_pure_sepConj] at hm ⊢
        rcases hm with ⟨⟨hperm, hphysF, hpot, hshort⟩, hR⟩
        exact ⟨⟨hpot, heapRwUpgrade_of_perm _ _ [] (fun a => congrFun hperm a),
          Or.inl hshort, hphysF⟩, hR⟩)
  refine heapVecU8_seq_frame hreq' ?_
  intro sm Q hpcm hrunm
    ⟨hspm, hproc, hx1M, hx24, hx22, hpot, hup, hclM, hx20, hcsM, hout⟩
  have hspA : sm.spAligned = true := by simpa only [State.spAligned, hspm] using hsp
  have hctxM : sm.readReg64 .x20 + lo12Of (rawPl25.ρ "__malloc_context") = ctx := by
    rw [hx20]; exact hctx20
  have hcs0 := raw_meta_cs25_trans hcs hcsM
  have htpM : sm.tpidrEl0 = tp := hproc.2.2.1.trans htp
  have hprocEq (sf : State) : MallocngProcPreserved sm sf = MallocngProcPreserved s0 sf := by
    rcases hproc with ⟨hf, ht, hp, hb, ho, hs, ha⟩
    simp only [MallocngProcPreserved, hf, ht, hp, hb, ho, hs, ha]
  rcases hout with ⟨hx0, hbrk, hphys, hperm, hfitM, _, hQ⟩ |
    ⟨hx0, hbrk, hphys, hperm, hQ⟩
  · apply SepWP.weaken_pre (sepConj_mono_left hQ)
    have hap : s0.brk + 8192#64 - 4096#64 = s0.brk + 4096#64 := by bv_arith
    have hcall := raw_meta_brk_initial_accepted_return entry sm ctx s0.brk (s0.brk + 8192#64)
      priorArea tp secret head tail priorNext priorAvail errnoVal hlow hold (by omega)
      hpcm hrunm hspA htpM hx1M hctxM hx24 hx22 hx0 hcs0 hclM
    simp only [hap] at hcall
    refine SepWP.weaken_pre ?_ (heapVecU8_seq_frame
      (SepWP.mono hcall (fun _ _ _ _ hp => hp))
      (F := memMapped (s0.brk + 4096#64) 4096 ∗ ((ctx + 48#64) ↦₆₄ shift) ∗
        ((rawMpl.ρ "__libc" + 48#64) ↦₆₄ 4096#64)) ?_)
    · rw [show (8192 : Nat) = 4096 + 4096 by rfl, pointsToBytes_replicate_split,
        memMapped_split _ 4096 4096 (by decide)]
      simp only [hspm, stackFrame]; sep_entail
    · intro sf T hpcf hrunf
        ⟨⟨h0F, hspF, hcsF, hprocF, hbrkF, _, hpotF, hupF, hclF, hdelta⟩, hT⟩
      apply SepWP.done hpcf hrunf
      refine ⟨⟨hspF.trans (congrArg (· + 80#64) hspm), hcsF,
        (hprocEq sf).mp hprocF, by rw [hpotF, hpot]; exact Nat.le_refl _,
        ?_, hclF, ?_⟩, ?_⟩
      · intro a hm hr
        have hpa : sm.mem.perm a = s0.mem.perm a := by
          rw [hperm, Memory.perm_mapZero]
          simp [hm]
        rcases hupF a (by rwa [hpa]) hr with hold | hin
        · exact Or.inl (hpa.symm.trans hold)
        · simp [MallocngInIntervals] at hin
      · have hchanged : sf.brk ≠ s0.brk := by rw [hbrkF, hbrk]; bv_arith
        intro a hm
        have hmid := mapped_mono_of_mappedDelta_zero hdelta a hm
        rw [hperm, Memory.perm_mapZero] at hmid
        simp only [ite_eq_right hchanged]
        split at hmid
        · rename_i hc
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
          exact Or.inr hc.1
        · exact Or.inl hmid
      · apply Entails.trans (sepConj_mono_left hT)
        unfold rawMetaInitialStorage
        apply Entails.sepExists_right true
        apply Entails.pure_right ⟨hbrkF.trans hbrk, h0F, hfitM⟩
        simp only [hspm, stackFrame]; sep_entail
  · apply SepWP.weaken_pre (sepConj_mono_left hQ)
    have hcall := raw_meta_brk_initial_rejected_return entry sm ctx shift s0.brk priorArea tp
      secret head tail priorNext priorAvail errnoVal len hge hmax hdiv hlen hpcm hrunm
      (by rw [hx22, hx0]; intro he; bv_arith) hspA htpM hx24 hctxM hcs0 hclM
    have hcall' := SepWP.mono hcall (fun _ _ _ _ hp => hp)
      (oom' := fun sf => ⌜physPlusRw sf = physPlusRw s0 ∧ HeapRwUpgrade s0.mem sf.mem [] ∧
        (sf.physMemAvail < 8192 ∨ ¬ MallocngHasGap sf.mem len) ∧ sf.physMemAvail = s0.physMemAvail⌝) (by
          intro sf R _ hm
          rw [satisfies_pure_sepConj] at hm ⊢
          rcases hm with ⟨⟨hpotF, hupF, hshort, hphysF⟩, hR⟩
          refine ⟨⟨hpotF.trans hpot, by simpa only [HeapRwUpgrade, hperm] using hupF, ?_, hphysF.trans hphys⟩, hR⟩
          rcases hshort with hs | hg
          · exact Or.inl (by omega)
          · exact Or.inr hg)
    simp only [stackFrame, hspm, hbrk, sepConj_assoc] at hcall' ⊢
    refine SepWP.weaken_pre (by sep_entail) (SepWP.mono hcall' ?_)
    intro sf T _ _ ⟨mb, h0F, hspF, hcsF, hprocF, hbrkF, hpotF, hupF, hclF, hnew, hT⟩
    refine ⟨⟨hspF, hcsF, (hprocEq sf).mp hprocF, by rwa [hpot] at hpotF,
      by simpa only [HeapRwUpgrade, hperm] using hupF, hclF, ?_⟩, ?_⟩
    · have hsame : sf.brk = s0.brk := hbrkF
      have hbase : sf.readReg64 .x0 - 4120#64 = mb := by rw [h0F]; bv_arith
      simpa only [RawMetaInitialMapping, ite_eq_left hsame, hbase, hperm] using hnew
    apply Entails.trans hT
    unfold rawMetaInitialStorage
    apply Entails.sepExists_right false
    apply Entails.sepExists_right mb
    apply Entails.pure_right ⟨hbrkF, h0F⟩
    exact Entails.refl _

end CaseStudies.AlloyRlp.Proofs.Raw
