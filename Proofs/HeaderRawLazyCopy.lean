module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawLazyInit
public import CaseStudies.AlloyRlp.Proofs.HeaderRawRuntime
public import CaseStudies.AlloyRlp.Proofs.HeapVecU8Oom

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs
open VerifiedLibraries.Mallocng.Proofs.AllocMetaFullH

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

@[simp, arm64_norm, wp_norm] theorem raw_meta_memcpy_target [RlpRawPlaced] :
    rawPl25.base + 160#64 + (rawPl25.ρ "memcpy" - rawPl25.base - 160#64) =
      rawMpl.base 19 := by
  have hl : lookupBlockSym "memcpy" alloyRlpTierCHeapMultiLib.blocks = some (19, 0) := by decide
  have ha : rawPl25.ρ "memcpy" = rawMpl.base 19 := by
    simp [rawPl25, MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, hl]
  rw [ha]
  bv_arith

/-- The AT_RANDOM tag takes the actual memcpy call and derives every
argument, including the second eight bytes of the random block. -/
theorem raw_meta_lazy_random_request [RlpRawPlaced] (s0 : State)
    (ptr rand dst : BitVec 64) (idx : Nat)
    (hpc : s0.pc = rawPl25.base + 172#64) (hrun : s0.status = .Running)
    (hx0 : s0.readReg64 .x0 = ptr)
    (hx19 : s0.readReg64 .x19 = BitVec.ofNat 64 (16 * idx))
    (hx21 : s0.readReg64 .x21 = dst) :
    SepWP (rawPC25.rebase rawPl25.base (fun _ => none)) (rawMpl.base 19) s0
      (((ptr + BitVec.ofNat 64 (16 * idx)) ↦₆₄ 25#64) ∗
        ((ptr + BitVec.ofNat 64 (16 * idx) + 8#64) ↦₆₄ rand))
      (sepPost (fun sf => sf.sp = s0.sp ∧
        sf.readReg64 .x0 = dst ∧ sf.readReg64 .x1 = rand + 8#64 ∧
        sf.readReg64 .x2 = 8#64 ∧ sf.readReg64 .lr = rawPl25.base + 164#64 ∧
        sf.readReg64 .x19 = BitVec.ofNat 64 (16 * idx) ∧
        sf.readReg64 .x20 = s0.readReg64 .x20 ∧ sf.readReg64 .x21 = dst ∧
        sf.readReg64 .x22 = s0.readReg64 .x22 ∧ Cs23Preserved s0 sf ∧
        MallocngProcPreserved s0 sf ∧ sf.brk = s0.brk ∧ sf.mem = s0.mem ∧
        sf.physMemAvail = s0.physMemAvail)
        (((ptr + BitVec.ofNat 64 (16 * idx)) ↦₆₄ 25#64) ∗
          ((ptr + BitVec.ofNat 64 (16 * idx) + 8#64) ↦₆₄ rand))) := by
  unfold Cs23Preserved Cs25Preserved MallocngProcPreserved
  iterate 11 wp_step
  wp_done

/-- Return from the real copy reloads the auxiliary-vector pointer and
advances to its suffix. No temporary argument register is assumed. -/
theorem raw_meta_lazy_copy_resume [RlpRawPlaced] (s0 : State)
    (libc ptr : BitVec 64) (idx : Nat)
    (hpc : s0.pc = rawPl25.base + 164#64) (hrun : s0.status = .Running)
    (hx19 : s0.readReg64 .x19 = BitVec.ofNat 64 (16 * idx))
    (hx22 : s0.readReg64 .x22 = libc) :
    SepWP (rawPC25.rebase rawPl25.base (fun _ => none)) (rawPl25.base + 172#64) s0
      ((libc + 8#64) ↦₆₄ ptr)
      (sepPost (fun sf => sf.sp = s0.sp ∧ sf.readReg64 .x0 = ptr ∧
        sf.readReg64 .x19 = BitVec.ofNat 64 (16 * (idx + 1)) ∧
        sf.readReg64 .x20 = s0.readReg64 .x20 ∧
        sf.readReg64 .x21 = s0.readReg64 .x21 ∧
        sf.readReg64 .x22 = libc ∧ Cs23Preserved s0 sf ∧
        MallocngProcPreserved s0 sf ∧ sf.brk = s0.brk ∧ sf.mem = s0.mem ∧
        sf.physMemAvail = s0.physMemAvail)
        ((libc + 8#64) ↦₆₄ ptr)) := by
  have hnext : BitVec.ofNat 64 (16 * idx) + 16#64 =
      BitVec.ofNat 64 (16 * (idx + 1)) := by
    rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl,
      ← BitVec.ofNat_add, show 16 * idx + 16 = 16 * (idx + 1) by omega]
  unfold Cs23Preserved Cs25Preserved MallocngProcPreserved
  iterate 2 wp_step
  wp_done

/-- The actual retained stock memcpy copies the random word and preserves
the caller's full callee-saved/process state and physical potential. -/
theorem raw_meta_memcpy8 [RlpRawPlaced] (s0 : State)
    (dst src old value : BitVec 64)
    (hpc : s0.pc = rawMpl.base 19) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hx0 : s0.readReg64 .x0 = dst) (hx1 : s0.readReg64 .x1 = src)
    (hx2 : s0.readReg64 .x2 = 8#64)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl s0.mem) :
    SepWP (rawPC25.rebase rawPl25.base (fun _ => none)) (s0.readReg64 .lr) s0
      ((dst ↦₆₄ old) ∗ (src ↦₆₄ value))
      (sepPost (fun sf => sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧
        sf.readReg64 .x0 = dst ∧ MallocngProcPreserved s0 sf ∧ sf.brk = s0.brk ∧
        sf.mem.perm = s0.mem.perm ∧ sf.physMemAvail = s0.physMemAvail ∧
        physPlusRw sf = physPlusRw s0 ∧ HeapRwUpgrade s0.mem sf.mem [] ∧
        alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl sf.mem)
        ((dst ↦₆₄ value) ∗ (src ↦₆₄ value))) := by
  have hcall := raw_memcpy_any (rawPC25.rebase rawPl25.base (fun _ => none))
    (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _) rfl
  have hcore : SepWP (rawPC25.rebase rawPl25.base (fun _ => none))
      (s0.readReg64 .lr) s0 ((dst ↦₆₄ old) ∗ (src ↦₆₄ value))
      (sepPost (fun sf => sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧
        sf.readReg64 .x0 = dst ∧ ProofLib.StdStartup.StdStatePreserved s0 sf)
        ((dst ↦₆₄ value) ∗ (src ↦₆₄ value))) := by
    refine SepWP.call_subroutine_frame hcall (x := (dst, src, unpack64 value))
      (F := emp) hpc hrun hsp rfl ?_ ?_ ?_ ?_ ?_
    · intro R hm
      simp only [MultiPlacedLib.withCodeLoaded, ProofLib.StdStartup.stdMemcpySpec,
        unpack64_length, hx0, hx1, hx2, and_self,
        show (8 : Nat) < 2^64 by decide, pure_true, emp_sepConj,
        sepConj_emp, hcl] 
      exact Satisfies.mono (sepConj_mono_left (sepConj_mono
        (pointsTo64_entails_memRegion dst old)
        (by rw [pointsTo64_eq_pointsToBytes]; exact Entails.refl _))) hm
    · intro R sf hs hm
      simp [MultiPlacedLib.withCodeLoaded, ProofLib.StdStartup.stdMemcpySpec] at hm
    · intro R code sf hs hm
      simp [MultiPlacedLib.withCodeLoaded, ProofLib.StdStartup.stdMemcpySpec] at hm
    · intro sf hpcf hrunf hspf hcsf
      simp only [MultiPlacedLib.withCodeLoaded, ProofLib.StdStartup.stdMemcpySpec,
        sepConj_emp]
      apply SepWP.pure_elim
      rintro ⟨h0, hstd⟩
      apply SepWP.done hpcf hrunf
      refine ⟨⟨hspf, hcsf, h0, hstd⟩, ?_⟩
      simp only [pointsTo64_eq_pointsToBytes]
      exact Entails.refl _
    · intro R sf hs hm
      simp [MultiPlacedLib.withCodeLoaded, ProofLib.StdStartup.stdMemcpySpec] at hm
  refine SepWP.mono_frozen (Φ := alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl)
    (fun _ _ h hf => h.of_keepsFrozen hf) hcl
    (heapVecU8_sepPost_with_steps hcore) ?_
  intro sf Q _ _ hclF ⟨⟨hs, hspf, hcsf, h0f, hstd⟩, hQ⟩
  rcases hstd with ⟨hfs, htrace, htp, hsig, hbrk, hbs, hphys, hperm⟩
  have hor := hs.oracle_eq_of_standard rfl
    (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _)
  have hsy := hs.symtab_eq
  have hpotential : physPlusRw sf = physPlusRw s0 := by
    simp only [physPlusRw, hphys, rwBytes_congr hperm]
  exact ⟨⟨hspf, hcsf, h0f, ⟨hfs, htrace, htp, hbs, hor, hsy, hsig⟩,
    hbrk, funext hperm, hphys, hpotential,
    heapRwUpgrade_of_perm _ _ [] hperm, hclF⟩, hQ⟩

end CaseStudies.AlloyRlp.Proofs.Raw
