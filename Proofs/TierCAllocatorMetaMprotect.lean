module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorVmTransport

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib ProofLib.ProgramReflection ProofLib.GenPlacedFetches
open VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

gen_block_fetches tierCVm 25 alloyRlpTierCHeapMultiLib RlpTierCHeapPlaced 190 rebase rho sub
  [548 → 560]

@[simp, arm64_norm, wp_norm] theorem tierCAllocatorVm_meta_mprotect [RlpTierCHeapPlaced] :
    tierCVmPl25.base + 560#64 +
      (tierCVmPl25.ρ "mprotect" - tierCVmPl25.base - 560#64) = tierCVmPl35.base := by
  have hl : lookupBlockSym "mprotect" alloyRlpTierCHeapMultiLib.blocks = some (35, 0) := by decide
  have ha : tierCVmPl25.ρ "mprotect" = tierCVmPl35.base := by
    simp [tierCVmPl25, tierCVmPl35, MultiPlacedLib.blockPlacement, MultiPlacedLib.resolve, hl]
  rw [ha]
  bv_arith

/-- The only real metadata-page promotion call sets W2 to 3 itself. No
permission-policy premise is required of the incoming register contents. -/
theorem tierCAllocatorVm_meta_mprotect_entry [RlpTierCHeapPlaced] (s0 : State)
    (hpc : s0.pc = tierCVmPl25.base + 548#64) (hrun : s0.status = .Running) :
    SepWP (tierCVmPC25.rebase tierCVmPl25.base (fun _ => none)) tierCVmPl35.base s0 emp
      (sepPost (fun sf => sf.readReg64 .x0 = s0.readReg64 .x21 ∧
        sf.readReg64 .x1 = s0.readReg64 .x24 ∧ sf.readReg64 .x2 = 3#64 ∧
        sf.readReg64 .lr = tierCVmPl25.base + 564#64 ∧
        sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧
        MallocngProcPreserved s0 sf ∧ sf.mem = s0.mem ∧
        sf.physMemAvail = s0.physMemAvail ∧ sf.brk = s0.brk) emp) := by
  wp_steps
  wp_done

/-- Compose the actual metadata call setup and the stock wrapper through
its first SVC. The protection argument is proved from MOV W2,#3 above,
with exact pending return address and standard-handler syscall policy. -/
theorem tierCAllocatorVm_meta_mprotect_toSvc [RlpTierCHeapPlaced] (s0 : State)
    (ap : BitVec 64)
    (hpc : s0.pc = tierCVmPl25.base + 548#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem)
    (hx21 : s0.readReg64 .x21 = ap) (hx24 : s0.readReg64 .x24 = 4096#64)
    (hal : 4096 ∣ ap.toNat) (hfit : ap.toNat + 4096 ≤ 2^48) :
    SepWP (tierCVmPC25.rebase tierCVmPl25.base (fun _ => none))
      (tierCVmPl35.base + 56#64) s0
      (stackFrame s0 16 ∗ ((nestedMpl.ρ "__libc" + 48#64) ↦₆₄ 4096#64))
      (sepPost (fun sf => HeapAllocSvcState sf ∧ sf.readReg64 .x0 = ap ∧
        sf.readReg64 .x1 = 4096#64 ∧ sf.physMemAvail = s0.physMemAvail ∧
        sf.sp = s0.sp - 16#64)
        (((s0.sp - 16#64) ↦₆₄ s0.readReg64 .fp) ∗
          ((s0.sp - 8#64) ↦₆₄ (tierCVmPl25.base + 564#64)) ∗
          ((nestedMpl.ρ "__libc" + 48#64) ↦₆₄ 4096#64))) := by
  wp_step; wp_step; wp_step; wp_step
  refine SepWP.mono (SepWP.of_sameHooks
    (Q := tierCVmPC35.rebase tierCVmPl35.base (fun _ => none))
    (by intro pc; simp only [tierCVmPC25, tierCVmPC35, PlacedLib.externAt?_program_rebase_none]) rfl
    ((hcl 35 (by decide)).of_base_code rfl rfl)
    (tierCAllocatorVm_mprotect_toSvc _ ap 4096
      (by simp [arm64_norm]) (by simp [arm64_norm, hrun])
      (by simpa only [State.spAligned, arm64_norm] using hsp) (by simp [arm64_norm])
      (by simp [arm64_norm]) (by simp [arm64_norm])
      (by decide) hal hfit)) ?_
  intro sf Q hpcf hrunf hpost
  rcases hpost with ⟨⟨hpolicy, ha, hl, hphys, hsp'⟩, he⟩
  refine ⟨⟨hpolicy, ha, ?_, ?_, ?_⟩, ?_⟩
  · exact BitVec.eq_of_toNat_eq hl
  · simpa only [arm64_norm] using hphys
  · simpa only [arm64_norm] using hsp'
  · simpa only [arm64_norm] using he

/-- Complete real metadata-page promotion call through the actual wrapper
RET. Exact permissions and physical conservation hold on success and OOM;
all unrelated ownership remains in the arbitrary separating frame. -/
theorem tierCAllocatorVm_meta_mprotect_return [RlpTierCHeapPlaced] (s0 : State)
    (ap : BitVec 64) (bs : List (BitVec 8)) (hbs : bs.length = 4096)
    (hpc : s0.pc = tierCVmPl25.base + 548#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem)
    (hx21 : s0.readReg64 .x21 = ap) (hx24 : s0.readReg64 .x24 = 4096#64)
    (hal : 4096 ∣ ap.toNat) (hfit : ap.toNat + 4096 ≤ 2^48) :
    SepWP (tierCVmPC25.rebase tierCVmPl25.base (fun _ => none))
      (tierCVmPl25.base + 564#64) s0
      (stackFrame s0 48 ∗ ((nestedMpl.ρ "__libc" + 48#64) ↦₆₄ 4096#64) ∗ (ap ↦ₙ bs))
      (fun sf Q => sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧
        (Q ⊢ (tierCAllocatorVmMprotectSpec nestedMpl ap bs 4096).post () s0 sf))
      (fun sf => (tierCAllocatorVmMprotectSpec nestedMpl ap bs 4096).onOom () s0 sf) := by
  wp_step; wp_step; wp_step; wp_step
  have hcall := tierCAllocatorVm_mprotectRw_cross
    (tierCVmPC25.rebase tierCVmPl25.base (fun _ => none))
    (by intro pc; exact PlacedLib.externAt?_program_rebase_none _ _ _ _) rfl
    ap bs 4096 hbs (by decide) (by decide) hal hfit
  refine SepWP.call_subroutine_frame hcall (x := ()) (F := emp)
    (by simp [arm64_norm]) (by simp [arm64_norm, hrun])
    (by simpa only [State.spAligned, arm64_norm] using hsp) rfl ?_ ?_ ?_ ?_ ?_
  · intro R hm
    simpa only [MultiPlacedLib.withCodeLoaded, tierCAllocatorVmMprotectSpec,
      stackFrame, arm64_norm, hcl, and_self, true_and, pure_true, emp_sepConj, sepConj_emp] using hm
  · intro R sf hs hm
    exact not_satisfies_false_sepConj hm
  · intro R code sf hs hm
    exact not_satisfies_false_sepConj hm
  · intro sf hpcf hrunf hspf hcsf
    exact SepWP.done hpcf hrunf ⟨hspf, hcsf, by
      simp only [MultiPlacedLib.withCodeLoaded, sepConj_emp]
      exact Entails.refl _⟩
  · intro R sf hs hm
    simpa only [MultiPlacedLib.withCodeLoaded, tierCAllocatorVmMprotectSpec,
      arm64_norm, sepConj_emp, emp_sepConj] using hm

/-- Under its local physical resource obligation, the actual metadata-page
promotion returns, with all exact permission/physical/ABI clauses above.
This is an internal call lemma, not an extra export premise. -/
theorem tierCAllocatorVm_meta_mprotect_total [RlpTierCHeapPlaced] (s0 : State)
    (ap : BitVec 64) (bs : List (BitVec 8)) (hbs : bs.length = 4096)
    (hpc : s0.pc = tierCVmPl25.base + 548#64) (hrun : s0.status = .Running)
    (hsp : s0.spAligned = true)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem)
    (hx21 : s0.readReg64 .x21 = ap) (hx24 : s0.readReg64 .x24 = 4096#64)
    (hal : 4096 ∣ ap.toNat) (hfit : ap.toNat + 4096 ≤ 2^48)
    (hreserve : 4096 ≤ s0.physMemAvail) :
    SepWP (tierCVmPC25.rebase tierCVmPl25.base (fun _ => none))
      (tierCVmPl25.base + 564#64) s0
      (stackFrame s0 48 ∗ ((nestedMpl.ρ "__libc" + 48#64) ↦₆₄ 4096#64) ∗ (ap ↦ₙ bs))
      (fun sf Q => sf.sp = s0.sp ∧ CalleeSavedPreserved s0 sf ∧
        (Q ⊢ (tierCAllocatorVmMprotectSpec nestedMpl ap bs 4096).post () s0 sf)) :=
  tierCAllocatorVm_mprotect_total nestedMpl ap bs 4096 s0 hreserve
    (tierCAllocatorVm_meta_mprotect_return s0 ap bs hbs hpc hrun hsp hcl hx21 hx24 hal hfit)

end CaseStudies.AlloyRlp.Proofs
