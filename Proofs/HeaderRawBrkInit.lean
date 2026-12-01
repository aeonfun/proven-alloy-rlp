module

public import CaseStudies.AlloyRlp.Proofs.HeaderRawBrkGrow

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs.Raw
open Arm64 Arm64.Obj ProofLib VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs
open ProofLib.ProgramReflection ProofLib.GenPlacedFetches

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

/-- The real initial-brk path: query SVC, page-alignment arithmetic,
context store and two-page growth request. Incoming X8 is unrestricted;
the actual instructions establish SYS_BRK for both SVC sites. -/
theorem raw_meta_brk_initial_request [RlpRawPlaced] (s0 : State)
    (ctx prior : BitVec 64)
    (hpc : s0.pc = rawPl25.base + 424#64) (hrun : s0.status = .Running)
    (hctx : s0.readReg64 .x1 = ctx) (hpage : s0.readReg64 .x24 = 4096#64)
    (halign : 4096 ∣ s0.brk.toNat)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl s0.mem) :
    SepWP (rawPC25.rebase rawPl25.base (fun _ => none)) (rawPl25.base + 464#64) s0
      ((ctx + 920#64) ↦₆₄ prior)
      (sepPost (fun sf =>
        HeapAllocSvcState sf ∧ sf.readReg64 .x8 = SYS_BRK ∧
        sf.readReg64 .x0 = s0.brk + 8192#64 ∧
        sf.readReg64 .x22 = s0.brk + 8192#64 ∧ sf.readReg64 .x1 = ctx ∧
        sf.readReg64 .x24 = 4096#64 ∧ sf.brk = s0.brk ∧
        sf.sp = s0.sp ∧ sf.mem.perm = s0.mem.perm ∧
        sf.physMemAvail = s0.physMemAvail ∧ physPlusRw sf = physPlusRw s0 ∧
        MallocngProcPreserved s0 sf ∧
        alloyRlpTierCHeapMultiLib.CodeLoaded rawMpl sf.mem ∧
        sf.readReg64 .x20 = s0.readReg64 .x20)
        ((ctx + 920#64) ↦₆₄ s0.brk)) := by
  have hneg : (-s0.brk) &&& 4095#64 = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, BitVec.toNat_ofNat]
    change (-s0.brk).toNat &&& (2^12 - 1) = 0
    rw [Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_neg]
    have := Nat.mod_eq_zero_of_dvd halign
    have := s0.brk.isLt
    omega
  wp_step; wp_step
  refine SepWP.step_svc_brk_query (by wp_norm_lhs) (by simp [arm64_norm, hrun])
    (by wp_close_fetch_cl) (by simp [arm64_norm]) (by simp [arm64_norm]) ?_ ?_
  · unfold MallocngProcPreserved
    iterate 4 wp_step
    simp only [hneg] at *
    wp_str64_cl m1 hm1 hcl hcl1
    wp_step; wp_step
    have hphysical : rwBytes m1 = rwBytes s0.mem :=
      rwBytes_congr (fun a => congrFun hm1 a)
    apply SepWP.done (by simp [arm64_norm]) (by simp [arm64_norm, hrun])
    constructor
    · refine ⟨raw_brk_svc_policy _ (by simp [arm64_norm, SYS_BRK]), ?_⟩
      simp [arm64_norm, hm1, hctx, hpage, physPlusRw, hphysical, SYS_BRK, hcl1]
    · exact Entails.refl _
  · change evalSvc Syscall.standard _ = _
    rw [evalSvc_standard]
    exact execSyscall_brk _ (by simp [arm64_norm])

end CaseStudies.AlloyRlp.Proofs.Raw
