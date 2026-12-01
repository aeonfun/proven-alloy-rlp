module

public import CaseStudies.AlloyRlp.Proofs.TierCAllocatorMetaDispatch

@[expose] public section
namespace CaseStudies.AlloyRlp.Proofs
open Arm64 Arm64.Obj ProofLib ProofLib.ProgramReflection ProofLib.GenPlacedFetches
open VerifiedLibraries.Mallocng VerifiedLibraries.Mallocng.Proofs

arm64_proof_prelude
set_option maxHeartbeats 8000000
set_option Elab.async false

abbrev tierCMetaReserveMpl [RlpTierCHeapPlaced] := nestedMpl

gen_block_fetches tierCMetaReserve 25 alloyRlpTierCHeapMultiLib RlpTierCHeapPlaced 190 rebase rho sub
  [368 → 420, 668 → 668]

/-- The hardware alignment test used after the real metadata reserve. -/
theorem tierCAllocatorVm_meta_next_page_mask (mb : BitVec 64)
    (hal : 4096 ∣ mb.toNat) (hfit : mb.toNat + 4096 < 2^64) :
    (mb + 4096#64) &&& 4095#64 = 0#64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and]
  change (mb + 4096#64).toNat &&& (2^12 - 1) = 0
  rw [Nat.and_two_pow_sub_one_eq_mod]
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hfit]
  have hm := Nat.mod_eq_zero_of_dvd hal
  omega

/-- After successful PROT_NONE reserve, the real allocator skips the guard
page, updates the available-page count and sequence counter, stores the exact
next page and takes its original alignment branch to RW promotion. Counter
and scale arithmetic retain wrapping machine semantics. -/
theorem tierCAllocatorVm_meta_reserve_commit [RlpTierCHeapPlaced] (s0 : State)
    (mb scale counter oldCount oldPages : BitVec 64)
    (hpc : s0.pc = tierCMetaReservePl25.base + 368#64) (hrun : s0.status = .Running)
    (hcl : alloyRlpTierCHeapMultiLib.CodeLoaded nestedMpl s0.mem)
    (hx0 : s0.readReg64 .x0 = mb) (hne : mb ≠ BitVec.allOnes 64)
    (hx22 : s0.readReg64 .x22 = scale)
    (hx23 : s0.readReg64 .x23 = nestedMpl.ρ "__malloc_context")
    (hx24 : s0.readReg64 .x24 = 4096#64)
    (hal : 4096 ∣ mb.toNat) (hfit : mb.toNat + 4096 < 2^64) :
    SepWP (tierCMetaReservePC25.rebase tierCMetaReservePl25.base (fun _ => none))
      (tierCMetaReservePl25.base + 548#64) s0
      (((nestedMpl.ρ "__malloc_context" + 40#64) ↦₆₄ oldCount) ∗
        ((nestedMpl.ρ "__malloc_context" + 48#64) ↦₆₄ counter) ∗
        ((nestedMpl.ρ "__malloc_context" + 72#64) ↦₆₄ oldPages))
      (sepPost (fun sf => sf.readReg64 .x0 = 1#64 ∧
        sf.readReg64 .x21 = mb + 4096#64 ∧ sf.readReg64 .x22 = scale - 1#64 ∧
        sf.readReg64 .x23 = nestedMpl.ρ "__malloc_context" ∧ sf.readReg64 .x24 = 4096#64 ∧
        sf.sp = s0.sp ∧ MallocngProcPreserved s0 sf ∧
        CalleeSavedPreserved ((s0.writeReg64 .x21 (mb + 4096#64)).writeReg64 .x22 (scale - 1#64)) sf ∧
        sf.mem.perm = s0.mem.perm ∧ sf.physMemAvail = s0.physMemAvail ∧ sf.brk = s0.brk)
        (((nestedMpl.ρ "__malloc_context" + 40#64) ↦₆₄ (scale - 1#64)) ∗
          ((nestedMpl.ρ "__malloc_context" + 48#64) ↦₆₄ (counter + 1#64)) ∗
          ((nestedMpl.ρ "__malloc_context" + 72#64) ↦₆₄ (mb + 4096#64)))) := by
  simp only [Reg.x0, Reg.x22, Reg.x23, Reg.x24] at hx0 hx22 hx23 hx24
  have hmask := tierCAllocatorVm_meta_next_page_mask mb hal hfit
  wp_step; wp_step
  wp_if hfail
  · exfalso
    have hh : mb = BitVec.allOnes 64 := by
      bv_omega
    exact hne hh
  · wp_step; wp_step; wp_step; wp_step; wp_step
    wp_step; wp_step; wp_step; wp_step
    wp_stp64_cl m1 hm1 hcl hcl1
    wp_str64_cl m2 hm2 hcl1 hcl2
    wp_steps
    have _hp : m2.perm = s0.mem.perm := hm2.trans hm1
    wp_done

end CaseStudies.AlloyRlp.Proofs
